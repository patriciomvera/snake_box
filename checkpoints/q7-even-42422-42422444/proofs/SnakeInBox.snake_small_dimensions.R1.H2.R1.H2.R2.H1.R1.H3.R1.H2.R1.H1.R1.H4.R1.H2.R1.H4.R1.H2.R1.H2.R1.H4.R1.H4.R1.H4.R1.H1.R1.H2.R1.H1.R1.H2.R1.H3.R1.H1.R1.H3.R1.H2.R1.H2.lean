import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s25437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837761894499958824) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 14228750462) (lf 11879653541) (lf 11879653541)) (node (lf 1098997070630109332) (lf 7305586267904576503816) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3391803)) (node (node (lf 1269899) (lf 963864885371519020) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 1103458883646619656) (lf 132504104607889) (lf 132504104607889)) (node (lf 195719848542276) (lf 7231889365801174908940) (lf 195719848542276) (lf 195719848542276)) (lf 14228357255)) (node (node (lf 14295408787) (lf 1026919679543509044) (lf 14295408787) (lf 14295408787)) (node (lf 4362592305) (lf 1103486372377247766) (lf 4362592305) (lf 4362592305)) (node (lf 16040902862) (lf 7305676355290286866468) (lf 16040902862) (lf 16040902862)) (lf 963875882702389312)) (node (node (lf 1297071879269629968) (lf 1080980471687282752) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 113813212455107) (lf 1130511270018580522) (lf 113813212455107) (lf 113813212455107)) (lf 3162371) (lf 810740302372831272))) (node (node (node (lf 1204363) (lf 963862685005971496) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 117661972283478) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061472918) (lf 7305658325498614562824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211601)) (node (node (lf 7527046286980775231620) (lf 7896071253637961613364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 1130511267736879112) (lf 1482805) (lf 1482805)) (node (lf 16040911015) (lf 792716001010778134) (lf 16040911015) (lf 16040911015)) (lf 92368037019688)) (node (node (lf 14429708439) (lf 9150449853951027707962) (lf 14429708439) (lf 14429708439)) (node (lf 15235326147) (lf 1130511268944838682) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 7674728331454972461094) (lf 974947) (lf 974947)) (lf 136348770959432)) (node (node (lf 55528894308389) (lf 1026926275271098432) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062963875027697804) (lf 1130534360165761072) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3244301) (lf 864793393506025530))) (node (node (node (lf 10000343173) (lf 123156577468456) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 1117024663211278448) (lf 130304007577741) (lf 130304007577741)) (node (lf 778315) (lf 7674701293364533772296) (lf 778315) (lf 778315)) (lf 3359083)) (node (node (lf 1140957193) (lf 1116991671688036404) (lf 1140957193) (lf 1140957193)) (node (lf 532521) (lf 1130494775330652172) (lf 532521) (lf 532521)) (node (lf 1117024664420122792) (lf 7969849206241004863510) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 864790088797028363)) (node (node (lf 6862900449933387776138) (lf 1080987068354396218) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026937276964839618) (lf 134704133701664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1728691) (lf 7674728336952530599984) (lf 1728691) (lf 1728691)) (lf 136353670029432)) (node (node (lf 6641602578041397330052) (lf 15034056776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966989007) (lf 1103512763743715396) (lf 14966989007) (lf 14966989007)) (lf 3522847) (lf 10470015048))) (node (node (node (lf 1630343) (lf 837764095804915756) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 136354475262072) (lf 1450033) (lf 1450033)) (node (lf 122609909481630) (lf 8191327221019652587528) (lf 122609909481630) (lf 122609909481630)) (lf 3408249)) (node (node (lf 1543675923) (lf 116560313172020) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1130496974890811412) (lf 1564735) (lf 1564735)) (node (lf 1080994217999302828) (lf 8781415875692177211418) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080962874132037643)) (node (node (lf 4228112411) (lf 123158187802688) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865442438) (lf 1130500274633703462) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712130775) (lf 7674737355146901635140) (lf 16712130775) (lf 16712130775)) (lf 15033417739)) (node (node (lf 2751782949) (lf 131956428636232) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353741) (lf 1103503968992739416) (lf 132506252353741) (lf 132506252353741)) (lf 3391789) (lf 136349911810154)))) (node (node (node (node (lf 286739) (lf 837761898123837480) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 126458871251046) (lf 1400875) (lf 1400875)) (node (lf 52232775721043) (lf 693629111553441800) (lf 52232775721043) (lf 52232775721043)) (lf 3277119)) (node (node (lf 9887652990688889487364) (lf 1117015864433901612) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080969475564863632) (lf 1130488177992351752) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15369789605) (lf 8191120057635816423436) (lf 15369789605) (lf 15369789605)) (lf 125354795368459)) (node (node (lf 12147990677) (lf 1116991671688314932) (lf 12147990677) (lf 12147990677)) (node (lf 12953567408) (lf 1130512368188047382) (lf 12953567408) (lf 12953567408)) (node (lf 202317723713584) (lf 7969930278730879074340) (lf 202317723713584) (lf 202317723713584)) (lf 105562445267008)) (node (node (lf 2617548835) (lf 8412679173491640680512) (lf 2617548835) (lf 2617548835)) (node (lf 112163810721930) (lf 1103496269324222506) (lf 112163810721930) (lf 112163810721930)) (lf 3252619) (lf 837764099160358956))) (node (node (node (lf 1597587) (lf 1080956277062434856) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 131956429455472) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709622509781) (lf 8191102041038283653128) (lf 123709622509781) (lf 123709622509781)) (lf 3473755)) (node (node (lf 647199) (lf 864790091615698996) (lf 647199) (lf 647199)) (node (lf 134152566751380) (lf 1130514566271811592) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076870067985174806694) (lf 999881586956828694) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026913080728420363)) (node (node (lf 14563860617) (lf 1080966172667084858) (lf 14563860617) (lf 14563860617)) (node (lf 14161633475) (lf 1130525562596212762) (lf 14161633475) (lf 14161633475)) (node (lf 2056437) (lf 8191246172719034187814) (lf 2056437) (lf 2056437)) (lf 117661435084811)) (node (node (lf 125905424130211) (lf 1035933474525855808) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465227) (lf 1130514569895690302) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 102265051398202))) (node (node (node (lf 11074117765) (lf 9150620980841263448104) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 123159664476246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375956507) (lf 7453367386077380771848) (lf 6375956507) (lf 6375956507)) (lf 3539307)) (node (node (lf 3288473609) (lf 123158993993780) (lf 3288473609) (lf 3288473609)) (node (lf 8120705077) (lf 1103489670241091596) (lf 8120705077) (lf 8120705077)) (node (lf 136355549839528) (lf 7674728322658879438870) (lf 136355549839528) (lf 136355549839528)) (lf 112162266054667)) (node (node (lf 837756402512576650) (lf 1035930175990972474) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026937276964839556) (lf 1130494776941264932) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2007253) (lf 7305793463174249873470) (lf 2007253) (lf 2007253)) (lf 1026938369496236043)) (node (node (lf 8412526040113556504708) (lf 126458065109064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714443) (lf 1130517868967493702) (lf 16040714443) (lf 16040714443)) (lf 3277089) (lf 15034122396))) (node (node (node (lf 9740205138888510980100) (lf 864785693569187884) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 1035953267077333092) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101313232) (lf 7453160222693544607756) (lf 15101313232) (lf 15101313232)) (lf 3187075)) (node (node (lf 10134659219) (lf 963869283418030132) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 1130512368053829652) (lf 8523358271) (lf 8523358271)) (node (lf 62129856929871) (lf 891809487940616224) (lf 62129856929871) (lf 62129856929871)) (lf 98964502642699)) (node (node (lf 6375858207) (lf 1080969471201968192) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 206716307161176) (lf 8781623064364780814404) (lf 206716307161176) (lf 206716307161176)) (lf 1117018061242564708)) (node (node (lf 2751782921) (lf 1117018059967332424) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670284) (lf 7231754255613330292744) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3211569) (lf 9150359772062875484200)))) (node (node (node (node (lf 1106053) (lf 7896071247040891846696) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 15034056830) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 891787497707929608) (lf 48934106488855) (lf 48934106488855)) (lf 3195205)) (node (node (lf 112710479126669) (lf 7084387492795500675124) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 1103473177297993736) (lf 3959857203) (lf 3959857203)) (node (lf 9003074083391570215076) (lf 7453340366678639755276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 131951865233419)) (node (node (lf 14295670933) (lf 864793387868880954) (lf 14295670933) (lf 14295670933)) (node (lf 1581232) (lf 1130525562327777302) (lf 1581232) (lf 1581232)) (node (lf 16175194321) (lf 7453277330577507614758) (lf 16175194321) (lf 16175194321)) (lf 105561572507659)) (node (node (lf 11476967587) (lf 9150548936441364922432) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1130525563669954602) (lf 112713566560397) (lf 112713566560397)) (lf 3482023) (lf 864790094971142196))) (node (node (node (lf 1409359877) (lf 1117004869049188392) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 125358553677924) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101272279) (lf 7231916385199915925512) (lf 15101272279) (lf 15101272279)) (lf 3424613)) (node (node (lf 1695889) (lf 112162266218548) (lf 1695889) (lf 1695889)) (node (lf 516135) (lf 1130522262853320712) (lf 516135) (lf 516135)) (node (lf 16712081639) (lf 7305658333195195957270) (lf 16712081639) (lf 16712081639)) (lf 112161729118219)) (node (node (lf 14496743572) (lf 112162669314106) (lf 14496743572) (lf 14496743572)) (node (lf 1459205866317692932) (lf 137999849668640) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2056439) (lf 7305703380186586021930) (lf 2056439) (lf 2056439)) (lf 13691076619)) (node (node (lf 125905692598437) (lf 1080969471202246720) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302214727) (lf 1130534361105285182) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 1035933477881299008))) (node (node (node (lf 13221798021) (lf 1080956278002286632) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 117656200757334) (lf 4228259887) (lf 4228259887)) (node (lf 69825364418591) (lf 7453376393276635529224) (lf 69825364418591) (lf 69825364418591)) (lf 3441009)) (node (node (lf 5436219409) (lf 112162266660916) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 1130514566540247052) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1630363545428901930) (lf 8191246163922941165590) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123157383012404)) (node (node (lf 10537353356) (lf 1080966172667363386) (lf 10537353356) (lf 10537353356)) (node (lf 98531217785703672605851654) (lf 1103489671851704356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147495) (lf 7969885257028256448574) (lf 8121147495) (lf 8121147495)) (lf 125359358771211)) (node (node (lf 6912598055) (lf 14228111432) (lf 6912598055) (lf 6912598055)) (node (lf 8781650092566125297862) (lf 1130517869235929162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3211559) (lf 1117010365802020950))) (node (node (node (lf 11342585993) (lf 116559775858732) (lf 11342585993) (lf 11342585993)) (node (lf 91882494649641645491159056) (lf 1080989263351119972) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7181475939) (lf 8191048000041778364428) (lf 7181475939) (lf 7181475939)) (lf 3383707)) (node (node (lf 10403111059) (lf 1026943872423198772) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608856825886) (lf 1130488178931875862) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69826438324327) (lf 909831583300042784) (lf 69826438324327) (lf 69826438324327)) (lf 102263641948218)) (node (node (lf 14966579355) (lf 123158994092096) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 1103496269055787046) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056429) (lf 8781650087062056714310) (lf 2056429) (lf 2056429)) (lf 1117019159478976523)) (node (node (lf 3288670217) (lf 8456585288) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 8781280757807751200776) (lf 1728595) (lf 1728595)) (lf 3326257) (lf 7896017203845363302440)))) (node (node (node (node (lf 1597573) (lf 8855301938875533361192) (lf 1597573) (lf 1597573)) (node (lf 102266125508746) (lf 1026938377012543574) (lf 102266125508746) (lf 102266125508746)) (node (lf 122609976533143) (lf 6272640657369000624136) (lf 122609976533143) (lf 122609976533143)) (lf 3293511)) (node (node (lf 112711552966797) (lf 9150422829054728552500) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130500272620437512) (lf 12148170899) (lf 12148170899)) (node (lf 13208400242012121219110) (lf 8781559983183671934988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 10470121598)) (node (node (lf 117110136283269) (lf 8412580091001303466042) (lf 117110136283269) (lf 117110136283269)) (node (lf 5033746499) (lf 1130494776270176282) (lf 5033746499) (lf 5033746499)) (node (lf 16175177905) (lf 7969849215037097885734) (lf 16175177905) (lf 16175177905)) (lf 15033491528)) (node (node (lf 15235113123) (lf 123158188081216) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323533) (lf 1130512369932877872) (lf 130306155323533) (lf 130306155323533)) (lf 3227913) (lf 123157383184436))) (node (node (node (lf 2483134469) (lf 1117009267095699496) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 126458065305702) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885013) (lf 7969786148149640167432) (lf 16711885013) (lf 16711885013)) (lf 3408231)) (node (node (lf 1695879) (lf 1026919677798449204) (lf 1695879) (lf 1695879)) (node (lf 11437512784544167936022) (lf 1130485979237498892) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 16175112361) (lf 8781397859094644441110) (lf 16175112361) (lf 16175112361)) (lf 94567328989228)) (node (node (lf 3959676955) (lf 1008923976758116410) (lf 3959676955) (lf 3959676955)) (node (lf 125908377247941) (lf 138001863180320) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056403) (lf 7969930282029413957674) (lf 2056403) (lf 2056403)) (lf 13691240459)) (node (node (lf 99517413499013) (lf 1080969472141819968) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 1130517868833275972) (lf 7449731143) (lf 7449731143)) (lf 3277079) (lf 105563586281536))) (node (node (node (lf 581639) (lf 8412526040109193527340) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 1117019166458445926) (lf 7449468971) (lf 7449468971)) (node (lf 1008928926440472734) (lf 8781541966586139164680) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391859)) (node (node (lf 11879456905) (lf 1035944474608189492) (lf 11879456905) (lf 11879456905)) (node (lf 1126004372998078634) (lf 1130525561656688652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16175177901) (lf 8191327228716233981974) (lf 16175177901) (lf 16175177901)) (lf 1035926879670681652)) (node (node (lf 2214846491) (lf 1116994970625966138) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1103500666968145956) (lf 127008023044291) (lf 127008023044291)) (node (lf 1040503) (lf 7969930293024530235454) (lf 1040503) (lf 1040503)) (lf 131956428636171)) (node (node (lf 126455112851590) (lf 1117010363385823304) (lf 126455112851590) (lf 126455112851590)) (node (lf 1513271052884099088) (lf 1103500669920936016) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3195179) (lf 126454307045478))) (node (node (node (lf 221195) (lf 123159530799148) (lf 221195) (lf 221195)) (node (lf 132504104607917) (lf 1117019159881777254) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369789603) (lf 7453223273088327909388) (lf 15369789603) (lf 15369789603)) (lf 3539327)) (node (node (lf 14161240211) (lf 1117015864970772532) (lf 14161240211) (lf 14161240211)) (node (lf 105565935583390) (lf 1103473178237517846) (lf 105565935583390) (lf 105565935583390)) (node (lf 16108085478) (lf 999917870841004064) (lf 16108085478) (lf 16108085478)) (lf 112163071459339)) (node (node (lf 999903581552459926) (lf 123159530963008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 1130534359494672422) (lf 1663051) (lf 1663051)) (lf 1720444884563640414) (lf 8456585227)) (node (node (lf 97318121824393) (lf 125358554316900) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (lf 3522869) (lf 8855247895680004816936))))) (node (node (node (node (node (lf 286725) (lf 1008908582387138600) (lf 286725) (lf 286725)) (node (lf 11342749833) (lf 123159665279062) (lf 11342749833) (lf 11342749833)) (node (lf 1098995421161226388) (lf 7674521149379438624776) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473723)) (node (node (lf 1400971) (lf 963864886713696300) (lf 1400971) (lf 1400971)) (node (lf 864788446778294416) (lf 1130480481410842632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 195719848542244) (lf 7305676342096147333132) (lf 195719848542244) (lf 195719848542244)) (lf 14228357131)) (node (node (lf 99516339626131) (lf 1035926877456089140) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592289) (lf 1130507970141470742) (lf 4362592289) (lf 4362592289)) (node (lf 1974385) (lf 7305703376888051138596) (lf 1974385) (lf 1974385)) (lf 123158187737099)) (node (node (lf 1297071879269629968) (lf 1117009268706312256) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 927853687049044106) (lf 1103490771766001706) (lf 927853687049044106) (lf 927853687049044106)) (lf 3187075) (lf 864783497901375528))) (node (node (node (lf 1335435) (lf 123156577189928) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 125359359688804) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798001593970114710) (lf 7453232278088559411208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244369)) (node (node (lf 253969) (lf 1008911881727377460) (lf 253969) (lf 253969)) (node (lf 1387137825643986964) (lf 1103490769484300296) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577781927) (lf 855766396733489174) (lf 16577781927) (lf 16577781927)) (lf 116559507939368)) (node (node (lf 963857191810515078) (lf 864793391492759610) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624729795) (lf 1130512368456482842) (lf 13624729795) (lf 13624729795)) (node (lf 811059) (lf 7969876236634862157862) (lf 811059) (lf 811059)) (lf 9060728904)) (node (node (lf 55528894341157) (lf 8855464081656258527296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062962225558880396) (lf 1130511271360757822) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293453) (lf 102265050955834))) (node (node (node (lf 11074084997) (lf 1080987067146436648) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 131955623444592) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 778267) (lf 7969849198544423469064) (lf 778267) (lf 778267)) (lf 3391851)) (node (node (lf 2214731789) (lf 98964502806580) (lf 2214731789) (lf 2214731789)) (node (lf 991297) (lf 1130496974353940492) (lf 991297) (lf 991297)) (node (lf 131956832239784) (lf 8191210135125922136086) (lf 131956832239784) (lf 131956832239784)) (lf 98960878764039)) (node (node (lf 711654513434574986) (lf 1117015865373425722) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 954875284410613892) (lf 138002668584992) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224480056518695862450) (lf 7969876242132420296752) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14228217982)) (node (node (lf 8412526040113757855906) (lf 136353133035592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040730831) (lf 1130534361507938372) (lf 16040730831) (lf 16040730831)) (lf 3178785) (lf 14228750492))) (node (node (node (lf 1122313) (lf 837764097147093036) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 1035953265735155812) (lf 62125695672361) (lf 62125695672361)) (node (lf 123710025179345) (lf 8781623031379431981064) (lf 123710025179345) (lf 123710025179345)) (lf 3424633)) (node (node (lf 1812111379) (lf 1008923976355463220) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 1130500273425743892) (lf 4362592315) (lf 4362592315)) (node (lf 1957999) (lf 855775192826560544) (lf 1957999) (lf 1957999)) (lf 1080962875944468532)) (node (node (lf 6375596059) (lf 1026926274868215872) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 1103486373450989606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781975) (lf 7969885260326791331908) (lf 16577781975) (lf 16577781975)) (lf 1035953265466703883)) (node (node (lf 22542605918217) (lf 136354475212872) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556881) (lf 1130534362850115672) (lf 123709085556881) (lf 123709085556881)) (lf 3457325) (lf 1117024659453182064)))) (node (node (node (node (lf 548883) (lf 864783492264230952) (lf 548883) (lf 548883)) (node (lf 32438747504683) (lf 15034056810) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106587159) (lf 8781343808202534502408) (lf 48934106587159) (lf 48934106587159)) (lf 3350935)) (node (node (lf 1206973497100812292) (lf 9150611975841031946284) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1080969475564830864) (lf 137997836353544) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15906676933) (lf 8781415867995595816972) (lf 15906676933) (lf 15906676933)) (lf 126454307012619)) (node (node (lf 14295474325) (lf 98964503085108) (lf 14295474325) (lf 14295474325)) (node (lf 12953567408) (lf 1130514567211335702) (lf 12953567408) (lf 12953567408)) (node (lf 1657386792661942320) (lf 6494019617145101828134) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1080969473014235200)) (node (node (lf 2885984291) (lf 8486466149786613104704) (lf 2885984291) (lf 2885984291)) (node (lf 113263322349706) (lf 1130517867088445482) (lf 113263322349706) (lf 113263322349706)) (lf 3293443) (lf 94568469839916))) (node (node (node (lf 1597603) (lf 1116985074618269736) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 136354475966584) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 136903762043093) (lf 8781397851398063046664) (lf 136903762043093) (lf 136903762043093)) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 8855301945472603127860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1098977826827436180) (lf 1103496267042521096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16175128805) (lf 7305649325995941199894) (lf 16175128805) (lf 16175128805)) (lf 1035920282332479528)) (node (node (lf 14563844233) (lf 102263037689914) (lf 14563844233) (lf 14563844233)) (node (lf 15235375299) (lf 1130534358689366042) (lf 15235375299) (lf 15235375299)) (node (lf 2007267) (lf 7969930279830390702118) (lf 2007267) (lf 2007267)) (lf 15034056715)) (node (node (lf 125905692565667) (lf 8855473088855513284672) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 1130517868430622782) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 105563585839168))) (node (node (node (lf 13221601413) (lf 1116985074618548264) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 1117015867252473942) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297153620230170) (lf 7674728314962298044424) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3285391)) (node (node (lf 5435957257) (lf 112162266497076) (lf 5435957257) (lf 5435957257)) (node (lf 8120606761) (lf 1130511268005314572) (lf 8120606761) (lf 8120606761)) (node (lf 61030076604459) (lf 8781532967083465801750) (lf 61030076604459) (lf 61030076604459)) (lf 112162266767412)) (node (node (lf 86322065875085) (lf 8855473085556978401338) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1130496975964553252) (lf 1630279) (lf 1630279)) (node (lf 2007221) (lf 7674728344649111994430) (lf 2007221) (lf 2007221)) (lf 1035945568885194763)) (node (node (lf 8412526040113757855876) (lf 14227947592) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966972615) (lf 1130525565549002822) (lf 14966972615) (lf 14966972615)) (lf 3178789) (lf 125358553923684))) (node (node (node (lf 79791760605864921497911300) (lf 8855301941074556616748) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 1080989262411546724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709958062288) (lf 6272586616372495335436) (lf 123709958062288) (lf 123709958062288)) (lf 3219847)) (node (node (lf 10403094675) (lf 8855401024664405458996) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 1130514567077117972) (lf 8523341883) (lf 8523341883)) (node (lf 62129856929839) (lf 972874282441244704) (lf 62129856929839) (lf 62129856929839)) (lf 864793387331960839)) (node (node (lf 86441664369572614550798358) (lf 1116998268757803072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 48933703852103) (lf 1103490771497566246) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712130777) (lf 7969930297422576746566) (lf 16712130777) (lf 16712130777)) (lf 125352782102539)) (node (node (lf 3288670245) (lf 126450951569480) (lf 3288670245) (lf 3288670245)) (node (lf 1080978823360118928) (lf 7305541231908302716936) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3244337) (lf 7084360464600666636328)))) (node (node (node (node (lf 1138821) (lf 1008911880922071080) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 126457528434790) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641372183) (lf 936823494652723208) (lf 52232641372183) (lf 52232641372183)) (lf 3162439)) (node (node (lf 112711552868493) (lf 7896044232040197341236) (lf 112711552868493) (lf 112711552868493)) (node (lf 483379) (lf 1130494775062216712) (lf 483379) (lf 483379)) (node (lf 1892455) (lf 7969849200743446724620) (lf 1892455) (lf 1892455)) (lf 136349911810059)) (node (node (lf 99516339626117) (lf 954868686601584698) (lf 99516339626117) (lf 99516339626117)) (node (lf 1597507) (lf 1130534358420930582) (lf 1597507) (lf 1597507)) (node (lf 16175194289) (lf 8191147093527231856678) (lf 16175194289) (lf 16175194289)) (lf 13690798091)) (node (node (lf 11476983971) (lf 963875881829974080) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 1130534359763107882) (lf 130305886871693) (lf 130305886871693)) (lf 3547567) (lf 98966516072500))) (node (node (node (lf 2483101701) (lf 963886879764824104) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 126458065141862) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885015) (lf 7305703361494888349704) (lf 16711885015) (lf 16711885015)) (lf 3457381)) (node (node (lf 1302667) (lf 116560312729652) (lf 1302667) (lf 1302667)) (node (lf 516119) (lf 1130525561388253192) (lf 516119) (lf 516119)) (node (lf 16175128745) (lf 7674593214670058078230) (lf 16175128745) (lf 16175128745)) (lf 123156845395979)) (node (node (lf 14496743560) (lf 123159530913850) (lf 14496743560) (lf 14496743560)) (node (lf 117111747289283) (lf 138000118136864) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023635) (lf 7969849217236121141290) (lf 2023635) (lf 2023635)) (lf 131955086458891)) (node (node (lf 99517145063557) (lf 1116998268758081600) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989323) (lf 1103490773510832196) (lf 6375989323) (lf 6375989323)) (lf 3195157) (lf 105563586117696))) (node (node (node (lf 73735) (lf 7084360466799689891884) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 1035953273654001764) (lf 7449485359) (lf 7449485359)) (node (lf 123710025162959) (lf 7674737322161552801800) (lf 123710025162959) (lf 123710025162959)) (lf 3457393)) (node (node (lf 9731940489) (lf 963886880570130484) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814563866) (lf 1103496267310956556) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1630361895557480490) (lf 7969930271034297679894) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 123157382332427)) (node (node (lf 86321998758028) (lf 1116994970223198266) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821732469624815622) (lf 1103490771363348516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 991351) (lf 8191246185913173721150) (lf 991351) (lf 991351)) (lf 126458870685798)) (node (node (lf 88859811084653856798556166) (lf 1026938369496236104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 1130522267282505802) (lf 1712209) (lf 1712209)) (lf 3227943) (lf 131956428996720))) (node (node (node (lf 756683911430455428) (lf 963864884029227052) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751766697) (lf 1117018060370149476) (lf 106114751766697) (lf 106114751766697)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (lf 3408255)) (node (node (lf 12013723795) (lf 1035951071677956148) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405471) (lf 134700240994326) (lf 106115691405471) (lf 106115691405471)) (node (lf 61030076833871) (lf 972881979022753824) (lf 61030076833871) (lf 61030076833871)) (lf 102263910383674)) (node (node (lf 12819095703) (lf 112163071803456) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1130517866820010022) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007277) (lf 8191291228506517274698) (lf 2007277) (lf 2007277)) (lf 126452897923174)) (node (node (lf 97318121824421) (lf 1117024657037197384) (lf 97318121824421) (lf 97318121824421)) (node (lf 712787) (lf 7305577260705321746440) (lf 712787) (lf 712787)) (lf 3391797) (lf 1008905283852206120)))) (node (node (node (node (lf 1204359) (lf 9150449844055423057960) (lf 1204359) (lf 1204359)) (node (lf 837764100167843978) (lf 117661972119638) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9076798002144061571270) (lf 6494001586253917896712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3342663)) (node (node (lf 6346382602072256233604) (lf 864790089333997620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 1103486371437723656) (lf 12550824099) (lf 12550824099)) (node (lf 13208400238163494748198) (lf 7010510426915794632724) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 810740295393411083)) (node (node (lf 7822230220957683957892) (lf 8486367067296275890234) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13356277955) (lf 1130496975293464602) (lf 13356277955) (lf 13356277955)) (node (lf 132507057660081) (lf 8191210143922015158310) (lf 132507057660081) (lf 132507057660081)) (lf 126452897726536)) (node (node (lf 1351717) (lf 1080987068757049408) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 1130514568956166192) (lf 130305886822541) (lf 130305886822541)) (lf 3293449) (lf 1080962877085319220))) (node (node (node (lf 4630618117) (lf 8486466136592473571368) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 131955623329898) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711950553) (lf 8781442887394336833544) (lf 16711950553) (lf 16711950553)) (lf 3424615)) (node (node (lf 1695903) (lf 1035926877187407924) (lf 1695903) (lf 1695903)) (node (lf 532533) (lf 1130488178260787212) (lf 532533) (lf 532533)) (node (lf 16711983273) (lf 7010528442413815775254) (lf 16711983273) (lf 16711983273)) (lf 1116987273641295883)) (node (node (lf 3959644179) (lf 963872583295090746) (lf 3959644179) (lf 3959644179)) (node (lf 117111747289221) (lf 134703462531104) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056371) (lf 7305766433879904206896) (lf 2056371) (lf 2056371)) (lf 15034122375)) (node (node (lf 125906229502117) (lf 1116998269160849472) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (lf 3162395) (lf 14228357192))) (node (node (node (lf 1122439) (lf 9150395803058917769260) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 136354475212906) (lf 4228243495) (lf 4228243495)) (node (lf 123160269340830) (lf 7969930263337716285448) (lf 123160269340830) (lf 123160269340830)) (lf 3424627)) (node (node (lf 14026940553) (lf 116560313008180) (lf 14026940553) (lf 14026940553)) (node (lf 1126004372998078618) (lf 1130534357749841932) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676941) (lf 8781623039076013375510) (lf 15906676941) (lf 15906676941)) (lf 98965107064884)) (node (node (lf 2214846487) (lf 112163071524928) (lf 2214846487) (lf 2214846487)) (node (lf 963883583311200390) (lf 1130525563267301412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 974951) (lf 8781587032269226901566) (lf 974951) (lf 974951)) (lf 136354475335800)) (node (node (lf 126455045701766) (lf 117656200593480) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396716465226540187664) (lf 1130522267685158992) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3244331) (lf 1117019161895043174))) (node (node (node (lf 352267) (lf 1080980470345105452) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 1117024657037197418) (lf 132503030833297) (lf 132503030833297)) (node (lf 15504007363) (lf 7010510422517748121612) (lf 15504007363) (lf 15504007363)) (lf 94568470110252)) (node (node (lf 1220629) (lf 123157382938676) (lf 1220629) (lf 1220629)) (node (lf 12886466718) (lf 1130494776001740822) (lf 12886466718) (lf 12886466718)) (node (lf 131957436235982) (lf 6494001601647080685604) (lf 131957436235982) (lf 131957436235982)) (lf 116561117970443)) (node (node (lf 1297071879269629968) (lf 1026937276158738496) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7181295691) (lf 1130500274902138922) (lf 7181295691) (lf 7181295691)) (lf 1720444884563640382) (lf 1117024657037197323)) (node (node (lf 11879653543) (lf 126458065944678) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 6124994647185017716744) (lf 14430134467) (lf 14430134467)) (lf 3424567) (lf 9150395800859894513704))))) (node (node (node (node (node (lf 548869) (lf 837761896781660200) (lf 548869) (lf 548869)) (node (lf 11879653513) (lf 1117010369023246422) (lf 11879653513) (lf 11879653513)) (node (lf 1098997070629994644) (lf 8191029983444245594120) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3522875)) (node (node (lf 1663115) (lf 1035951071141085228) (lf 1663115) (lf 1663115)) (node (lf 1080969475564863656) (lf 1103464381204840456) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1603336999258325028) (lf 7453250294686092181516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 117658213859339)) (node (node (lf 117110136283283) (lf 9150620987438333214772) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356162593) (lf 1130511268676403222) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856716849) (lf 7305766427282834440228) (lf 62129856716849) (lf 62129856716849)) (lf 1026926274868150283)) (node (node (lf 158333969637392) (lf 116561118478400) (lf 158333969637392) (lf 158333969637392)) (node (lf 927853687049044106) (lf 1130512369530224682) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195139) (lf 92369446305832))) (node (node (node (lf 1597579) (lf 1026913080728682536) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 126458871316582) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 7674593206973476683784) (lf 1777753) (lf 1777753)) (lf 3342673)) (node (node (lf 385041) (lf 8412580087702768582708) (lf 385041) (lf 385041)) (node (lf 99517816152213) (lf 1130512367248523272) (lf 99517816152213) (lf 99517816152213)) (node (lf 15503777959) (lf 891795194289324054) (lf 15503777959) (lf 15503777959)) (lf 963862688294420520)) (node (node (lf 10134659209) (lf 123157785149498) (lf 10134659209) (lf 10134659209)) (node (lf 14161600707) (lf 1130514567479771162) (lf 14161600707) (lf 14161600707)) (node (lf 1666396739890462770) (lf 7674737338654227218470) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 14228750347)) (node (node (lf 88253503491431971867082756) (lf 9150611986836148224064) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062963875027648652) (lf 1103490773108179006) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3326221) (lf 1080966175620202554))) (node (node (node (lf 13221568645) (lf 1117015864165466152) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 136353669955704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 680011) (lf 8781505937789120135176) (lf 680011) (lf 680011)) (lf 3441003)) (node (node (lf 5435957261) (lf 116561924227124) (lf 5435957261) (lf 5435957261)) (node (lf 991273) (lf 1130500272888872972) (lf 991273) (lf 991273)) (node (lf 136354878750888) (lf 8781505945485701529622) (lf 136354878750888) (lf 136354878750888)) (lf 98960878764043)) (node (node (lf 837756402579759242) (lf 123157785591866) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1026932878448541828) (lf 138003608223776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040053) (lf 7674737344151785357360) (lf 2040053) (lf 2040053)) (lf 123159664713814)) (node (node (lf 8412490009117514285188) (lf 15034122312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893198023) (lf 1130514570432561222) (lf 13893198023) (lf 13893198023)) (lf 3211553) (lf 15034056860))) (node (node (node (lf 40134926016521) (lf 954868685662060588) (lf 40134926016521) (lf 40134926016521)) (node (lf 62126769446957) (lf 8855473108646722584676) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709958062288) (lf 8781650052977196253192) (lf 123709958062288) (lf 123709958062288)) (lf 3449251)) (node (node (lf 1812127763) (lf 8412679166894570913844) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 1130507970007253012) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129856929895) (lf 891803990382395424) (lf 62129856929895) (lf 62129856929895)) (lf 1116991672695062580)) (node (node (lf 4228112407) (lf 1035933474257174592) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1130507971215212582) (lf 44535120453701) (lf 44535120453701)) (node (lf 136356019618006) (lf 8781541999571487998020) (lf 136356019618006) (lf 136356019618006)) (lf 1080989262411497483)) (node (node (lf 3288670247) (lf 15033417800) (lf 3288670247) (lf 3288670247)) (node (lf 132505178579089) (lf 1130534363252768862) (lf 132505178579089) (lf 132505178579089)) (lf 3522861) (lf 136349911859320)))) (node (node (node (node (lf 548899) (lf 918839888374661160) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 131956429389936) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775721031) (lf 747672307484590088) (lf 52232775721031) (lf 52232775721031)) (lf 3547567)) (node (node (lf 9887652990688889487364) (lf 1080958476085968940) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1103472077786349576) (lf 1466419) (lf 1466419)) (node (lf 15906676901) (lf 7305703363693911605260) (lf 15906676901) (lf 15906676901)) (lf 10469851147)) (node (node (lf 12147925125) (lf 9150666023434607001652) (lf 12147925125) (lf 12147925125)) (node (lf 1581246) (lf 1103496267982045206) (lf 1581246) (lf 1581246)) (node (lf 202317723467824) (lf 7010528451209908797478) (lf 202317723467824) (lf 202317723467824)) (lf 1116998269764829248)) (node (node (lf 2886000675) (lf 963875880487796800) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 1103500667370799146) (lf 114912724082885) (lf 114912724082885)) (lf 3318163) (lf 1080958479038808108))) (node (node (node (lf 7158066364012550996100) (lf 92367433039912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 15034122366) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564384981) (lf 6494019600652427411464) (lf 14564384981) (lf 14564384981)) (lf 3375461)) (node (node (lf 1187975) (lf 9150449850652492824628) (lf 1187975) (lf 1187975)) (node (lf 134152566636692) (lf 1130517864806744072) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711999717) (lf 7674584207470803320854) (lf 16711999717) (lf 16711999717)) (lf 1035920280117379083)) (node (node (lf 10067542152) (lf 1035940076964331578) (lf 10067542152) (lf 10067542152)) (node (lf 8338874188302428700867) (lf 137999715434528) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007251) (lf 8191291208715307974694) (lf 2007251) (lf 2007251)) (lf 125358016593931)) (node (node (lf 125906229436579) (lf 9150620994035402981440) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005711) (lf 1130522266477199422) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 123158188490816))) (node (node (node (lf 11074183301) (lf 92367433318440) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1026938371241181270) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911)) (lf 3375473)) (node (node (lf 3288604689) (lf 1080976072835465268) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 1103490769752735756) (lf 34638576050203) (lf 34638576050203)) (node (lf 1630363545429098570) (lf 7674737329858134196246) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116560313245748)) (node (node (lf 86321998758028) (lf 9150620990736868098106) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 1130500274499485732) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023543) (lf 7969876249829001691198) (lf 2023543) (lf 2023543)) (lf 117656200593419)) (node (node (lf 3154452519) (lf 131955623329864) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 1103512763877933126) (lf 16040714439) (lf 16040714439)) (lf 3309861) (lf 126458065551462))) (node (node (node (lf 9740205152083120300038) (lf 9150449846254446313516) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91882494582086001678942224) (lf 1117018059967381604) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101264080) (lf 7010456379322219577356) (lf 15101264080) (lf 15101264080)) (lf 3416479)) (node (node (lf 12013707411) (lf 9150548929844295155764) (lf 12013707411) (lf 12013707411)) (node (lf 8523341871) (lf 1130517865612050452) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574823) (lf 999895880608120864) (lf 69826572574823) (lf 69826572574823)) (lf 864793387331960843)) (node (node (lf 10671579287) (lf 105561572573248) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905708437720) (lf 8191291226307494019142) (lf 136905708437720) (lf 136905708437720)) (lf 126450951569419)) (node (node (lf 26940786647049) (lf 1080990361923141704) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670224) (lf 7453115184498247565320) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3260721) (lf 810740296735686696)))) (node (node (node (node (lf 1204357) (lf 8412580081105698816040) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 136353133035626) (lf 102815948431523) (lf 102815948431523)) (node (lf 122610110881991) (lf 6125057697579801018376) (lf 122610110881991) (lf 122610110881991)) (lf 3227975)) (node (node (lf 95118293049477) (lf 1008908583192444980) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550840499) (lf 1103475376321282056) (lf 12550840499) (lf 12550840499)) (node (lf 61029808136231) (lf 7453376395475658784780) (lf 61029808136231) (lf 61029808136231)) (lf 136349911965816)) (node (node (lf 117108525670533) (lf 7896071256936496496698) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 137999044313114) (lf 4765294659) (lf 4765294659)) (node (lf 132507191877809) (lf 8781442903887011250214) (lf 132507191877809) (lf 132507191877809)) (lf 14227669003)) (node (node (lf 12013854883) (lf 1026943873228505152) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 1130507971886301232) (lf 130306155323589) (lf 130306155323589)) (lf 3178761) (lf 112162266906676))) (node (node (node (lf 4630585349) (lf 123159530766376) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 1080990368634110054) (lf 130304007577771) (lf 130304007577771)) (node (lf 136904298930389) (lf 7453277314084833198088) (lf 136904298930389) (lf 136904298930389)) (lf 3539301)) (node (node (lf 1695883) (lf 963869282075738164) (lf 1695883) (lf 1695883)) (node (lf 319511) (lf 1103512759717183496) (lf 319511) (lf 319511)) (node (lf 16711999657) (lf 7969741119849947774998) (lf 16711999657) (lf 16711999657)) (lf 1026915279751708683)) (node (node (lf 14496727176) (lf 1080980471284629562) (lf 14496727176) (lf 14496727176)) (node (lf 125907840311491) (lf 138000520839200) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023603) (lf 8191210146121038413866) (lf 2023603) (lf 2023603)) (lf 136353133035531)) (node (node (lf 125906229469349) (lf 105561572851776) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731147) (lf 1130512371275055172) (lf 7449731147) (lf 7449731147)) (lf 3162391) (lf 1080969474155085888))) (node (node (node (lf 188423) (lf 954862088592195628) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1117018066946818148) (lf 3154468903) (lf 3154468903)) (node (lf 123710025162911) (lf 7969885227341442498568) (lf 123710025162911) (lf 123710025162911)) (lf 3482023)) (node (node (lf 11879456909) (lf 123159530864692) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 1130517865075179532) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16175177957) (lf 8191291199919214952470) (lf 16175177957) (lf 16175177957)) (lf 1026919677798285323)) (node (node (lf 10537304204) (lf 102263037968442) (lf 10537304204) (lf 10537304204)) (node (lf 98531217821735768226848774) (lf 1130514568150859812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800679) (lf 8781541996272953114686) (lf 8523800679) (lf 8523800679)) (lf 126458870415371)) (node (node (lf 92370185240710) (lf 1035945568885194824) (lf 92370185240710) (lf 92370185240710)) (node (lf 1513254010252492816) (lf 1130525565817438282) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3260711) (lf 136354475507832))) (node (node (node (lf 1138699) (lf 1080958476085690412) (lf 1138699) (lf 1138699)) (node (lf 97318390276241) (lf 1117019159479009382) (lf 97318390276241) (lf 97318390276241)) (node (lf 15504023779) (lf 909804095509102604) (lf 15504023779) (lf 15504023779)) (lf 3441023)) (node (node (lf 14161207443) (lf 123157382774836) (lf 14161207443) (lf 14161207443)) (node (lf 105565935583390) (lf 137998775877654) (lf 105565935583390) (lf 105565935583390)) (node (lf 69826438324303) (lf 1071961172301299744) (lf 69826438324303) (lf 69826438324303)) (lf 1116994970222805003)) (node (node (lf 14966579351) (lf 1117004870659801152) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 1130522264866586662) (lf 48933166948361) (lf 48933166948361)) (node (lf 16779215084) (lf 8781650092559614853200) (lf 16779215084) (lf 16779215084)) (lf 126452293746699)) (node (node (lf 92919941079177) (lf 117661972922454) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 5682272789415183171592) (lf 14430150867) (lf 14430150867)) (lf 3424565) (lf 8412526037910170271784)))) (node (node (node (node (lf 1335431) (lf 864783495888109608) (lf 1335431) (lf 1335431)) (node (lf 102266058326154) (lf 1080981572541087830) (lf 102266058326154) (lf 102266058326154)) (node (lf 8191327264458147414166) (lf 7010510420318724866056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195211)) (node (node (lf 7526974222789667537028) (lf 918839889179967540) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 1130507969201946632) (lf 12550824083) (lf 12550824083)) (node (lf 13208400242012120989734) (lf 7305793440084505690132) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 837761893560287243)) (node (node (lf 1237015) (lf 864793390150582330) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1130500273828397082) (lf 13624713411) (lf 13624713411)) (node (lf 16174948529) (lf 8781505954281794551846) (lf 16174948529) (lf 16174948529)) (lf 126450682888203)) (node (node (lf 29140078370853) (lf 1117015865776078912) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062963875027697860) (lf 1130517867491098672) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3178765) (lf 1116991674104348724))) (node (node (node (lf 4630814725) (lf 963862686348263464) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 136353669906538) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867454570708) (lf 7231979435594699227144) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3457383)) (node (node (lf 927828394321723526) (lf 98963160629300) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 434217) (lf 137998104789004) (lf 434217) (lf 434217)) (node (lf 16712081577) (lf 7010555464011580047382) (lf 16712081577) (lf 16712081577)) (lf 94566456066059)) (node (node (lf 10404224882845061103626) (lf 1026943872825851962) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840311429) (lf 138001997414432) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859795) (lf 7969849220534656024624) (lf 1859795) (lf 1859795)) (lf 126458065379430)) (node (node (lf 125905692565637) (lf 14228750408) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 1130522266879852612) (lf 14027448523) (lf 14027448523)) (lf 3195163) (lf 10469851208))) (node (node (node (lf 1237127) (lf 7084387488397454164012) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 15033417834) (lf 7449468967) (lf 7449468967)) (node (lf 123160269275294) (lf 8191291192222633558024) (lf 123160269275294) (lf 123160269275294)) (lf 3252619)) (node (node (lf 14027202705) (lf 1080980470881976372) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998013082) (lf 1130485979774369812) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676909) (lf 8781650060673777647638) (lf 15906676909) (lf 15906676909)) (lf 98963160465419)) (node (node (lf 4228128799) (lf 116561118036032) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 1130534359360454692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974935) (lf 8191327250706466537534) (lf 974935) (lf 974935)) (lf 136354475212811)) (node (node (lf 1384489) (lf 125359358771272) (lf 1384489) (lf 1384489)) (node (lf 123709085573325) (lf 1130525566220091472) (lf 123709085573325) (lf 123709085573325)) (lf 3309867) (lf 126454307209318))) (node (node (node (lf 614411) (lf 1117009267364134956) (lf 614411) (lf 614411)) (node (lf 106114751733905) (lf 136347898544234) (lf 106114751733905) (lf 106114751733905)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331)) (lf 102265051504698)) (node (node (lf 1243022085866012676) (lf 8855464075059188760628) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819316894) (lf 1130496975025029142) (lf 12819316894) (lf 12819316894)) (node (lf 16108085454) (lf 7305658340891777351716) (lf 16108085454) (lf 16108085454)) (lf 963875879145439239)) (node (node (lf 158331889238032) (lf 1035944475413495872) (lf 158331889238032) (lf 158331889238032)) (node (lf 7181262915) (lf 1130507971483648042) (lf 7181262915) (lf 7181262915)) (lf 1720444884563509310) (lf 131949851967499)) (node (node (lf 11342766217) (lf 14228750442) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 6493929528659879837704) (lf 14430134419) (lf 14430134419)) (lf 3522871) (lf 810740300359565352))))) (node (node (node (node (node (lf 286731) (lf 8855274917277769089064) (lf 286731) (lf 286731)) (node (lf 792726454291169416) (lf 125359359623268) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1761367) (lf 8781325793804024987656) (lf 1761367) (lf 1761367)) (lf 3244351)) (node (node (lf 1155085) (lf 123156845903916) (lf 1155085) (lf 1155085)) (node (lf 1080961228892078224) (lf 1130485978969063432) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 195719848296484) (lf 7674611223571009454092) (lf 195719848296484) (lf 195719848296484)) (lf 15033663499)) (node (node (lf 10537312389) (lf 1080962874132480052) (lf 10537312389) (lf 10537312389)) (node (lf 4362477601) (lf 1103490770423824406) (lf 4362477601) (lf 4362477601)) (node (lf 202317723713616) (lf 7969849213937586257956) (lf 202317723713616) (lf 202317723713616)) (lf 105560230330375)) (node (node (lf 1335331) (lf 1008923977160769600) (lf 1335331) (lf 1335331)) (node (lf 113263389532298) (lf 1130514568553513002) (lf 113263389532298) (lf 113263389532298)) (lf 3227907) (lf 1116985077034582056))) (node (node (node (lf 1335443) (lf 1035920280117641256) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 15034122346) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882121) (lf 7969741112153366380552) (lf 66526426882121) (lf 66526426882121)) (lf 3359067)) (node (node (lf 385035) (lf 8486367063997741006900) (lf 385035) (lf 385035)) (node (lf 134152566751396) (lf 1103492968507588616) (lf 134152566751396) (lf 134152566751396)) (node (lf 131407143297191) (lf 936831191234117654) (lf 131407143297191) (lf 131407143297191)) (lf 123156577706024)) (node (node (lf 14563860629) (lf 102261695512634) (lf 14563860629) (lf 14563860629)) (node (lf 15235342531) (lf 1130517866014703642) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 7969885243834116915238) (lf 2023669) (lf 2023669)) (lf 14228750475)) (node (node (lf 99517145063587) (lf 1026926276613275712) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695823) (lf 1130512370872401982) (lf 1695823) (lf 1695823)) (lf 3162383) (lf 1116994972639232058))) (node (node (node (lf 10000375941) (lf 9150611973642008690728) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 1026943874704900182) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 614427) (lf 7305793433487435923464) (lf 614427) (lf 614427)) (lf 3457387)) (node (node (lf 2214731785) (lf 963882482523619380) (lf 2214731785) (lf 2214731785)) (node (lf 4362510377) (lf 1130507969470382092) (lf 4362510377) (lf 4362510377)) (node (lf 136355549855912) (lf 7305793441184017317910) (lf 136355549855912) (lf 136355549855912)) (lf 98965375221812)) (node (node (lf 837755303000948874) (lf 1026922978078392378) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1026937276495052932) (lf 138004682096672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 7969930285327948841008) (lf 2007269) (lf 2007269)) (lf 123159664312331)) (node (node (lf 8412526037914533249156) (lf 125358553464904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972619) (lf 1103496271203270726) (lf 14966972619) (lf 14966972619)) (lf 3244321) (lf 136353133330552))) (node (node (node (lf 9740061023700435124228) (lf 1008911881190506540) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695672337) (lf 9150621013826612281444) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101313240) (lf 6272568601973985820684) (lf 15101313240) (lf 15101313240)) (lf 3473785)) (node (node (lf 5570256915) (lf 8486466143189543338036) (lf 5570256915) (lf 5570256915)) (node (lf 4362592303) (lf 1103490770289606676) (lf 4362592303) (lf 4362592303)) (node (lf 69826572574827) (lf 936839987327189024) (lf 69826572574827) (lf 69826572574827)) (lf 1116991671687872523)) (node (node (lf 6375596055) (lf 105560230395968) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1103489671985922086) (lf 48933166964805) (lf 48933166964805)) (node (lf 2039929) (lf 7969930296323065118788) (lf 2039929) (lf 2039929)) (lf 1117018059967332363)) (node (node (lf 26940786663433) (lf 1080989262411497544) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353681) (lf 6124949611188743929864) (lf 132506252353681) (lf 132506252353681)) (lf 3178801) (lf 774711499716657192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868685393625128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 136354475901048) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 882780298318970888) (lf 52232775720983) (lf 52232775720983)) (lf 3178821)) (node (node (lf 95118293082253) (lf 94566456573996) (lf 95118293082253) (lf 95118293082253)) (node (lf 434227) (lf 1130493675550572552) (lf 434227) (lf 434227)) (node (lf 15369543845) (lf 7453277316283856453644) (lf 15369543845) (lf 15369543845)) (lf 10470121578)) (node (node (lf 14295408773) (lf 1116991672091082804) (lf 14295408773) (lf 14295408773)) (node (lf 12953567408) (lf 1130517865746268182) (lf 12953567408) (lf 12953567408)) (node (lf 16175194349) (lf 7010555472807673069606) (lf 16175194349) (lf 16175194349)) (lf 1116998268757737483)) (node (node (lf 11208532131) (lf 8855401031261475225664) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 1130522265135022122) (lf 114912724082829) (lf 114912724082829)) (lf 3350935) (lf 1116987276057837612))) (node (node (node (lf 872488965) (lf 116561924128808) (lf 872488965) (lf 872488965)) (node (lf 1351106279510409228) (lf 1117018066141511780) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 136904298930391) (lf 8781415865796572561416) (lf 136904298930391) (lf 136904298930391)) (lf 3391845)) (node (node (lf 1302673) (lf 864790092957876276) (lf 1302673) (lf 1302673)) (node (lf 417831) (lf 1103500665089097736) (lf 417831) (lf 417831)) (node (lf 15504023721) (lf 6494001593950499291158) (lf 15504023721) (lf 15504023721)) (lf 1116985074618007563)) (node (node (lf 118757323341960) (lf 112162669150266) (lf 118757323341960) (lf 118757323341960)) (node (lf 1613893) (lf 134701314785312) (lf 1613893) (lf 1613893)) (node (lf 2007219) (lf 8191327237512327004198) (lf 2007219) (lf 2007219)) (lf 126457528238091)) (node (node (lf 99517413531813) (lf 1035933475868033088) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449747535) (lf 1130525565012131902) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 1026926278626541632))) (node (node (node (lf 13221666949) (lf 9150666016837537234984) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1035945570495938646) (lf 3288719399) (lf 3288719399)) (node (lf 8523604055) (lf 8781532959386884407304) (lf 8523604055) (lf 8523604055)) (lf 3408241)) (node (node (lf 5436088337) (lf 1117004869854494772) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629418) (lf 1130512367516958732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1630363545429098538) (lf 7969885235038023893014) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116560312565771)) (node (node (lf 10537353364) (lf 1035930177333149754) (lf 10537353364) (lf 10537353364)) (node (lf 98530627489893313900199942) (lf 1130507971080994852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523817079) (lf 7674737351848366751806) (lf 8523817079) (lf 8523817079)) (lf 117657073336406)) (node (node (lf 6912548903) (lf 136353669906504) (lf 6912548903) (lf 6912548903)) (node (lf 16040845519) (lf 1130534361642156102) (lf 16040845519) (lf 16040845519)) (lf 3162407) (lf 136353670201464))) (node (node (node (lf 11342520453) (lf 864785694911365164) (lf 11342520453) (lf 11342520453)) (node (lf 91882494649641645491191824) (lf 125352782151780) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (lf 3359103)) (node (node (lf 14161191059) (lf 963869284760207412) (lf 14161191059) (lf 14161191059)) (node (lf 8523341855) (lf 1130534358286712852) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574799) (lf 891817184522125344) (lf 69826572574799) (lf 69826572574799)) (lf 963872580610506763)) (node (node (lf 12819095707) (lf 116561924325440) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 1130514568285077542) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056379) (lf 8781623065464292442182) (lf 2056379) (lf 2056379)) (lf 1080990361923141643)) (node (node (lf 2751766537) (lf 126452293746760) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898653840) (lf 7674476113383164837896) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3309873) (lf 954862088323760168)))) (node (node (node (node (lf 1335429) (lf 864783494545932328) (lf 1335429) (lf 1335429)) (node (lf 94569476931722) (lf 123159665344598) (lf 94569476931722) (lf 94569476931722)) (node (lf 122610110881943) (lf 6493992579054663139336) (lf 122610110881943) (lf 122610110881943)) (lf 3260743)) (node (node (lf 112710479093893) (lf 837768493851426868) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170915) (lf 1130496974085505032) (lf 12148170915) (lf 12148170915)) (node (lf 13208400242012121219142) (lf 8191264172823892541452) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 10470014987)) (node (node (lf 117110136348821) (lf 1008911882130030650) (lf 117110136348821) (lf 117110136348821)) (node (lf 5033730115) (lf 1130493676758532122) (lf 5033730115) (lf 5033730115)) (node (lf 16175177937) (lf 7305766428382346068006) (lf 16175177937) (lf 16175177937)) (lf 117656804573256)) (node (node (lf 12013887651) (lf 1035951072483262528) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 1130511270421233712) (lf 114912724033677) (lf 114912724033677)) (lf 3211529) (lf 116560313417780))) (node (node (node (lf 1409392645) (lf 116559507701800) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1117019165653139558) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272277) (lf 7674638242969750470664) (lf 15101272277) (lf 15101272277)) (lf 3359079)) (node (node (lf 1302663) (lf 123157382496308) (lf 1302663) (lf 1302663)) (node (lf 4228177943) (lf 1130534357481406472) (lf 4228177943) (lf 4228177943)) (node (lf 16712081637) (lf 8191102048734865047574) (lf 16712081637) (lf 16712081637)) (lf 1035922479140667403)) (node (node (lf 1269787) (lf 116560715825210) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 138001460477984) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056419) (lf 8781505956480817807402) (lf 2056419) (lf 2056419)) (lf 136353133191288)) (node (node (lf 125905424130181) (lf 9150666030031676768320) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989319) (lf 1103496271069052996) (lf 6375989319) (lf 6375989319)) (lf 3227927) (lf 1116998271174115392))) (node (node (node (lf 319495) (lf 1008905284120641580) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 125359358984292) (lf 4228243499) (lf 4228243499)) (node (lf 123160269340878) (lf 8191246156226359771144) (lf 123160269340878) (lf 123160269340878)) (lf 3359091)) (node (node (lf 14026940557) (lf 1026937275353432116) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 1103500665357533196) (lf 105015911211163) (lf 105015911211163)) (node (lf 16175177933) (lf 8781587010278994346006) (lf 16175177933) (lf 16175177933)) (lf 1035926877187244043)) (node (node (lf 1302559) (lf 1080966173606936634) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1103496268921569316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800663) (lf 7969903271426765963326) (lf 8523800663) (lf 8523800663)) (lf 15033253899)) (node (node (lf 1035920284480454790) (lf 1080981565829988424) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396716465226540187664) (lf 1130534361910591562) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3309863) (lf 1117018062383415396))) (node (node (node (lf 106507) (lf 116561924161580) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 9150666050922397696102) (lf 132503030833321) (lf 132503030833321)) (node (lf 15369789635) (lf 7305649320498383061004) (lf 15369789635) (lf 15369789635)) (lf 3473791)) (node (node (lf 12013756563) (lf 1080987067951743028) (lf 12013756563) (lf 12013756563)) (node (lf 12886466746) (lf 1130493676490096662) (lf 12886466746) (lf 12886466746)) (node (lf 131957436235982) (lf 972886377069330464) (lf 131957436235982) (lf 131957436235982)) (lf 102263037575179)) (node (node (lf 14966841503) (lf 963886881375436864) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 1130525563401519142) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438225983) (lf 8781650096957661364312) (lf 69826438225983) (lf 69826438225983)) (lf 136347495776267)) (node (node (lf 11342766245) (lf 15034122444) (lf 11342766245) (lf 11342766245)) (node (lf 14295916739) (lf 675614713043927048) (lf 14295916739) (lf 14295916739)) (lf 3473717) (lf 8486313014205142695976)))) (node (node (node (node (lf 1597575) (lf 116559507423272) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1117010369560117334) (lf 1417261) (lf 1417261)) (node (lf 9076770979996205891734) (lf 7231871349203642138632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178833)) (node (node (lf 7527046280383705464964) (lf 954868686198931508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837768498751226002) (lf 1103489669972656136) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16040911047) (lf 7969885233938512265236) (lf 16040911047) (lf 16040911047)) (lf 864783491727163403)) (node (node (lf 10256777031044682629126) (lf 8855301948771138011194) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161584323) (lf 1130507970409906202) (lf 14161584323) (lf 14161584323)) (node (lf 1085498367919390896) (lf 7305793449980110340134) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131950455947336)) (node (node (lf 55528357437477) (lf 123158188245056) (lf 55528357437477) (lf 55528357437477)) (node (lf 936861435992506508) (lf 1130525564072607792) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195149) (lf 98966516514868))) (node (node (node (lf 9463472261) (lf 9150548923247225389096) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 14228111466) (lf 130304007577765) (lf 130304007577765)) (node (lf 778323) (lf 7305766411889671651336) (lf 778323) (lf 778323)) (lf 3539303)) (node (node (lf 1187857) (lf 1080962874132201524) (lf 1187857) (lf 1187857)) (node (lf 991285) (lf 1130493675819008012) (lf 991285) (lf 991285)) (node (lf 136355549855972) (lf 7305766419586253045782) (lf 136355549855972) (lf 136355549855972)) (lf 837768490630152203)) (node (node (lf 102815008792731) (lf 1035951072080609338) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182341) (lf 138002265882656) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859763) (lf 8781505959779352690736) (lf 1859763) (lf 1859763)) (lf 126458065109003)) (node (node (lf 125906229436549) (lf 117661435084872) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448519) (lf 1130525565414785092) (lf 14027448519) (lf 14027448519)) (lf 3244315) (lf 136349911810120))) (node (node (node (lf 1368199) (lf 837764093523214380) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 1117024664016584816) (lf 7449600047) (lf 7449600047)) (node (lf 1008928926440472734) (lf 8781587002582412951560) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375481)) (node (node (lf 1204243) (lf 1117009267901005876) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 1130494775867523092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906480301) (lf 7010528444612839030810) (lf 15906480301) (lf 15906480301)) (lf 98965375500340)) (node (node (lf 2080595991) (lf 963875879145504832) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 1130496976098770982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712130791) (lf 8781623061066245931070) (lf 16712130791) (lf 16712130791)) (lf 136354475368568)) (node (node (lf 26940786663461) (lf 126458870415432) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353743) (lf 1130534362313244752) (lf 132506252353743) (lf 132506252353743)) (lf 3375405) (lf 131951865233514))) (node (node (node (lf 1155211) (lf 116559776301100) (lf 1155211) (lf 1155211)) (node (lf 132504104607913) (lf 1117024657439916144) (lf 132504104607913) (lf 132504104607913)) (node (lf 1876069) (lf 7010528436916257636364) (lf 1876069) (lf 1876069)) (lf 105563586388032)) (node (node (lf 12147925139) (lf 9150611980239078457396) (lf 12147925139) (lf 12147925139)) (node (lf 1581121) (lf 1130500273559961622) (lf 1581121) (lf 1581121)) (node (lf 131957436235982) (lf 7674593222366639472676) (lf 131957436235982) (lf 131957436235982)) (lf 963875879145439243)) (node (node (lf 158333969637406) (lf 116561118314560) (lf 158333969637406) (lf 158333969637406)) (node (lf 12175328513094792527882) (lf 1103489672254357546) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1720444884026638398) (lf 136347898544139)) (node (node (lf 97318121808009) (lf 136353670594680) (lf 97318121808009) (lf 97318121808009)) (node (lf 1098997070630109380) (lf 7231799291609604079624) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3359035) (lf 7084387486198430908456))))))
set_option maxRecDepth 524288 in
private def p25437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5bc6f54ed7844207ec58e4ecd860e2cda105cecd04163b5c76a8edf9c023b7615a8b029db72ea41da8bb0839702040e54ed79daa2d9476b8ed983ee2d3a76bce011daa020410f856f04322df41108225172a2b1c0fc8ec702593b562b78ed382de0bf2105cecd043e15bc58f8e1105fa2c6c727817304162bc415a8b1f0ade0bf458a8177165205cc578815701760bdc58c831104fe07cc0fc84fd162e2a246ed83bb1c913b46170830b03e63b3e1588b189d9b0b8417582e3061a26d2765c221162d38060b68e009d8f02042b78ec69d9302042b7802f00622b1c5728ec781d6052c0a34ec585260bac1684ec38786144427e466f8ce219bc6e94ec19636132c5924d8d9b1a2a2275fc2611c853af624f85009d77140425984fc9d730f0c05e4eb7879e117274cc3b707663a6275ac0eb1c293ace27c85010a060e9c1374ea782ae2ccc0ac815b1636380457e4e23842202ac71185d89d1f3a9c7478ac29d630ee41da83af074e016c7498ad1007e378a757cb871b562e12756ce931d5700bc0454ea983be079c5474ea7844e088c5a545c78b8e3a9632e85989d472aa46d58aa49c6f015c0f38e369ccf15bc03a807900f62c645af816f1ccd3a862b78e9f9c7a0bda74ec4cb16dd3a6e1da83b91d332dbc6d58b6c8bff19c42ff4e97863a0e9274ac0bb05f93a4e0428dab070e2b3c1c78bc89d2303340648a8a9cb326a472c84ed13693a3e1108abe9d1b2dbc24a8bc49d1719ac2cf4dfd9bfa09b2744cb19164a12546d58b229d0f36043164e138a4a384c3164e858092026a741c07b00ae063473682110ba23a0633585d89cff0efc05e4e638796398a73ec1590156022c73dc5a70cd2167273cc56f129e139c4a44e77807e01040a94583805e163403581d30b2a00342c1861306a138361de8e0c9ceb0ed41dc8bc49ca7186c2c7c0ab0b1e16c22c6c5cf0bae160c2c685950c32394a726ce4d04a615bc7278b1b170a2e2c54b83b90a0a252c09c85898156169c2d585830b12165430a8e539ca601aa739c0ab06a216ac32e86149ce308dc10c4e6f80ae01645b64e6d831a074a706c07f1c1939ae18c8e6988260d5a733cddf1ccb009c10e4e6388321182730c3b50772397e5cd8dab173138060408e009cbb36ac5e54e5b964636ac5924d938086364a137c26f015517a633585e89cb326e44d884f11355395e06683071bfd395640b881d09ce20622f7c5b70cba16aa137c5af04de16342f74e53800a0d42728c4cb1615393e03c807b1635393606880c91559392e02a8e189c93015401980c700ce391e0558df99bf21652721c56f1c8539162b780af1bd5390e18882f69c8315bc0c9821c9c7f124c1ab4e3d85fe05ea71dcb790ade0bf40b982b5162538e60ee81d48b6716cc2e74e378062019a71ac56f1bd538ce0f981d49c5f020c7174e31849638be0c8821c9c5b36ac1c8838f179e2f0c5ef805907560c541b28e2917ca0f1c23084071b2138ae33486129c530eac02c81630156389e2d385831c4b187c1ea4e238cd616a270bc13d0b77385c2dd4e218ade0be405e82ff074e387e0bd80ab1bf2170a70ec56f1c3702040a24e198156169c70bc5830b8605f270ac16f1bbd16ce334859481fb05ec07e85c50cd616ca709c6710cad38462b78e0f81060862706c38f070d36760428d9c9c1719cc321c66d0c853826067817a9c0f15bc17e4e058bae02ac2c685ae9c0315bc70041cb8ade08620e1c1c3002e072a701c0811c0303c40a44dff84d637f60558dfb8bce37e633485a69bef034413585e70b06169c05583a9075637ca6fac3b7076637ce5e78dab17ad37c62b780b705f937a66f480729bdf15bc05782fc9bdb017c329c18f03a90fbe1f7857a8b2316443294deb86220be26f4c5710a6e14a402180450921379e2a7857b1b07360c2b44de5808a363a6f1c0d300e537861e9839c9bbf15bc6eec0810291376e2b782fd02ee05bc5f28443165517f62b7850101760be22c9c5930bf937662a4842b0ad9375e21c8dbe9bab15242ba45518aa215a26e9c54f0af917ce33685f29ba305dc17c4dcf8ac21514219856c9b9b01240e24dc98a8a0fd42158dc89b9715642be4dc78212371a6e4c1170801371e2a2829505513716085814e9b8715241fa842d0216100242cc2bf10b137062a4829502220aa26dfc5450ad9196e32d85249b7b0aa402681c48c4f19c43134dbb8ade0b6c16e829b042d17d633285f49b730a0405e4db78a1e15d26dac5370a5615d26d9c4db06720e726d8c57907df141c33786710c990fa61f480b107dd36be16f8dad8106064410b438386460e0a6d5c085078a0c8c1c54da98a960a9a6d3c5cf0cd2179a16fc56f05bd369614a82a69b4702d405c802c9b4301841e2835a9b3f02145598d9d878e0e2a6cdc56108ad36661e780bc9b2f0f041f649558ade25526cac4c90986157c2b641ff80b603640ff80729b27016c10180729b230d3c1ea84218c2619a430f4383810a0f141c1441d884214cc20e4d8d95521124559445b810a0c746c6445788b602ec22b4d8f80b6036c0394d8d871a0ef41c14d8b877e0d6a0dfc1bf035a00b26c4c6610c5f19b43174d878a7214b46c2c4df0ae9360e32f8d818ce219ba6bfc3f707f200b2275c4e909d602aa6bec29305c60b3a6bdc19303b5261e4c3842712c135e616182c51025) (q (ReplayFast.packedGroup 6 0x2cc0298dab07162db4189831d08260d3c1b48b689c7f38fc756c3bb1d0a37d271fcef51e0e05bc71f86130c2a185c334865d0c9616742d585b91e1e2df475682591d0a2ec2788c25f17253c3e1598f069e1b0c141384e4985662ea271fcf0702de014c72482b3017602dc0598ba91b560e2c5d3802b0626104c71f81da9c933bd47838137054e05bc72484cb05662df2724cf0702de014c7868e491e1e124c7358f11094e0acc5d34f1185662ec2787c0bb016e076c280818f16b9392603e8ef51e0e05bc0ab80bb1e1e140403e8ef500a6124c73584a7174e2cf47248b849e1f2ec45a38b931c93095c7244f0d816e014c0ee81d9092639ac74284a5179d3c1e0538137054e05c40b78e0102ae014c57d8af516062c4477a80c7158e2bf403d8257015616ac32e86151e1a2c2c2658f069e1b02ec05b80b300a636ac1c58b0900560c4c18e81db160a124c785c36906a13c2624981d69e0f2c4c742c0bb1cd312842804e11877637d256ec513168d15b659f8dab1679073628e8286814f04dc153817102de055c05d80b300a615b415b80a7166e2ebc0ee81e703c607340e780c7172a2d3c1188b7d00f62b7417f8e1109fa2ec41dd84cb01562ea42d58dab071619745d383130c2a39a2708c51317620eec70f4add84622df405d80af016615c41458e850a2614745d884cb17520e1c74b838a8adb04dc153816f1c02014c2b78af51606031c12d856d061e38f40f3830515ba1bb4175871095bb380457a816f16060c140b88b11158e055c2b780ab1bfe169c10f86690396179c57e8271041a140c70889228adb38042b68ab9005e05c45888ac702de2c0c12d8af5018e055c0298f070156169c33485c30b2a1674057806703ba05ec04482ff043e0a0a2b6ce0102e22c44563816f1606096c57a80c702ae014c78380ab0b4e19a42e185951d8e2b74018806703ba078c57b856d1d053c1e03d807715fa3bf455c4ac787660edc5858dab1611029e0b78053056e3b2459b80c700ce16542cb86690cd6169c2da859f1d5a029c1278255172a2df40e58efd043e02245634ead82de2cdc0638171175e055c0298ead15ca038408f8413174e36ac5d4807d076602aa756c16f166e031c0b88baf02ae02ec0298ec7158e01dc05583b3075a0edc7568ba89c7b2e5415b8afe8adb38040ab8af715ea38f42b645dd8c561772782c51309f12d362b78b4d1c5e2dea781cf03165508c60c882309e070b345c94f018c16186a77fc51305153bf603f856f0466086277dc51309f93be673d80aa846f012411b819103813bde0638b309deb020c7204ef381aa0a0a118c56f010608c410d4ef18b8e05ea777c2cd02793bae02980c11dd53bb605782829dd702240348ee99d4a1682773c56f1da13b9603d820e828b02042b78283015e03540a28ee39bbe03ac0aa4897810215bc00a804d0092225a770c6730c0319b43004ed182de0be2766c61506a11696312860b0b493a1606a823d05053a0e03f80d5047a3a122c7c58f0c4938ee294853b0551162e2ee800f0c56162a708ce01017605c427e8b110aee2c4a6fcc36d1ba702ac6fc80689493005401f889782aa051a153c2a7112e2234447c2e106191ae628a84fc8adb02bc6e98282854f223c2b782a705ee2c7c38485290a7615bc2b68a4905510a9e15386b9061a07746f88e0702de05cc57882b50ca62c626e9c23d02a90a9e294853b054e15b2524c0ff0212051a2b6c6b90a5214c416282bd121215b421d88f4911f0b0435c46638cca198a440c5af015520f658f8e0116051ae62b7820b100a213441e82e105ca1ae2420c461078211b241ec20b107a19cc33686010ade082c4028ec5109920f642688811096374c226844f108220f4443c43108cd220629485310ada10ec42046b9861a205a105c56f0416218444086b9110e38044478b951606015459b815b149202ec0b88baf1c222df410e8e4100562d941c5824f175201f41d98e569c23033403d824d1c222ec427e85010a06124c6fe8e83076e2d942538ba69c230eec7084a499c02223c5818b3702b601545ca86b90ade052401380291bd62df45248bb11c220e9c1da838b17513846126807b1cad292658185310a723aec1e183cf079a2ebc2348ba70846104c5244deb8ade08724aac21d16f9223e447889785fe2554772488f861622362b789551239221e43088810616221a35cc571010601fc12386b8910f218458e8881163e15bc770888112aa2c7a440c8611bd63afc58e48618416218476a820b111e21842b782f705fa09cc13f817302ee38444468b291636113c44b8881110e07e42188132912f2c6412a8e83092613b427c8e3a911f21842b7888f04e60bda430c861112e2c7c766827312a93b3644b8b1f10c20bac447495585c60bac4da48979c020c344308955136a0bac44b495590c20b8c44bcb03056a07ec5b248618a5214ec2b7895510c209cc48e8ecd1da238041748b03056a0aec5b2889703e60a9a768cee5163d3b362b782f68417082c76a820b1d9a15bc0fd8ed11daf05cc17e4ed195e20ad458c420b84163b8c58f856f0de6087c772891d04322c6c76882b1162e3b5c58c4ee585d22552771c9550a5214ec2b78e01061a24741748b0305760ad444b8b6503ee0a9a766c20b1c8625542b7830b123a0ba47668b949dc30c0448e4deb8ade) (ReplayFast.packedGroup 6 0x2cd428a8b429cb302cc2b78187031a3c6a6fdc0c700f22b744aa8df501762b1c27e850302ae014c78c8ea11cb202ac1828dfb04e13a8605d8501016615bc1d983b71cce0c146d38187031a08747574e67893e2e6256ec0bb158e13f427181e715ba3c6406385111cb20eb45ce4e59814e2b1c72e80791bea055c029858f1cb1397678c8b1c95bb2b7459a4e5981762b1c27e85030a023c6424f851117322e74714c36d07b525566fa80bb158e140424985a302e613cc733815700a620f459b8955175e01e40638e590b5e079c7144e5987660edc5d48dab174d37d656385a302e637d412d824f1c533c645ca4df5958e168c0b98b6504a23c645b04ac78b4605cc5638b4d969a097412f8b64969b2de412d8bb0958f2b1c2d1817309e6029c0ab80b300a615bc5a68b7916562d1c5d88be51bea01e405585a70cd216547148b93043a064478a8b5c9c53029c595807902ae014c6fa80ab0b5219ac2de80bb01660b3409e800108922f5c6d5838b179e0c7473e8bc315b60da47068e2917bd2d3656385a302e613cc0538b4d16ee2ebc5948e5917220b3475083b5077239745ea4ea19cb22e440c680a7165201e40ab80bb0166014c05585a90b5619ac32e85d90c2a084c2658bd51b560e2c5e58313063a12547858bbe9cb3029c594807902ae02ec05b80b300a615bc10e802b030e06441c58b5b17aa078c1da85af092612541ae8bca969b2b1c2d1815700a60eec7928f271e5201e405585ab0cba185478f8ea11e4239640f381e316993c86059856f030e08747904e5982ae05cc1878e050bb639641828f2a9cb301e41dd8e591e5711245cd4f298b4605cc18783bb014e055c059856f16322c7c58a8b1d163615dc0f38305043a1c440c38e589e4f168c0b98f25061e0eec053815700f6110c58c8b1f162a2c740c681e7060a3962792c3bb158e029c0ab80bb0166014c22182a716323c947278b1b1d8202ac2658dab071616ac7448b2306260c7432e8b210c2a3c2a792c0a702ae02ec05b80b300a615bc10e8efd046200ac0c38abb162e01dc0f185af092612541ae8b229e4714741f64f2188922e1a78fc0bb0166014c2b78379071600ac189831d043a2e045af8eaf092a3c2a766c36d07a938162248ba8958f13cc05380c70182032c58a8b45157a2d0c70685db88922cfa2d1ce67014e2bc42798b11016602ec2b785a315fa0874015838b0c0d16be70281d28b47399c2798b11158e2bec2ed80a715e201e40ab80bb00a609542d18b130a0213f42498ecd03a6175c31585af015603240658aff0a2a2c3a766c1e71e322bfa2d1ce6715f609542798b11158e029c57885a30c0f112458545a38bb602ec05980531b560e2c5848313063a1254582836906a2186431585d703d2074a279ce6702ea2bec27981cf1cce05d457d84f303ce2bfc78c80a715e205dc58181e315ee08c457e82cd0bb601e412d8af5018e055c029856f1d9a168c303894e9d9b2c4c29b85310ade084c4a485d9095219ac6d585a916160ed4055460782ea399c57d84f303ce2bfc78c8b13014e2bc40bb8b0303c62bdc1188afd059a01e412d8af5018e055c05d80b300a615bc2d184cb09ce13d44a58b0b015614746d5838b0b562c3c58483130cba0db476645a38a6e14c458984a9099636ac58544f39cce05d40bb8b0315ea0c0c733817515f6176c0538af100f205dc581825b15ea031c0ab80bb00a6168c0e9849309e6140457f8b13092a2c246d58b0b076a02ac2d385a90cd219ac2ce85d91e3e2bf416684cb042513ce2ed80a715e201e457a80c71606055c0298261061e22346d38b1309e639622edc0b30ade061c0c6821d15f9168e0298e6702ea05dc58180a715e22bec57a80c700f2096c0ab80bb0bae173c31586690b5e179c2d18e3d061e09c4446850309d613f458945a382ea399c57a80c7014e2bc403c8afb02ee2c0c12d815700a6175c31585af0156174c32e86070bb6168c05d8f1f15fa063416682f1042613d477d8b129e3f029c0ba8af100f22bd406380b30ade086477e821f1e0e2ae278ec3b5077215b272cc25d00a6032405585a70b5619a432e85e70ba609c40e9850309ca124c72c4da7849e02ec28084fd0926140c0e98da704e13c6e10e8b329e2f05dc59b4e67856a399a32cc66d0cb21492787c51d0515399e59880a702ae02ec05980530ade031c7878177056a2c645bb8e991e2e3c645bc8e6716be0874015838b1d4311245b74e679cce096405585a70cd2170c7504f1981763bea78bce431e1d3c5602981e31e2700cc0334f0f856a3c3a723cea50bd5385e07280791c2d01b6723806c92ab02cc2b78187031a2552787c2b316c93c1e01780889def124c2804ec7972608c45ae47478a6214e403d807700fa2b0c5c38eaf1b563834209842308d21d1a71fc257049a2e52053cf0702e205bc05382b3175d2da605d83b1076a2f2c5f28adf894e1402173c4cb17a9029e053816f02ae02ec05980530ade38fc77b8b6516623a6456f8b6916be072c10e821f005606441c58b4916de01f4173866b0b3e02245608efd16c20c1412881ed1bfd0b9e2d485c501560b9c0bd4b69814e3a64783816f16ca3bdc09b82a702ae02ec029807b04ae02ac2d5865d0c2a2da45b784cb16f214042498e6b093e2db256fc02f00622b047638ade96d3029c74c8f070176))) (q (q (ReplayFast.packedGroup 6 0xb9e00080a709e63bd47278157167a392c584428389e609b4000826f1dea038c0538e4f02ae014c0b985b9059a095c05585a90cd616f42ec8955027a00241078213043e0a0c5e58be51b560b9a141c0a709e63bd4727815700a602ac2d6864b0c12000413680af089237cc2bb82f105fe07ec141426f817624ec7088bcb16d209ba49dc4fd15be14545e583ad179116e65d3813b975e36ac70240e39cb23aba000c0a709e63bd4727815700a6255449d800116562c6c07182590155000609d8ba30002055c2dc81771e2e385c58145b9974624ec4aa80a709e63bd4727815700a605e46ed8ac7015609642dc80e515f92b1e58280e5158d04ee5d180011276255405384f31dea393c0ab805302762c1405585b902ee185e5be8259176116e62798ef5014e055c05d80b300a605e46ed825915fa2e4420984491caa2e1c2dc838b0c960c4c18e8617069e0da45c04b058002055c2d386690b862c145edc17d1e2d2c162d5865d0b6e169c33485c31746000405381570ade05e474f8bda958f2e8c49d84f3017602dc0598b1108922c2c1c58ac7063a2c125d1c001023a05cc2f58e05014e13cc77a8e4f1276055c029800112aa2ec45be8259015602ec05b80b307162b1c18e8ba297b7055c029856d15ea2b2e209811e800324ec4aa80a709e63bd4727815700a637dc055800101c724ec4aa84f3014e02ec05b80b31cea0e2c563831d164100067508acb014e13cc77a8e4f1276055c02989551bee02ac2d4866b0b7a0b3409e800b01ca00041b7836d17b62c3c09380e315d93a8656580a709e63bd4727893b02ae014c4aa8df70156169c334861f1d9a2e2a742c36d00d13956029811e9c67063c7194acb814e13cc77a8e4f1276055c02989551bee02ac2d386690b862b2c7428e55170d3a164aa8acb1cea029c2798ef51c9e24ec0ab80531bee02ac2d4866b0bb20b34750820f043e3a12750c4f304da02dc0c38e9983f60752742c4f304da02bc0fd81cc8003029c2798ef51c9e24ec0ab805312aa37dc05585ab0cba18542d4866b0b7a169c3348595016e0d4424981d903ba01ac000813c9ceb13cc77a80a71cb70a9c7608b2a9cb311245c84dfb814e13cc77a8b1b02ae37ea72ac4f31dea2ccc0538b1b02ae11245c88dfb82ea2bf470b82e302f537de12b8f10959724ec4aa80a709e63bd47278157017602dc0598053070e0e2c1c68e0d15962e4c5c0825f158e02aa565c93b014e13cc77a8e4f02ae02dc029825701562b1c5908acb005e39f459c4ac78b56197430a85a70cd21654189802b00a600d41b4806b06a2077478449b5964200d41b48068927725542798ef5014e055c1dc83b716562e4c6ed8be5176205d41668b471c2e2c4a446c40701ca047a2b6cf17168909b6136856d1c862e522b6c4f304da15b47308e851741162612b82cd001a0df4109456d814e13cc77a8e4f04da2dec12b815700a602ac2d6864b0c12029c1368b1d09e6055c7428ba1166a15b45cf817505662bfa2b6cef516f6095c166857706060bc2277c4130aee24ea136c4f31d0a09b2275c0530b1109b61368e43166e13bc2798ef51c86168c13680a71c9e055c029856f168e3c7405585ab162a2ccc187865d059a248c48e8615099613aa277c26d1c860c0459b44eb9e3a02ec059805309e22cfc6d5838b167a0c4c18e835106d22ce2137cdab17a909b6183826d09e602ec27e8e43061e09bc2758ef50b46029c727815700a615c42b7856d09de2cac5c98f031b7a247412381f11bfe37dc1bd8bdf1c1a2f5a277c0a709e63bd4727815700a613ba2b6c0a709e63bd4727815700a62ec4277c4e903e237fa274c4e909de26d2275c0bb09fa13cc77a826504c613ac5d88b7d1caa088476c44eb84ca22341318265017613f42798ef50ade13ac49187ff09ce2e4c11081f716b913ae1318265017613f405384f31dea393c0ab80531e0608342758e550b4e07dc3348b4b0b2a3c4a137c4f304da390c1878ef50ade09bc18389b9123e26c410682eb16f909be2798ef5017609b427e8e430b460c3c053815700a60c1c727856f04de26e448f89b109ea3c0c5d8426d89e63bd405b85710ada390c2d1826d1bf609123dcce75179e0ec45eb45eb975e05d4581426d8a0613cc77a826d158d166617587b884db014c01981ed00ce166432e85eb04da3c341108b7c958f13cc77a80a702ae2b1c0ba8e5915ee2d3c58b8b4b059a385a72cc4f3016e37ee0c781f703a92b1e05b8b5b03ee2b1a6fac5a7015536f618282cd10b915b62798ead0a06029c2798ef51c9e055c0298e430b4607c42b64ac78a5214ec0c781d7095636f40e149559d0a13ca2d1ce3f04a22df22b6c0ab0b4e19a42f3830704e113ce0538157017602cc029856f09e6168c0b98ac709fa140c6fa856d16322cc45b28b771d3201e40638955061e2d84182826f043e08642888b5f08d22b76166891692ab3c64563456d958e13cc05980530ade25542b68b45018e37ec78c8b9f060a369c0c3818d15b937ee2b68ac709e6079c78c8b9e95bb08745c8456d9bea02ec56385010926029c0ab80b300a615bc56e856d162a031c6fd8e59043a00ac0c3838b0b5e01f45924e599c9e2c6c0c685ae9bf70ecc1db8e5a8adb2b746fa80bb158e140424984fd02ae014c03c8dfb1cb23a842d783b3076e15b2750c0c90196) (ReplayFast.packedGroup 6 0x3bd45c38b05170a398c1e5888d15f92c1677a8319014e0f045828b8b16f636f62828e28814f0004029846108ba101c1a7836f06da029a582cef500be0f045c58e051689174e4ab825f00f2058402980ab0b5619742db8009000236f455f85d3160a111c5e28e6316eb0adc5854b058002014c5b68e6307962bec446c88d08c1174e12f807902c2014c05585ab0cba174c2d386690b2a0d2c5678b6f1d1a2e6c0f381d30006019a567c07900a602ac5678b0516c12d265ba846316e52c1604185a70cd21654029856f043a06445a4803303da019a567c3190106014c05585ab0cba1854000856f092a2d141ab840708c20f0410e8b9d030e2c1255fc08300f2014c0558009000215bc1188efd0432087410f801d030e2afc5678e718796118422e80bd082a03742364acf8b4e19a42ce80791e0e2b3a55fc07900a602ac2d386690b3a2afc0198e5501122b0272ac053092a078c2d74abf8b4e19a42ce80791e0e2afa6dec25f00f2058402980ab0b56197430a8001170e2d7c5d18b851cc62efe15b8afc974700040298319092a0d5c5a2840717162d761e0846092af002405280011726020c7208b7912ae2e8c3dc49579726020c7208b7905c22d340b080790002014c05585a70cd216544ab8ba103ce2d745e78ba39cc62e3e15b8b1296bb00045ae836f06da2f8c5ef83c108c611725aec08300a615bc035802f00662b6c7388b5c92af169c33485951726020c7208b791e2a3b1a052c3cf1cd20f3c0068213014a254675e84f389e62f141d48ec3179113ce1d883ab09d73b0c5e8421384a2096c5b040a5801a0f3c0b0807900a602ac2d5865d0c2a174c05284eb1dee084a275c3cf1d79084e029856f16da2e145cc8083043a079c0c381d2814b00041e78461080e014c05283191dee0d5a053cb8b08c62e3a052cec3014d00361e78efa801336f42218ba30012003472c8bae801b029403c8161059a0032052c0c1019613ca006cbe504b23a7c6d58bcb0772014c05585a70b5619a432e859d0b2a18540528213173e00341078bdd1c1a395456c420f8ae215bc1e985050a3e255c2788950801b014c05585ab0cba18542d4866b0bb213ac1a881dd03da003418a8b5b041e2efc0c7848f00a2087c0e242139b563a7c5f28bcb0772096402980ab0b4e19a42ca85ab0cba1854052805f0b5219ac2ec861f000239145ee821316d32da4702c49303f60762109c259001a084c70284e707ad02965f28bcb0772014c5bb849505e20d42004cdbd08862f945d18dab17960ee40428079172239045bb825d092a029472c8baf02c20022052c0a5174500260428e4116ee3a7c6d58bcb001213ac0f38b9e9d3f36ac5e5836906da2efc22d8bdc801336ac5e5808500020024722836d17b939d62548949892a252272cc0011c0d39561118f0693e313944f84e519c8a2d0a725c0010ade2d9417c82ff02f62cc2722c0850c2d38ce18e8e1781aa0e9230bc3bd01ba185c1c547d989ce13b43ec4bb19bb62ec2702c56f1255029604280010ade02fc06480c10196029410e801d017a0ef45ce8efd15a9253e5eb85370a6215bc2548e8d129d37ee1588b6e9b7b00042218ba3010a36ac1e4838b17960c4c18e8bbf06d22f6c5ee83e5810a0f241c5801f07ca13f25edc3ab019613f4280850309260f5c2108b689747110c2238bd4968b0ea4029831916892da60298b4586da0d42004c0530ade390410e8b770322096c0048b5a9673187c1eb4b2d831a2c160f385ae958f02141c5801f07c925565688247044636f21f2c08507ca0e1a49dc4fd0a0609c230bc01f01790f961f280bc8c13035472246078ade176e041821d00560f241c540a780a615bc5c38bd101063904065821d06da2dbc0c8825b16aa002605581e3006616ac752806a800302ec0538001019203040658009163a2aec5938e0d0d7239d22dcc407023d162e27e8adf173214545e4456d97ca104c58944f395b238345ee44ef8ade13ba052cb9115862e2c2248e0d170d002600080cb0182031c55e8b431c1a2cfc00482e1089215b2004c001018e030455e80cb1686383459f84f31dea2ccc4aa8b47099615bc59b8009059a0c5c59c8397125d002600080c701822af40658b431c1a2cfc2798ef5166625545a384cb01922cd405280a71c9e02dc59b85db059a2d140ba8af501ca00247198b2c8013014c019818b0b16084a000c4f3014e02ec0008009164636ac56f8e7485e3001403442e78b6202aa071c6071621002600084f302ae02ec071817702ea161c00485b905e236ac56f8edb059a16ec70b82e68b772c4c1da8b0a85e305d40bb8001014e13cc77a8e4f02ae2cf42dd82f08b733bd45c28adf04dd161e2c3825704b22e9c56f8bb08b0f3bd45be8b8515be37da004c0e302ea05dc00080a709e63bd472781570176014c05585a90cd616f42ec82f11b562b7c2c385b9027a002407282131ca22c4a2dcc0e30b0e169c33485c302ae0b345ed45878b4e19a42e1817709e63bd45be8dfb16650bc65848b85174e039477742e79e3a2d1a141c65d0b0d09be75783b5172509b66fb861681c7000413680a709e63bd4727815700a615bc071826f050605e44aa8ddb04b202ac2d386690b860b9c74f8b4485cf13cc77a800101c6029c141817912aa376c12c826d04de393c0ab844905ce36ac59f8e4b1615)) (q (ReplayFast.packedGroup 6 0xeac27e85010a06124c21043d580ca002c00480790002014c77d8bb1077218443ec86f10c2a19742d580ab02b20f547288b3e87ab002c0328efb17620ee403c80010c221f6402980090de2185432e85ab015604e40ac86130cd216741bc83e51d560f52378c3b906960004230840708ba014c37883130632201474682f106a92016042838a8fb3096412e8b4d16be2dcc04180dd0f4737c405e46f187720004230840708ba014c1a7835706de12545a446118016019477d8bb1077201e4029836d0de21bcc30884950f460964055815916611846029806500120004230840700160d2c77d8bb106da1bcc1dc85310a6e12a403c83550f12184c09c86690156170c30847a3869615bc7468495010a0e2c5af802b04391e261dc8e7908430d5421083da8de70ee471346f186da002c0328efb17620ee4004800108c2101c02983191b21184612e8e4a80cb00042b7800b00120f2c03285d385fa2e9a032c0010ade002c00483c100ca0bf45d54065801600241e380010ade16ec308800b00120f3c5d8806506da174a308c009078e002c000856f0b760e9c03c800b00120f3c5d8806504b2014c09c80ab0b56197430a85a70cd2187c1b68b4507b613b44f845d38ade132c49345bb85fa2ea2032c00b00ca16ec77a8e4316f916ee00483cf078215c4032851f06da002c5d883c707960e9c05a81370a6e14c42b784a90b76086410f85d302721844310c495041e2d82308c56f1cf2252a2e9c5bd00f2014c5678b9b16de079c2828dfc8b7b094c12e8b608b77014c0318b7b16be079c24a8e4c80cb002c000856f00ca3bd427ac2fd16f901960058009079e2ec41e383cb07820e9c05a80790002014c29b8531095201942dd859f09ea3bf45af825d17463a9c72944f589ea056455e459f8ae2021c1d0859e8b7715bc5c38e8d1752086473c82f904f2252a2cfc56f125e24c4278892c80cb002c00483cf17620e9c05880b9016a01e400080530272019427a8efd16fa2d7c12e8e21166513d60058009079e2ec41d38ac31582097455f4065805e022c2cf866b0c423b32005c0090002002c05f80c70182032c55e807f00ca13d42758b3d1662398c15b8af489eb0f041e58bc880cb002c06380c101962af403f80c9166a0f5416680bf0002019427583e51c1a2d0a275c05f0179019600483c700c90f961a585370a6215bc77d84a9167e2d1c59884cb12910f565998efd157904f656a8efd171502965c98efd15b5019600580cb01820324004856f07820f3c0538bd1173a2b5477e8b8b059a132c05289270192032c5ce856f00ca07ec40240a5869614dc298856f1cea2dca005c009000215c42b780a504120b340058379010a36ac1e3838708ba04f41ea85bb07ae2e642de8e9307ca13ac04382231be613d412388628b7b0ebc7348df28b77021400483c707160c746d58bb5000211741898209026e15c42b78b6d0b763bec5cc85bd1d26021c111824702a21e222dec1e7006a014c1b9806b0b2e19ac30883308b7702141e383871b560de409b85370a6215bc6f984a9075e3a4c5e4808707c205443d287d90f510f5609e800900160f1c05282cd04ae0ee41d583d51cd202141e3838b063a000422e8387059a082417085710ade3bec2dd8e0d08c60f84123830f0b7a16fc494885f04ca24422dfc36f06d22ef22dec13702a215bc5cb83690f4516ee1588b7287ab021400483c707160c74000838700f204dc2b78bc31c5a0da40a887a2827b0024000800b078e11742308407010a0e2c18e83131b56029412b816100f2014c05585a70b5619a432e859d0c3e185409e8bb5006a0f5c5cc83d51d26088c04643d586e60f521ebc08507160c7400f83870ae2391470b80bc827b014c766834f06de0da45de84631771002e05282cd02c2002403c800100a6002c1d38461080e0f5c2dd8bc51cc62c2c072811f0b6e19742df813c8b770024052800b07ae00041d3845d059a15bc1da83a906f624bc37886f307ca2f7c1f180bc89d70b842b78b99167a0c3c182891c87cb13f428083e1093e2f221ebc34b07620eac27587b88017029412b8161001201e40008053015616ac32e85b70016111c5e28e6307962234585426f87960f3c5e7400b814a095c03c816100a602ac2d5865d0c2a16a433582cd00120004223826f08c2117420382f100160d3a178c36f06da2f4c2318bd0801716f403c800b027909be052825700f2058402980ab04de111c1f285a70cd2187c00483c117a20db41788b9b0a0a0f5a178c36d00be01e40b08053015616ac32e86150b4e19a42ca8b6900a60bc21f2c26f0696029412b807902c2014c2238b6f1d1a06340f485ae84df00241f2826f17ae16261e78e6887cb37ec137c0a504ae01e40b08053015616ac32e86150b5219ac2ec85a70cd2187c00485891d9a000402980a708c21174203834f06ae0dbc249850117be118c5f140a787820f3c5ef40a582c2002403c856f014a02141e3838b0056029c10e800106f23abc1dc83ab17260f945c540a7878e02141c5802b0ade087400083c7010a0e2c18e831306f2014c7578b81014e0da430986150cd2197430f85ab07aa02ac5c583e51bed02960048001014a255c2e983b90f7209bc73180831c8216ec15b8e9a8ba7255c12f8161001201e400080530156169c2d586690cba187c30a85b70ba6) (ReplayFast.packedGroup 6 0x245a6878884df02e405a8005054e00041378e71078e18442658bc48f1302d4000856f0d7238040a48027043a188c6d586f396da1bc615b8b088c47001415385830c46132c2c546b981960e9c05a8005054e014c2b78b23165636ac7608b2504623bf410c807d162e2aec10f80ab006639ec046425f8012097c1be80b90cd715bc05a80010b3b05240138e9886fb15bc05a80010292009c10e8e01000a0a9c1be83c70b3a18960b28b131616182e2658afc8b3b37dc00282a70c4a182c2ce8495171d189606583a70b7a162a1bece010ade02d40008149004e08741d3800502d20df2311cb13056e2de2305cb93092a2d7a1becdf70196014c2c1807b06f9160e5df8b5e84bf032c1d38005054e014c595825f0b063bd47278ec1078e05a41be4583800a2cac12f836d01960e9c1538b19092a160c76083c70b09160e002805304623bf458b8abb03c6160a2c2c00516562c6424a834b0a6214dc254825f01960e9c0298169165215dc3ba837d8156169c334861f1d99002630e813d000a00042b78009163e2eac0408e1d0292006c075837d000a20f458f8ec9054e014c1d383c9079e0f345d48baf0c462e9a1f2c0811c3a052400d80eb06fb189405e40098c3a04f40048efa827b031c0658b42801300141e78169079a0f241d380b9016a04f412b807b0c3a0004029856f0156169c2d586690cba16542db80090c16161459383e51c0205241be8b0e8c17001400080530ade2c8c0a4802701d62ba42f8c0310b5338e40334585800a0004029856f0ba62c945ea8e0102922c2c1bec0df1595002609e807b04ae00141e78169074e014c05585a90cd616141e683c9016a18741be83d700122f421bec07b000a0a9c00080530ade2c8c5b68bc5029206341be80df01d6003c0188ae887af00141e7816907920e9c2e98b2516de38045ba413d8c3a0014000856f027a182c77a8b8b16360f5c0408e1d029203ac2f884eb0c4b03540aa45f1800a2c6c7008afd0ade0204000814901d62b8401882a700a60f241e783cd0be22e44308862386fa0db420980690c430d3c71585948c3b0f0c35c461b800a00042b78b1f16fa17be04085ee8c173bec09e8005016a0f241e783cd0c1618442f8816904b6002209ec0c1019604f2004c07d074e001402980ab0b56197430a85d3164e0f940048e011cd62c3a308c005000215bc59185ef1709182e00280010ade2c642f78b5e8be30014000856f164a2e1c2f7ce65029105a60b281691622380459445d380fa0db402985bd0156124c2d384f90cd2140c59c45bd80a601f47298b448b7739845d045b1874e181c4a8459d9d3a2de227bc51109ed162e5ba8b6e8b0f125c28ac6590c7113d65cf841315fd0f5e1d383ab075e0ea46f98adf07ae2f121f2c3cf07862f721aac16102c62eba1a9c4a11e0909ee335861c80db020c05e4065810a0e1a001c0530156169c334859500d6000c2d7400b8ade020c10c827b017900262498f04800b0004004800b000a02fc06380c101962cdc55e807f16860f043d1400580da390c03683551dea0014032800b174e2e546d58adf0b463b6c1a9406d800215bc17e826100ca00141aa806d0b1600041eb800b1db60f921aace5909ea138c002800b174e0d546d58eda89eb01940058bb11df613d40008e3489eb002c032800507b73af45d3406d800215bc17e800b00ca001403683db17620ebc1f2c58706a50f6e000856f15be174a1eac431083d01b6000800b00da2ec41d78e0706ab2d341a9c005001200040328461080e002c03c8053174e398c58180e502be09c605585ef023d01b600280651df601b4280849f1cce093c5b6406d8016019477d80051cb22e9c0368dab07522ea2036c005001200040328461001601e40298b65174e2e540f38e63082a2c0c5d6815f06ee01b2002c00900020194230840708ba002c03c805307aa0d541388e691762390c1dc8b9507ca2cdc129836f02b202ac2d385ab0cd219742ca861500d200141a7427186aa0f54032800b001201e4029827117620ee437885bd0c2a19742d580ab02b2390c59b427186aa0f54004800100ca117428a83db076209c41b482f1010a0e2c18e84fd158e2ee2138c06507aa0d54004800108c2101c00585150002014c2b784fd0a02140c249851117562dcc5ce84f505f2079c1a982ff04e1145627e851116e6093c5ce43db86aa0f54004800100ca1184203845d0016014c2b783db06de0f9417c84fd0a020bfc28184930a2213d45b98b9d06ae079c138c61b04e2182c2f844f586260c644028bd087cb2eac2318bac87b70d541ea800900020194230840700f2014c1ed80ab0b4e16ac334865d0b2a18541a78313000a0c64402806b1736079c5b743db82b204e459a856f09fa3aec288880103ce2dca1aac3d5001200040328461080e002c03c805307560db427a8ef507ca2ec47218b7d172a096428283db0c46189432e860b0c2a16c41aa80ab0272083a27ac36d07560f54004800100ca1184203800b00f2014c27a8bb10b7a145409c86f301551456298834b0a6e12a4310878889eb0db402983e487ab0d2c004800100ca1174230800b00f2014c2b783d507ae14545d887b909ea096430880ab0b76132c2ce46118ade056417e8b368b3b0c642d4866b0c3a0dfa27acef50ade13d228ac4fd0a2a1086218846c87cb)))) (q (q (ReplayFast.packedGroup 6 0x108c05a8031017e02ac03d8afd0e8e2e4205fc0530b4e16ac334865d0c3e16dc6de8b0f15962f72018c05317262bbc5ef807b006237e205ac005054e2e7c57f84f515c62dec5d08b9d0aee13bc018807b06da0834775888301322b12035c0050002014c58e8af11c9e2cac06483b90156169c2d586690cba187c30a806b100a0c4c18e8b2106d20d3c203841308c22ca2054c00500a6380458e8e4f165603241dc80ab0b4e19a42ca861f00d6201418e89b480d7001459583b9163a03241de8ecd164d001e1e48e68800701a46d58009000a00040298003014602a40b483c708c2201413a840706260c74700841716422c745918b190b7e00d40f3862100d5000e0348dab000a000c5918b6d1c021bc2001c00900d2084c05a8085000215bc0018e01029200a41c5837d077a2c3c15b8b728007084c05a8379000a014c5958b1d16323a241dc80c903ce02fc402831d16420da4001858d000e074a05fc005077a0f1c2c28b26816b36ac002800100a60f24303880500520c746ef8b21163a2c8c58c8e4f163600d41b480c903ce01ac2ca86690b4e173c0558e6d0756124c27b8b2680d3001415380b5017e3bd41378e010c4a02d405f8ef504de15bc0408001029203ac013800904be38046fb806900a6018c09e8bc515d62e1c018807b05e202ac1d38e11025e2f52178c05f02f7014c2d386690b2a16a209ec0b5017e3bd4137856f010200040a480eb01be00a4013800904be38046fb806900a6018c03e813d01560e9c3dc83b3076a2f94097c461082a04ba09ec005054e3bd41ea805f00a6169c3348595027a132c2f88ae0827b16ac32e85b700be014c5e7811f080e12941af40a7856e2bc2034c0b50012001415380bf1dea09bc700825f027a1894137856f010200040a480eb1bee0d2c3dc8053070e05ec5c38aeb00f600c405585a70cd21654034836d05e2029c22e417b8ade0204000814901be38046fb8005054e014c03e83d5015616ac32e85b702f616e4230417b9bee014c03e80ab0b4e19a42e18595000a0a9c2b780810002052407583c10662132c5a3830502f50e1e137856f010200040a480df1c020d2c3dc8005054e014c1c3807d015616ac32e85b707aa0f5c265856d023d0f5e0298acb17210f563058b12870f014c5c38b0b17aa01ec2098270827b2e6c5bd84cb174102fe05a80bf010238042b780010b3902fe0028ece816b02d473480bf016a04f47008501093e1bca09ec0051d7a2c8a05fc0b51cd202d409e8009017d09d60b2815d15e9097e06380c9166902fe2b780810002052400d80271c020d2c29885390a0213f405e821d092602fc288825f08c20f5422e425f842600140b4858b00a601f41d885bd17162dcc5968b9c827b02d40028b250632001427e8511164e0db45ed40b58012001400080530ade02d405c83a707860f3c1e6813d02d2097c0a4802701d608741ab827517322f14574807d006202ac2d386690b2a38dc0338e3916d909d6004856f016a000412f8149004e02e413a84a103b50d5e71f85a316f50cc609e805315c22e2c0188e8484eb15bc05a80010012097c0a48027043a03ac7008005079e05a41e1813d074e014c109858300f602ac2d386690b2a09d409e8b7315da38dc5ce42758012084c1e1813d07ad097e00283cf02d20f0c09e83cd074e2c745928b27164609442e94009800a0a9c00080530ade002412f8b1f107a2ec404081491d9200a413a807b04b2132c5d48dab07162e9c1d383bd078e04f45d58baf06da059c6e942758c36097e00480010ae2097c13a8ef507ca184413783d3010a0e1c1c58e3309d509d612f8005000215bc1988275010a36ac1c58b230052052213ac33100122d3412f800107ca0014153800100a615bc5918b2b16322c94137806100fa0ed404182311dfa08640058e71162e2aec05e8169165206240f180c104ea15dc2d784e510a10cc6004825f000a0004029862308c2101c2eb8379010a0e2c0148313063a377c5908b2b1d1200d41b483b906ae184c334860f0661175e12f80010c461184203845d069600245a685310a72175c70083d48baf0d2c3dc800500a62cac58c8b2504de125418c823106ae2c5c30c818903c618ac2eb81d28c4714c40048537069612a45a6825f000a000402981690c460de4042838b00520c4c18e8ddf16422cac5948e8906d20ee42bb83510eea185432e85ab0156030409e8e0d1575188e004825f0002188c1f285310a6e0d2c254800500022c9c5958b19165209bc06e8577092a020c3b980bc8c4700240028169169a097c00083e501960d2c3dc800516562c6459284950b790f962b783e484df001472d425f84be09bc05c80091dea19ac308c005054e00045938b2b1c8a3b02137c00504be029c05a8009000215bc13786111c020524013821d0c4636ac7228bc88c232c9c1df8b22814f02d400282a7000215bc1e080a7078e2c9c5e881490996009c10e8b8a84df14c40048537069612a412f8005000214e41378e4517be2c9c5b98bdd092a38042bb8b0f0846104c527426f800a05a40048b4d016a00042b7826f1c0216760a48027043a188a137c3a7016a0014153856f16562c645928ec100fa08c477e821d162e2aec0c380c11ca9097e05c80b500120014000856f04be09bc0b486111dea37dc2ce86b88c23001412f826f02d2) (q (ReplayFast.packedGroup 6 0x37e02080810ade292205fc04303fd029602a805715f500c670080be8007000c77a8031164a396c0048b230762029458e80091646016458f8ef51636095c0008a891c9e2c540ae80cd060a037c0ee81f51d9637fa06fcef5163e2c540ae8b1b04ae2c74066830500be194c58e80091646016477a8b1b1c9e2c5c11084a11d65029601880031dea0d4c72d408d821238ea018c0031dea017c000857101be00c454e8ba9172a2df40468bb10996029406d812f00e6010c01f8e77048a3a3c3c5412f800207f454e40a580622ea40018ef516fa037c0468bb109962cdc5ca830f0ae2147c5d58505060e26c2046ce69079e04ba018c0df061e000c77a805f000215bc2238aa917362cfc5c38031060a0b3401f80d312462474046858917ae139c278891f014a246a09dc3a9076a2f7a06fc44700022aa400180df01b207e402f81d9014a005c0ea40df81b207e4186828a81570ecc1da8be480130f3456f400380060022002c3c309f9000e0028b6500062e541278057175201e459b8159019a037c76d80ab0b4e19a42e183070305037e5ca8b37019a05645b2824f00ae01e418381e508922ebc1e780df01560ec41ed40df879e033412785a70cd2179c49d401d923e0bac4dc400b879612a2002c0050006084c005844716de2e6c59f8057060a033406f8bd502ea2dd2005c003061e0014109816100f200042238aa916de2e6c5eb8b3f00ae0c14066801d0016021c0c185c90c9616b42f680ab1d6213a40ee8f0c81bf2cfc0b080791c22387a00ecb9b167e0c140008aa900b62f5c18785710ade2e1c01882cd00fe034c48e8923011a02f427383c10a3e247a005c0830ae215bc7188218800b002c2b78083043a064410c821f0006084c0b08079000a2dbc5cd8b55167e015c0ef8305019a16c46ff40058006002c041856f043a06440c3801d002e001405780bb0a0213f406f80a500022a4c5458e911d52015c1828da681bf007400b8001014a2a62002c571010615bc10c821d0322092c00e821f0426058403c80010b6200141e780bd01a62a640008a9315163a447548057060a37fa054ce3d16c1029625980728017002c6fd408d8ade248c5ea844f122a221c48b4031970e2e6c2b8856f12a9002e001821302c201e42b7830f05622d7c5b08b31059a0c1406686eb123a0dec70f40038ade000c059815700162c7c5928b1900fa015c12d80311cb62cac1188efd04320ed458b8abb043e00e409e80c3162900c61308e5c801700c40018b6500163b740ba813a8063111c6fd400b8006002c5d48031015101ae15a8b648063047422485ea8017000c2238b6f16ea02ec77d8bd71d1a14c429b84a902ea2f542bb894f059a2e1c3ee8efd02a1000e000856f0006020c10e800b014a2a22005c56f0006020c10e80010016029454e400b80f2002c2b780030106087400e8219043e3bf411881610062023403580a581b2007400b80b480d700040358aa8811b037473f406b80022adc1da8a9300ae059a018c16100f2002c2b780030106087400e803100d6029c2c58efd010615bc10c821f043a14c429b84a91cde061c104808d01be15c41d082b715722c242cf849505d6284a046c07916262f7c0528ec7179e0394046406b8ade000c041821d003a08c477e8219043e002c03c816102a603642988537095201ac05e41538f7239bc0b380a7001900c600587b91cde15bc0018083043a009c00e8219043e3bf411885710062029c1d0816701b202f4091812508a6054c3e240a781ba0f0405e40318ade000c041821d006200360008d8c801715bc0018083043a000400583cf079a003458f8a89163200c4053400d8006002c1e683cf001a2ea4097c449175d002e2b78083043a007400584fc801b01e4097861d0006020c2b78219043e087477e82311cde003427981670062162c0068e6f00f23bf430e856f010608740c38219043e08c407180e508922f745e58b5b15b2023618c8039018a023400782830b4100c6013801d0a6214e4018812282cf00045498aad151e2a0c12d8039018a04f677c808c825f04bc58f800d02d104be0068354823f0ba43d040df85662bea05fc00115260adc54340b5840a01ca054cedd16c9000e0018e5b088e37ec5d4406b87a2081428e8de90985000e0018efa806304a420d401b80022a2c0678aac80070c3400180099d9e2c7a001c3cf0002000c0048205153900266fd800588920ac45bb400381623bfa000ce59000a0004029856f0012000c58f8b95107a0204700814904be009c01480df00362ea46d5838b174e0e9c1e483bd078e186c10e826d17622ebc03d8167017e02aa00dc005000620f458f856f010200040a4801b004e002412f8ec9054e01f40188b651dea2df41ab84cb176201a403581670b122eba035c05302f602aa034c3a707622b7c5d34031800a000c41e803102b62cda018c00900062e54002883d163e15bc0408001029203ac572825f1c6e165433485b50b4e093c03e80df00a602ac08f83a70766101c2308bae80070024002806900063bd41ab80070062057413a8e01162900c66d5808506f2001400080530ade00c46f98e5f16463abc064814900f600a41c583a7077a02ac5e485a70a0a19a430f83d8806336ac042800100a614c42b78539015201ac70e814904be00a406f80eb07160e241d383bd078e) (ReplayFast.packedGroup 6 0x3ba404440f781ee3772138c05504e101ce126826b00e63b92050c33109b6137405046b982da03c409146b787960a0a309c3c50c250bd60b782d705e91ab6267868b85c2082416c467181320552336c3eb08d119ae18880a708d919a61598cb48ccb11bc241465d8932196e1c3862c8caf10ec233465582120aa2325c1110551190629a82a88c1f139c2bd45cd8b9a1d543078771086a1cfa309c32306a9173630985cd0d6d18ce23684670622029c18646138c1e1dc42a286550aea137c39745cd8c96184c3b1873f00ee01ec18985410c6618a406f86410b9a08b232ac64b0a720c4c39f46138c1e1dc43ba807d00ee01ec25b84bb0ede1ab4131822b0bbe0e243094653862614cc6df464b8e5e1cfc19c8763065e1db423884d30c8f12041f286448c8301dc03d822d0693066c6d44341868200641a4463d81ae027a315c04b07220c741a146238a7e0cc230cc5611b7d183e307873f0c3210941ad83f50e3a109c3a546198c32198431146198c561d8c32186188c6f0a5416f46338eea01e403e83f107ea1d2c225c44f089518ae307862b0cc21cbc31986430c6e1792319c63306721cfa31dc2e505a518de3ba807d00f61354309876e8c6714e4178873e8c630a54154462b8eea153c38e85690c1e1094213873f0e9618961fa835a8c471dd4310c54f0ad1187e1c485de8c370ce4198461989a61db2307c60f0e7d18562a585748c271db4308c4e709a1183e085868a8c1b09fc188460b8a8e051208ac11505e1181623c8477005917ee08b82aa8bf3042c1ad45f184ca08aa2f5c0df0c0517a61d9822c8bcf09e418845e58a8e15d216ac5ff05a9178e14a82d88bc309e428f45d985220b52269c07d00f6134a2ebc1170559174e33186448b9f0f041f380bc89a711c426945cd83461b5a2e4c2d71da5170603e83b507ad16fe00a81c08a2b145424c45bd80ca3a5c40245b98a96151c0e345b79932125464a45b5807e027227dc3c309f516c626f83a2839b08040e6414181ee0a540a045af81b201142d045ad8246105c09a45ab8386071414b82a88b53149c2ba4327864e0c942a145a7877e0d522d1c3f506251686102812e8b3f0374787452580ba14922cec013025d146e28d85748b2b0bcc05e40a782ee029a2c6c1771b31162e18a834e8b13135c2ba458581d2048a2c1c17300ba3ae22c0c043025d15b618f83468a4b05cc05e417d8b8e05f228bc3cb04e913de28b857489eb00ac1a244f38a8a15d2277c3d7167113ae069812e89d3035c1cb809e86430c6c1a3431f86420c7c2a14491873615d2223c48d0ae904f603b813c882b030c73e420f84c2083a202c44d0e8d019e0298066842301ec108435180b20d42044c07701110dfe03e837e869f01641a741d380ae074a045c0770115100e332865a8803199431d43ff8cca17ea1f2c6650c610f6e33685e087af19a46fa400f8cd2003a0b5c60d02d50f56306860487a318342fc43b38c1a17921d8c6550c8d0ea632a863c87171954319437b8ce20dea1c4c6710c810e1e3388636870b18ac2e6437d8c9617221bdc6570a4905ae2e0816a801f160400740e3818e014c07143638ac237621b0c0611b15028603f80a0813f01fc04f42ab8a960aaa0eac05f03a90d7e042838486bb02141c441db80be076a0ebc05f03ad076602f81d8843b020c10e42178106085a10dc08304350b6e2b782da86b71524200435580c20d72091c05d0245027603f809c813701fc04d43318a8e124218cc54908090c4e2a483fe85e3152420142a98a960aa2156c54b05590b762b782dc85b315bc16c41438102050a0a0c0810281051e0408146854f01841af428380c20d8213ac06106b500261bc800884df0004751426d8a96369212fc3231b41096e06d8d9284af017c6bd424f80022ada118c001156508660008ab084270004556420b80022aa20ffc001154907e60008aa083cf000454c418780022a5a0c1c001152505ee0008a8e82d30004545416780022a1a0b2c001150505860008a888293000454e414589b615d2071cef100cd037e32a85e2816b137c12240a984a20334182826a80e717a42ec406980c20d8a018c1e503d230d2004c0031daa000c6f78df10ade0bf400480b31bd6005c0bb80b500190026001856f05fa09840048e5d1cb50026001856f05fa05dc0b980e308920ad45bb4003800638040048e491615002603e8003026e0a9c018816100e60774004883d166e2e5402a815b1dbe2d9477a81f506ae2df45a784cb04422ec40348e56801301cc0ee80030062058409b82a706160dec0548ef503ea0d5c159807d1c022bd457f8145060a0022054c003006201cc0b08203015101ce00181610006037c02d8149015e01ca0a4c00301be016c040856f1c3a05240758de302a905867008001153a0acc54340a980fa077409b820b06f638040528213028a02a415b8b30815305941098e01014a02a406683051c3d05167008af515fe2bdc0ae80cd060a37fc10f822103962bf2004cef500b21c1c584800907a900c60018137006205140ee886103f205820a2c0311dea017c00181370ae20c340a282a70ca607541248161002e0354039416180623bd40008aa9152e0d4c2658ab682a702040b880a680d700a400a83468063000c018813700d620f2018c00300620814001803101be0364097c05b00e5))) (q (q (ReplayFast.packedGroup 6 0x9dc2624ae389e22b8a559cab310c12c5e2a98568962b20141de83a4958f0afc5634b1381760bea08ac33b02292c4616188a895eb02ec57a4b0f8586268a585c3fb00592c2616188a6960b0b0c44f4b038586229257fc2c3114517962b785e495f7158420d4af787a611a257ac21d00562012578c0f102852bbe1e484fc925324a44024aed8c862bae327850695d309cc0d8824a95c7113c5714ae58aaa13b42bc4ae195c228ea571c34d1ae12b862768a32946b139c2788a3487fb0ff42a14adf858a1fca277c0d109dd2b6e162881695b327c40994ad589ca28e2567c34d092d2a262738a889597139c6f34ac785762692562c2bb13652b0630884e7157f0ec433b857a957b0cf455dc1bd06612ae62768746956f0afc52d4ab38ba61542558c12f02592ab60c9821c955322ac161890c954b0afc3a04a9d9dc215ea509c2c3118105f6063817c8b5b05d42d649318ae624c24a4c5551291078e01981e28e5f037439741cd81ba0732225c3f30895083e271820e880b047420247dd82e2293a374c037142500060008d9e8c0f01e403e8b251b562c8c03d8b1b1dea2c643038b2b0a6e14c437441478ade051c0148e1b017620140b78002816f15bc05b801f0172201417e80028e5b05c407c44eb88561f721c9c03f09d508ee1c9823b15391b2626a84d70a061b243964a9d953a027c550c017042d17a626981a30bd1176603c807b0bb12a76058821700560d7a374c4950952173236ec261061d1b4e0d1822c8bd317a432446c98d9201dc03d86b103461cc4116861f09a51b2626c84df0e65194e32986c88cc7098418846538da61b1454e86e109b61b5436e84d308e21914321866307ca193c240832f0d9e1ba4273850706e2188437384350ca52a7626b86c89533067c3324a97831e075a549c29505b507ce0f98dec93e3161409a49ef879e11760bb845c93d7013408d46d78dae27c44f746d789da139c4f5402f805e1b5a547c83d0a1116d606985b4827b03141d7813c863f150c18f8a8b88fa00b2544c54f1b0615e2543c31b06c11b5e06086d700cd03e607c8ddc9507031c0334a4f878e1172524c17305f51976237866509da19724abc04b0135074e24a81d28bbb01744ab836906da3322287c0b90a1e13f2138cee50bba09c2509c0c3011526d629e82f09363303c60983651821255e02e805b17fe0d9460149558dd6141a0bec17d00cd163e2c783d892a308346be494989da125a49dc4ed05d21d1a39ec5410a6a108a391cbc706e62eca38fc4d90ae90026004820a8e3705f478a44758992131c23a8330882b01e420a471788de1202355c54f0af103960af80e48d4b068c24346a18d421a8e21c873a8d431a8402f805d0e7a336415a8d2e8d431a9435386a10e7a36fc02e8061083a02e42af84bd09fe1c5c35186ab06ee1c7c38d84ed0e451c5e38b836b12a11a96350806100be017439e841d129224ec69486a5196d252602e8061083a016c0f48c570d460dac38b47dd8ac21f7249dc06100be016c1b5837718411f76030805d07ea107a351c06100ba016c6308c050822315a350c6a300be017402d873d0d42301415a8c288d431a8c3508dbe8d57018402e8d771ae2104466e46a588221c5a350c6a30e7a0174030841d017202b42af87dd0d4212f41f6893a8d431a9435086ab069a25423eec0b9015a017c0f481f11a5a3c8c689473d817202dc30c845e8d4710cc39e80b9016e018402f805b08be255425e86a31a5a30a4694851d1a2607c44a446a38e7a02dc05c845f12aa12f424989570fba147421c86a292af018402d8c5d1ada07a44a44955892602e4056806100be0fb427f8d2d1ada12546ba473d817202dc21c843308be02e4056893b07da12c439e493b80be017449d495180c2017c02e8cd1056a34a24a7c4dd0376188e3118da89297136c30a49498d4a0d3435046a392921cf402d86a3092a0d3435281e503d230ea351c6a300c2016c0f281e918652526030805b0d421c6c0f281e918761254619493b9a5a0ad466a47dd817202b43ee49318b720922497c18903a709740e943559b460d52496c0b10a0124a61fd89278656150a491c54b1b09247e0a8815501d6377248ec56f0ae9246e1fb8344922b11c4240488d899a382c2bc488382a2053c023809e8c8f139c23886470999220614c81050555218627284730999217e26f8099048d214626e8574907b0f9432847d980fe020c26e81bb049119f603f808304e606bc121402180421dbc33e47718996345233dccc5056232e2010c76f0ee219ec3ec876f004202cc041868f041a0bf434c82eb1a1a0ad465d47718ee21dbc34a480199860ad468d47dd8a220fb23ecc02303aa12d40ed47c5887636fa217c42f0c311ee66c0857a8bef0e2c2fb478b80fe020c13c878a8f4710a431247a188e2120a010c7710ede008405981231b9e1a523c5c4d9048d1e261d886028eeb0ab43b9c0bf06211dc605982fd061a1dbc161867e8edf01fc04081508edb01fc040814c8ec713542ba41998096027a0cbc1970332150a138c07b049a2202072c0e504e1078e0f1818903491d5608682ac8e97011c06a8233013d1d1e2aa857a8e7f0f34141472f8a3a0efc1f5471d8322086a337c66f0cbd1c1e23884848adb01442b646f380da02f404082de8de31424375c5910ccd0dfe265837e8daf) (ReplayFast.packedGroup 6 0x2f4a1edca45143e21f44c18a410aae113c1ed819b034636a446f432989ae0f841d08329078e16f255bc29b156e2c0e09f8b029667198c284457b89ce1484220857a9607195c21d83dd88c20f742364ab7853615bc279815107321c321bdc47103460dea525c0b108c11c3621d846c8d5b0aec386457f87e6287a1f1c3e307ba02f214dc29b0afe1ab452a8ab70afe0a6c3568a5514962ccc14d857f14452ade14a8a4b857e23c214ec2bf16050a6e3568a4b052a0a6c55b88f48537292c2a08c03053610942fc429b853a0afc14d429d8536300c52582951a2623ea14dc6ad14961504601875b0ebe0a7414d8b69141d300e60182bf14960a5446a4cd1834617dc3834cb98fde183446e4b69822a00b41998b68949732e452586ad156d292e6688a4a99b3042c5c24a4b99b2370c65c86ad1112068c52583f30aba11c41bdc28f06f533762b18543151711ec54543db89ce09941ed857899b3300c668c2bf1973336465c8b3311e932e666c8cb919ba343466c8cdd19723344689cdc311c6113c54488f716aa2322686cdc319a933765998cd98caa235266ac8e3084e22da668ca2d166623ea662c33305e132e63568cb911f132ee01581c499732ccc6014cb5833e285a630c1a3142d0f96339867507ca196262ec1a7036600b262bc2c3101d1ff615f87fc96db0afc5b64c3585922382614c28f0ab2100a609c90f18230aec4dd4be597ca25d2607c4d7074930162738ba91c16133a601c6ad14552dde5bb88f890db21b415d885a958b2b144844be58576233a42ac2bf10a92f8e161897e84e30634126827097bf034428282531bf92f761648854942f15a46c487a08d5b15fc3568b7b14451ee63dc864c8d5b1ab45bd8a268d5b373c3568b7b13ed1ab63568b7b142d1ab62b78b4f08e22f741f9844f17be2dec3568a2897bf371c5bd88d48d5b1ab433a8ba897bb2dec5164bcb8d5a19d21edc4710ce619dc31783db0c861644383822f099a2f2c285437b86f618b43d04929812e05521f2c3f107c91ab6147855d08050e7e2b085450ade0a546e486ad1b520aa40a581130622247410081cd0a3207142708287005602c41a38929073d2f6e74387a09797021c197837917952f5e085843906b52afe55f8bd588e2133a5e9c1a3045a1e845e8c3b30c692f2e1e9839e979311cc2ad84e5178b073c24c4bc3857623125dfc4e10ae92ef615d8812977302c422f4bb586f23782375c6eb0a192ece14a8654975f0f1c0324bad84c614225d5c3bd00c9280e1bc832f07391ab614a8daf04d91a2e17d82da8aff280c1e489f68a43193c32686431b0215e42bf85210d5915ee327864d0c863604308868b0af52ea627385590af12e8e07d814e97430aec4c84b9f857625aa5cdc01700560d0a3f5c2c30fd52e4e23c81a906612e3e15f881b85760af440d4ae381662b8a5c5c05b00ba04ca5c2c14f0d7204c25c0ca171456109c4e24b15810202cc17d8b1496fb02040118b6e96f7042c21c89c193820d6a5bcc47309ca133a5adc4e70ab236c2501ca03052a2cce08b82a894070f2450188c8963f2c7c4564b1585b60b740418a0d85360a740164a0b962a0e8a3b1c5470ec525564aa86208e8f11cc27886ad0e8d282608581549407280c1e48a109407280c15f83390ade283c24584f29407282c15f85e5079228342738a0f1666280c227855707e615e433a828f080611cc2568a08967f099428446ab89ce198432f86431b02184422086aa94170f245054b3387ea10ac1894afb857e2dda571c1771b75291e11085089403113c2bc49fd857a21122bdc4e7099a14842bd43c98a8e0f2218fc56f005a0a6c18f49c18a66375a20dc31d06b90f2626d891c8653106c4fe8329086a2cfc2324329883627f45aa806506ba0ca41e484b71b5612c45008379148e27045084a4794ae27745238ae314a527065018a09166627024cfc2bb133d28062158afa93fb106c5008b3f13f928065008b5b141d148e29182a296ef0aec4ce4b75808e035404d4b73889e292a500cb5b00ca106c50082bf16b623225b7c21705bd2db616188ae96d3042c1784b659b1215a25adc41b16ab15245a6c4d7123912162278a4687cb17d41f282a313f61212599c55708e213c4599834d0c8a100424b4b31886e18ca596c10f005928061de89fd886e11924fdc32f01f60bc220dc41b13f62cdc51349fb883627f24fac2bf11b5106e20d84d716622d5220dcb5508362cc42588519140227ec1bc830b09e22ccc7058746883701945aa80bb06ba0bec1e48dab096200ac596821705b214d420d8a0113f626f457189f4965b15145a645e189aa01941ae83bd079217845964b5596aa2d6c59b8b5f857e28aa5adcb55166e23525aac06513fe0ef415f846911a92d3e26b84f2969b136448e45e589aa179220dc32908352d2625484b303a9106e219841a968f03ec1514b3f877a2cfa5a2c4f10aaa15e23fac2c50fe92d0e0158216967f0f840324b3d8ac2150a567c47309e22b3a59cc27f0a3d2cde1f08468924f0ca44934b2d805600645964b3388e613c42664b318a8a2472596c32b063a0cc425c81c096572c14594c8df0576260a582c2bf160917de2fb82a2964f06c41224b2587a611923f5c2c50fd52c8e1de835e86170b841854b2185d2242a58fc2c10ff52c762af84a8963702c44024b198a3e)) (q (ReplayFast.packedGroup 6 0x1940014b7d87f60cb22c7c21d0491066608b82ad055215042c7408d811a06641f14229841a08a25b4cebf03cd2d6e19b83f705e10ff62b183fc9693020404182de965304240aa445f8782117a315c5751dc605420ccc19909aa151c2ba815102aa182675a830c8b7f05bc6ee4237804e16fa05bc0b702a205540408b1f01d63ad40278003063a00b20ccc199011b13542a3808d0ae9066626a8547123a06642a384d50c5615d429b82370c3617840cc854709aa15d400185370662012c30d8608846f06642a384d50aea0e4c11b458f891e0bc211bc237030e01ec024850302d2179c18881c10056063c58f81830012058402b82551c1a20140ac821300360e9c2c7462b89aa2ca425581990a8e15d429b83310c560e4c18881d900112ca60cc854709aa15d40248b290bc2000c304c6090bce027a594c1990a8e13542ba8049072602640e0802b031e0c341888e07001202ec40242118996084258fc02b004e377470a80bb162b20140014b03822e0bc4575c5410551292e08589cb886e0c620ccc5e50331188e0578a4a86870f8431e41999396066403f84d50a8e0f8c311804906862b8e05b857481cb104c0724ac585c6256255bcddd029d272e01589cb003213540cc84770662070432a853b0c292a2610c861490db03544364a47986e35041b48d44939713542a38099139615d41ae8a1f85ee000a4e5c19909aa11dc19881bb07c506662f284ab03310d0e0df89210685138617484e092a7248432a480990120b8c40e45ad8b5a04b24a6c0af05f10d0e08182a883330d0c77981989067040c0164199868620cc18e839116360662490c297053200b2419c34309aa151c41984e90a3d20ce419857490db24b428f44e9809613a242ac17502650d0e24783428fff0ba417587fe906717f400143438132106c1a144e185d624821a1c4d50a8e0d0c085857500063b9c0a7434389aa1384122804b01320e4c2a383430056075c00485748afb0b942be8ee105a51386419810b09c120ce0258099068600ac10e481b92a613c44a647eb81320e823a0c10905591ab61728a9d05a515e6180830319d51486175891289c30ab41f143ff87fe19d2222c17102a10f8e1ee881b163d0f7615f87ea822b025c2128855022a2ecc4fa829b084a119c5d985670af2113423683e107a621543b786ad154a0f8a1cfc4e71b61045604b842510aa0f7408a84e11479045614d8097084a0f7423683e110aa04542708444822b0a6c04b8425022a0f7423683e110aa0a541cf852087bb0a6c21284670af20f7208ac097084a0a6c08a838187c211b2117c3a10b7a0e046ce4115812e0454212822e822b2ecc58281148aff0aec469443f9396109c50d43e592ba109c4bb4115812e2ecc3a0886d158a11c42128b29022a15fc0d18c11051e156415d83e5136e2ea421f88328e830a6c2178097084a223414d854516061d02506ccc917fe0db466348558ade0a6c2a4857508da119c1ca857906260fd442a48e18d72053a42ac3dd08cd025e04b8855045f370c66c41158a820c4c08a8333045e2c5450648bd815e0bea2bfc8ad121a216c2bf890e8e830a6c2b7868b15c61d020d0c1a303421fa2446c5351b7d215614d8437012d1bce18d82a687bf0f7c1f386f2888311c426640978882025c5d989f48d570afc45e44418882025c44686ab052a2152355c88d052a1aaa446c441012e1954446885590aa23842a78cb50a060afc65c48e1857e2382446c6550d57025c42a8553057e237447086ab162d21f656587478de21b7617086dc8d571bc43558a168883025c22082951609110604b8be30882025c32a887d17ba025c164809711c2153c65a87ef0c42198432f86431b021d1c25988d890fb19544c2889f10ca153c630457b85860afc4544441812e1954220887d1301110604b86550af622342208c348af725fc2bd8864911b0b2446d487d85922372220c6210cc2190c2388a8909ce1104266483798ba36a2378c4e70de218822bdc981130a15ec2a784e70c42285c28486ab84421aaa3a0c74102a10f6e1618980812f025c1ed88370a5e2d344ff4837812e0f6c14a8445947a237c5208a4508e215642738833088a10fc446483389ce30a43228675099a11045d447418aea0e6423446ad91ba2d6c47043db853614d43e24329930a0aec4704097812e0ca427089fe8653025c2708a3d17661ab414d8a4506520f4c1f08a4109ce0f6a194c74105362df423484530af2148426b8db90652147c18780910b191b963178aea8a4321f45228a4109ce14841e983da8a43139c2388469089a30145d485210ce618bc52387a08d5b0a6c43e8a45147a260c35683e10afe2902356c29b08da10c414d457f84ca139c2bd850889c310bc14d43db8af6141a117c6ad0dc9025e04b89ff0ade13cc270822f0c1a371c1ed8837057a236a1edc3db10660af446943db87e60f6c2ab887706f623121edc87f11c215741bd422f9b8e2f0c4b7409785362adc11783db07c2135c234857908c20f1c1e783cb073a0e8414d83e109ae147c13f8b4d0a4e36d404b8347098a00ac5a44579827e2b8a1edca3d148a15fc50f844f0caa155c2388a4111be139c5e58578845f28f414d856f07b6135c30a83290ade135c30a83e1010e21f446f81a316d204fc2348461079e147c13087a117a208ba5b4c2df0412) (ReplayFast.packedGroup 6 0x241c1f784ed12062c44609c90908762c9a588cb11120b242c2ab8af708ce109421d89090ad2199c2c888cb120a241a5b6c4df12392c9e2af8dbe91972c9c1f088ca964f236c554c43708d929fe21a88da94f731546b54a7789ba09cc59349b795520aec15f89b694eb29d453b84f114f529d627384ed14e929f65b68c1294f329e453f84e514f937d623984f1093111f623e821c9be711bc5728df18eb62522372c4e70dca24526f7c4ed10792b8e03d8e2293df13b455c875b093122360b782fa8be7122c26145cf911a36a2291c03f0259143e14986588103068c31785f30a46120a030c08102ee3adc0bb83cf0a1e0184230450f8a1e2b8a030c43100c102060bb815113de0f3c230808109fa173c21040e382b6038a6dec3c71b790c5e1da8316864f0c9c13a417d82b605f26f5c4e717a937a617182eb12d9378e0a88047029d2c2e1068b7881df03bc5854de182220d6c2a083f707f2317415544cf899e1e241674ddb8c0a06ec6d34b7781d6050a57dcafb16ed37665b98a609ba725ac15d88c0843700ac10d4dc986760bc26e3c4df049536f618e880490a3151c4284c55928e0dcc62a4dbb89b2137c1f54d139a26376a41ec46f107936d61978b649b630fd41354625885a18926d3c4dd0661369635c82da9b470cbc1bc8cc89a2f083468b4c11865e30426d0c27306212386470812c9b3f14d432a4d9d837204641554d99805a35fc6624b2389be0a6a3f5c0d70135166e26f87ea871f0e4420d414d82de05321bfc38f0c7a00645914317862e0dfa1c2c3850b3517262e48308876f037475c40e5876e03926b3c02910090d461dc849506a1084612c82108b170d942c54197832e0872626c0bb015e0fb2252c4a503ad26ee0b9812289df141427742d785ae0872128c17708c1060602d80d9017905760ae825107ad02a6054830502ba06024a3c947189a0db46b3494786ca0da462d4919934e0b8c4a3486385d20bac48c485d90c62174175886e90c70ba4171886289c313844dd4d439e2a16cc497405f80be01b208dc04f023509de13c82771a852006022812e8643012c19045dd8bba20026c8c2df02de0b6249bc93705c626126c6c1170ed91c2e161870a9b1704243b64d8989b60ce45e94ae989ba2ba2068c0d100e519f631b867d004130ae1398020983330642658c2a9b073c0417346378106020431b429f805600a414f4d7d835e1d026bdc4d909e526d619c89b50c352d965b289148c8f0e941d0832f06f2191a55dc4dd067e2aea04ec24901aa02726bbc4790356186a65ac5471969019e03381849aeb151c29585270a8a132425f81fb095135c6139839296c712a425f4b018f16008257ccaf916c60ad45804d6d8a26132257cc2b305622be26a2c2bf0a92152c498c2c50fdd008e29780230106004c03f8b49126200826a1c5450a960f8a69ec51d09910ef61c780d7077a0faa697ce1309012f6e1028310973f0afc5cf4af186ea0ddc5db468b8a8a15242a58b2a8a5b05dc233441f95e21a2a190c5470a920c82030c5270a5a0174030841e978b2f6c30744f58ab62f12104c261041106566f681d5032a36a200bc01709e934b614b8da88bdb0dcc6a1426b86720c4a029c05300aa0164600415f82be05645fb40d38bda07b4135403f807e034a694c0490c79346e3d18429009e0c4a68bc2eb05260b3a689c3cf09f9343627685551b610b9e0ae80cf05cd33b61df82828fd3211c3fd81a30fd133ae0ce819f11fd17b60198cea830306041be85ec8b8f00941a2426b9c8e09aa033c5c700cd33ae0f6806699b3051c0b04ccf815e02ec1f54cc781ea048a168c29305a131ae03d807918d501ce0c5822100e532de06c83108bef17dc35246a1856a1a821e2c2c1057a228a0c9c19303a901a61e2832300d1318616182bf11392bb6490802d01fe0aa241ec507107a1202547c11105592416331850c8dbb1d1436e8904890f2d94243490589da2a3c332465d8cba0ac43a247f7855a04443e4475b875219da3a9c2b115711d1655c8e870cc90eb615f87f6871703441d68dfe841311c41c583b10412120a39dc4e70a9e0c34170860f0cee164459947198bfe0b42266caed09991b464d682bb12091a9e16d852f05ba020c48e84df1b751a8e6768ce90826328224ec1cf09391a861598d168bbb0acc1588cb689d7113433740b98cb6126a056c661065e3182008c0110eb6017402d82bf0da204b4088873a8023004466c80ad0d42018402f8413081e1a8c69340ad856a004667586a7017202b4030805d00b6007c00884bd097613ac38c83ed199a30041b98377198e333c21c834689d733ac35384bd017202b41f68719096a1d4c25d801f002217741a6834709d61d12675c2bd0da233ac29a864b0e7508265ea819b04120912675c2c50eb61a8c6df4cd99b9e1d1232ec5550cb9332604c85b0957b137c55e461b89b6186a58fc56f163d2f3e5e78ddb197336ac001471b818e1c6a65ac4dd123931863178486986b06bc6d44c2981ba0c42608c19b090d301621b835a980706bc1364bff886e119a337c66f0c412f7605d84fc811b12e40464bd380fe02141d140d381a6027a57fc2c312e115e62bc8d3d060e33ca57dcafb15fd2f460a68135025a10c435c4bcb87f237725e1c2f902de05421aec35d00052b16085876c93772b144dd4ba98176))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc0a642c98cde053416486810c6105360a687bf029a278c3dd8d2908851eee0a689e3059205344b58721058220ac56289ce8f270a64658414d829a358415f8793003e1eea6b0c14d0cdd2b1621b8dda8b4710a42d1495b8852119a0a6c44312b60afc162860d0fda179c18681090caa0ab417e8ac5029934a618685e705fa05dc0b78469166e05446f1863c958b0a5c6e6495b85921a043a0865505320a5c7018ac5160601446cc82c312b532c60aa871f0b1234a401f85ad8b5a11a255fc10902611b1e04c81508887110c36387be9257083455f46c79256110c39086c712232cc44f146c7859224ac00f892b022e110c390896b05822c0c15682a9105601440d382991b32270a221c92b0886244415f86c7166222da488c2c9088724ac00f84430cdf0b0c3d544439256007c4958cb1022e244422184251bea0d6a221c5530ad2198430082d1058625b4221866e996324ac00f8d609257273c4958cb09c270afc4614e118a821952104c4e70411382e3b7866b8cd6119a702c14f128e04c2701c2c312b924ae264892b0f7537a616183e492571d04084814f128e080c0964911925637a4488492b85c624aa6ffc051142502f613e80bc803f044400f8d6a9ba718b41c48bd485930b246e94dfd821610dc0aa846d09d20c626fdc1170bf60c641ad805112350b2616482bf113516ae02885aa9bf3027c0aa4df7840623826fac11715d5358e0b78d6308d20e640a84de182de053a65cc5f9021610dc233872d029d00460088cb89ad700446b54b2d80222cb2484c011121119ae008866a9bb700446f04db98022376a077c01101dd2a2e0088a8a99bb004466e43b780220eda6ccc0111b311816008860492a700444a94aed80222bb22cac0110b292486008892087bf00441ef4c5d8022317218fc011063d01b6008806c96630044598458d80221632053c011014d054e00881529aff00446dc41bf802206fa05ec011017900b6008802c942700446bf42c98592284a6efc71f012d372e5b681149b8f066c3d044cf852611c410684ce9ac7333c2344d618586244268dc5451b090ed61da87a09987137c04c8248841316441048508876b0ed431a4cb1857e22ca5c5c0d707d52a9607f8837802220da419c33306251b36008811310651a06340896b057e042444d46818d020424509468185420b246e9405b86d23482008c05b1716004202dc01119621b3402d86808d9b32c455286cc997f06ec12545fb822e35842fd418585fa0c320bfc4d70c29028e0c280a302fd2e2e21d8b8a996310dc5c54c6f8c5a199232dc4e5167d103e2078cc280bb02646e3405b80ba016c084812c890311bc1a684810cb6252260bc1e5182d281e59384c28cf70acc33d478b89b21852350c6a1197e0ac4658464b89ca141a056c40f1981007e32582ad1ac61e2c14c8437003e004462e401f8b32192c2a08cc51a36358c21c87c70aa60ab40d9864b0a82331400f8d63086e10940cd878b18de281c2b480ad197135ae6b5878b0c960a642a08c6f02220ab41788051005a2d6c2d54d73817e04b26b5c64b0a6a375c08882ad037616646b3c5e709911e2e32585351bae370433e80210fb21e2c2644d638222192c6b0c54106b5354e0fb8b629a3704446e18d13829e0554291c6b90a4531be14b864a962b0afc45f43d9832a0f8a1ddce4316290ed61d9822883eb390c00141d5875e0eec1da8d72811302241ec418f831e07d40ea431780ee01f4637427b84f60c5a663c7e5089e1f422d2c0b30c6e0be2044c5a5011132f603d807700fa321265ccd7f05e1302618a8c0881cb01e4072440f9972104c2078d509973354c2088d5c932332e44c882c5102132e616182c1107d302602c83b91ce52fd618183071979205640a88470582269240ac2c50586205252bca5715070b0416287b694af1e1c161878287ff0ffc15c47a983de2a0a2e9cd1300050f9e1f3851e840f095c103415f82be30240ad8bf48b3306bc156411f823e16643d44485890a295a2a8c5510ba62de2021c0430b5513be1d784ee82830ab415481af072616040578b29028129e606e83ec94eb29d453c4c6b80f601dc6414c55881a103c65f4c5382e20f1c6b38dde92af0e844ab839c97e709ac29e861a885710ac6d8492b85d224aa2e3c0130b8d2f961ba836717e52076162881c823f047c2ccc2e30b31090e0fd8aad048524666308be490c7218c48c41978a6a14bc0cb4c4b857e23f2623c2bf0c65304e07989ba832f14ec2a0819697bf0bac6e54ba788e234ba596c10116592c862aa8df4816f15bc05b411588fe045204bc47f012d162e1d5858a94ff01dc6354a7b87ea346a4a3c16d1c05242e65c8ba687230ebc5ef434584be2a1c1d0404b80960c741c88344921305bc0364907920e251c1b7836b06ce312a483c90712120dd41b88c52921335841bb8c46920f29ec6b14465886a1192481c1110c4923d65b6829a91d315741a6846f039e126a46dc27d0621232e27683ee8c6718cc47a449d8aba0d3424e46339196240c3198c12919718cc48488cb07a629fc23648cb9196241c474844d1a1a242a454c43506b51b7e21a86db998e16141ad46338c66236a335c66b061918ce21b86db0dbe0b0c31988a89623042c09a45f9886e17e2482c4df1ba923a6482888711d1241648288a91642242c2ab8af71196) (q (ReplayFast.packedGroup 6 0x4444818437158a263418c881712ce0cbc0cf8427090d0fe60a08998867b0b0c0a0833d0f650d26161814112e50cf61618141041235f456d42098af60506161820902820d2423b890309ea0cf41fc82c5101e01cc70987890e010cf61048ddb08ed08261a4847704120a5e3ec8296841305041a4847709be240c27a83f90aa6260410489850cee183c162833d0a4113d60a08477120625e214bc1bb052d11de23b82bf0f2111de0a08dc316090826104897a88e7159c04643f988620e021a4c2c306910f9623984f109e90f6e162880c869325bc57f81410fbe318219ecc03101d05061618140852f136c6d4853f05320a5c1988335067a00b219dca1d084e273216fc3930b5e092a0dfca19138d05062b3814114ae050416f83490bf211dc0df81b504da0f9403983db0fb2166461a894f021a248419a896e837f10dc088835b16b615041fc867f037e0aaa126cd891aee0cec13540c9849a0884064465989b6362419c826b17260cea2fcc349097205042b38a568aa310dc65f8318869305043d7855308ee154449a83490cc20f942b4434988e218bc32c87a1051a0d22104c981041226122a8c47715d60b7a23bc2bf02821e4216fc1410f590b5619c847702ba37d417841998cde0b7a0a0c19905aa152c08482a90e8218c40aa814f0a8214ec14c8cb10d7217e4098812d084a0e4c0a0807307b71b441ed855112f90b5615f82c50332154c2b388a111361f4c14e878d05a91f4e21385671656042c21b8db5063102560aa80950ce217e421b891b063111d626d84748f530bac565478d821610dc5c24199833225e216acb2b1bbe203a0ccc10b0ace0b1457d8813160606641548dc10b32053c1978995051a245c4338137122a083416a862c8d1f1a3c154474f83761f641338337067e1d3a2d5c1990b551d3e4908da88e870cdc49045ab8bae045c2d58b028e1708342788bd48cb721fc32d8a388e0321944c0897d1616244a368c913041a219234cc0f3055111de30d8d8908ee26d2133c88104ce369c29f8d9c864b0a9c19283128d1f15046e4467d886e382a2f1c29515490b262b382c889df10dc58844cf9b1a380a00fcd6b003d10fe1f08c0e862f00cc3d4425380f20c5a0aec3f71989031e12984ee80cf031c03340d3819a0572054c0cd0151032606480d2883b2c2436842678fb236e2039c07304ce30d429d892284cf01cc6d08073035e2a3c70b40ef843a330a039c4af096601cc077867d003e387441b802b00521074133830d0aa60bf40bb8467084a15a433086010f691076077801f00e628a2077c07307b603bc3858ac481df37042a980ef161e15a4330862f0c021e34132c74118222c0a077c111084a0d6c70887d280e7159c16480ef00e619f470e8837005600a41328267852a2ecc2f1814316dd0996039801f04ce154c13285690cce16443a18567087a1f240848b8484cb1cec21f40739bb6099c0ee841d00e609945f18ac51b1a1a3a20ec4270e02261a133c553099e099c00f841d0ad21984333862f0b221a643a1c311061a098417e850d02ee2bda34cca310f9229746e38740899f3704136819b083a15a4330862f147e1e84518441d884e2882133c267083a28b45628d8d0d3110764b88a2c84cf109c4c3874f158a2882132c2c3133103be07784ce80e7188433086430a9e2b2c27386f110c621745ea8267142e0994106807281df10743ef80ef15da1d0a20ec43101de19f420e4aed97c6153c2738aed0586244c432852112552bb6161897a8e871f7c21880ef0e860b0c4c2841d9c3a0c3441b82fd06b21072516c5530ad219843008aec899f03bc4818a2d1266289c27382eb1446133c43c4aeb82222bac60247019bd20b0c3808ac498bb15046628dc892e30b0c3d689711b1a044c1998b02930f0b0c4c340ef8c6e03ba082c10518ba0ab26e4c297020a37244904aed8586384a4a8c879144e0834499493587e625da41bc921106d21ee2df830c906f2bb401388368fbf04443d147b59476290c43d8d1712691e960bb82fc8f1b1f7c3c687b512a21e92552caa50c61388e1868e2195b205cc0994e1d83661d52709ce13130929a62738a689c3704d40748132831b09740c684cb15c5385e161896e96130afc58446cd82ee0c32089c1130366069c36641139b520ab40898920883b05dc0b9841c8d9b248436682a8903b0b0c40e4e139c2621926edc2951bb609b2709c9131a2e25fa2f1c21705e6178a701c11716b617ec1ad8df587f206fa6f2c62308d1377e0da87409a27370c0858d128a47148c0a74ddb9b5a22326b5c1b51ad5373621b838089d313a42364b25889a2c926ccc4311c1522362f1888d1b5d28662138a188f27152c32a81090e8214ec3c94d61807e0552694c049009a055266ec3f9036e06a40164cbf826a37942364bb9861a119c053846c96ef137465f447788ee11e40824b6994262cb4602442d885a36c258ac56f1bbd13a62748154838b00ac00c81c493c704c409980411b1d1ef60578bb8823300245b441058232041219dc3f714262cb419d83188d5714940994105820a00b2221c2c3058a202a077c631052a36a40d381b30a9615bc07780ff19b90b263de8b150f7a110c164873b0d551f0615f88d48f7b0b243de801f13991ef60a6844305922ecc39d87bc8d030fec66e466f9b222dda221ce130f82) (ReplayFast.packedGroup 6 0x64014802503e607dc3a04207896a11ec58183bd16fa081a1dec4b5003200a401283bd040e0ff40fe81f2802f041400b831b0bd90f363ad8ab8802f008417b83e9000605fc082854b002e150425d83cd0682045c2cc8bbe8a83377c25f4017896a11ec00b84af068215040fb85d68a83367c25443e9863a0f362f68104802f2c0c25780171aa61d0200bc5350ac636a421e801682ff008417b810507d214fc00183cd1b16044c18d8b0302fe00840a082f709f20d6425a84e1040d0f3608283cd0a03362c08943cd820a0fa418d8b030a8212f4010814109c20f3417b820706b214022a0c3e90a820f3425a8dcf050515060828109003235f41f4814f06362c0c2a084a11bf115061ac843d0d722afa29fc0850646044a1f4c02105ee178c001810507d2185429f839b165114fe08286550212150429f876d065a044a2f1caef097a041404281130042050418e84ff960628aa1f4c3e9097617e40828e1d0caa04242a0853f17ae0d04196876d12a5128605884fe87d300842fc84a105ee000c2a58db6802f00841f480170bc512860828741040604246ef84bf09420d046e18dc50d7204b2250c021094117e6082808502260c742f6cb0313ed12861f487bb05ee128410183fd0562016a2f1c7bb0406241a2daca4315aa28fa082c1050a4309b431b85e30056300c14a8021042e2232122c0bb15b1041608281af048a1fdc21d85ce888329042738a44853333d41838d3e848b041461a853b124604140d78a8f004205044ff409d813a0912103c43d1702115c6ec8d5c834f16d41034105820a12f40d34105820a2bac0108141053212ec3e74299820a2bac01082990a4210ec2e78dbf033615343e5811f08821e84316862f0bfe0e2432787b50e022f1432d4441888228ea290c0210a310a6625a81a7804205040828aeb0f9d057649b82e90a4104163e48111151e0aa40d385350532171c6eb8695020a05743e345c7804205022decd571a66132c6af451982821f3a246c0af051108fe62183691aa102fe2aa88ca80e713945344021817e008432a823f054a0a5414c802100e604b40908ab6847f1d04010c23f0a7636a40398519085e00840d781bb1acd08fe188848d047e008618880210a3201cc2188bb8891b1464039830d086204cc090848c8af715c433f4031806217e228cc01f0f9110fe22384c883e7158c54584a882bf07cc0af41cd839a07940f941cd839a10fc1ba83771a8110fe61b8371186107360e68c3882b305640ad81611c02059a10cc05104310ff61fe843f06d20dcc6a743fd9a9630f41b68d4881cb0ff4340802c80e701cc3ba80e480e70424039448d84da0bf223bc1771ac50cce6c681170665005e1a085c7002e045c2fd8dff06b50ef66268029077a37740a840e580e60424072443f987e0d946204073803e01ca010c63700410e1602d81e50cde30cc5238365186109566108367183d07ce0f98c2506ea34820f9c37706e2307a0f1c38503c5013e0278346839b17b46a340e58d1e0c32039c07301ca1dcc15680410c1a1dc2072c0730c1a03920afc15f184d039618880e51b5214ec246807281cb0c4407282a90532073418640e580e60394093851d08ee11b428c8b8115110396039827901ca01340ea8e8308ee04cc21e843f1379039603981f30a32039412f80090c29057e69183731a5503960398279009a075415281f31d0614742898519120e0c34093815f01c90756247821882bf051c30a40e580b6014c13c8dad05fe36bc53f8b010af6057c30d8255136218141d38d7f02ee0754072457b80b60ad42bd41d58b7a0752302c0c31c3d095612a825d185d11de03984771b5214ec2468310806307940f480308bf317e40f886048cd313dc48341b5836a309a2d0c5a1056a0ac466045a18cd2346223bc31100e611dc154853b091b146430a447780e612dc23b804d04320c4428c851d1d060e943e144778bce01ca05fc311017e036415680410b41016e02d86d0843332ec1a341cd937635ca0dacd2306d2349a039c073036a0ab40868cb717b604ba0dac77300e711dc03981b51b5214ec13681cd061a252c10c88db05fa3a540bb866c843306d46d4847700e614ec4a582c5105d07362b3878c836b1ebc3d681b508ee159c10c8311039a11b210cc7ad08ee159c3d78b810432123430a47af8f5a06ec23b8567087a0c440da828701ba37923d6c47700e7159c25f807309911e3621e8e228ee332dc097447788ee1f3a0e6c4c903760732384c1f103de07a467d46d18da2309211fc23f0c291b4660f836518411a3e1548c13025900c60188c3b099630b233fc5bd000503965f88c071816317c62c8c65018a0392337c1e900b7016c1b9836d1a3d016e02d8d248c372fa45f7836517d5181668587711a2117e660c8c2288ef11dc3e4457b941a0dcc1b48ccc89eb2fdc15a8c0c890f0f0423341ff842607e41b281fe87df139c1f7433386661a3a23bc3110876173c05f8e22888328cc3a28a3e803f007c54743f9936a362419c84db16b6282c02480111aee026c05880d7100a36ca1a4c62f0c8624545018440812b042c04a431986021422114cd89136a186c080810f0c090826180822882830b0c18c820906920b540a0897e85ab362408882d486330b0c0a089a106320fe219ec2eb15710c660a08553067a21a4104897f0e12))) (q (q (ReplayFast.packedGroup 6 0x22fc147843b0f8a2c9c29989ed0986368443a81a30cca18d44e683d1168e22a2327c55f0985192e3218969004222fc15e84bb1051190e31b82bb117d18de00b802110520b044b4447f88fe18dc45a447f88fe274c15e8821057e12ec4ec447f8c9611fc0a682bb12be276c15e88210c86275425e89d70dba068c6d088728c97276c32189d50ade0af441082bf057627644af84bd13ae1b740d188731a3626fa322cd1705d62a72321c637116a190c41082bf096a2762321c637057a22d231bc01710420084160895e8c430afc0dec82b057a2302016c1bd035600b22ffc07b04b23022242c29b1c1d0ece1788140859f37641788484841b0a6c38e420983460a4410687070c5a18d42ff83b304120b3a2fac24b0a3629e20cdc5f5033608a22fac4af14b217d425c8a5e8beb08a426d83391726005c47c875f036e06c400880fb0c4219142fa82a28c43222452d833909b62184585837912860a6c16c42a3851e0a8a24fc49f0e7d103e62a840e851702bc145461b8ffe20221afc92706bd002e1e7800a8b3f167c42f44799736137423c81ab066114f629e8abb142518562aa89ee89df18142774337886e2da450983368baf10dc2eb460582160ce44e545fb81b220022fcc4291b6101a60348ced0de60e7218dc5690cce164418d45ed8aae2d143ad8ace8bc708a41de45d787ee2fcc66e826a8b93089469844cd89b618aa163c4ed14dd07be3728da3099907ae4bc82c711a907860f08709182e30520f0c1eb03c207bc60d43cd879a2c8219fc4e5067d16f60d1833e863318b43178d810c9e0c622d4c7b9167d0d1612f834507450c66276831915710b6616c83a2893302cc24c459b859623522a0c62f010227ec352452189ce18ca277c10b1ac213ba275c393025e01141d243ef83de00ba185c53b0a5e3612178c021012f025c18885e704e61484184409781a20c2c1788e0b084a0c34689854111b6220c0b7809703090c2e06882f11a261f02178c0d1061619f4178428d89ce183c1f7828d0ce50bc618580d10216370c0a786b9026210942a9829b09d60cbc1788de1061913ae5b28c46861703443e0830d1c160b84212859b06162cdc27585008b37034408a87c101a2382c212831104c20c340c2817708d20f4c2cd82bf11b9166e3758b1685e3053c5e582f087b72f741db8aef0b350e0629885a886b3041c494430b966e0f8426b876f04fe2ce4187858d0122018211fc23f0625034618580d10ace207400b8a7c8617008415f879f01a3159c068835901a20afc161879081a3008415f87990042034421283db0b7a153c15f863317fe2aa41c0844d07a60e7c371866a81a3008415f85bd05fe0f6c31980d106163734184430b85fe0afc31980d106161e6a068c7a901a116f62de80210a810c2e1ed84d704fe0f8459c84e30616379a2dec0170b6b0afc3cb40d18c42199c2c886610c86153c50b84e70de237ac28381eb01a1148615f85208b570f8458c4599967213121edc599002e16ac16183da8b5700842ccc2bf18c223243658b311189011e023858e8b2b0afc16188a08ab706bc2334541857e24c229fc2bf0fe91486319873b0a030b143fe44ff81b60faa05cc46f017103be2a280ee84cf06ec13343f787ee20ca267c4cf1bf5090e0fb824289c3020c2ca8e0e890f05440aa80eb0b7d0a7e14f892682070f04081409d890e11b2023c04701390cde19b831289332ffc5ae8aa888f704ac6b043fd94ee09cc2e48dc4877b0ef41fe8461857e050423088cc88e709cc72144618c661cec46843fd88e60fa2184c2c506110fee15f8ade86130afc3fc425188ce094418443e9877a0afc3ca43e797b604d2062c2bf19a902260628088827b097409e43bd8e820ef204ec21d01390ef6010856706b3005c52b4349858a315a19fcdd30f410cce00b85aa8173156c0e780b91531075e00b81d7152e34b2012c1bb1b51004e009802484cb026c06a8264804b00941a38bd28637192c5da8ab285f711bc24c42d98fd60e72146c3d30691099649683e6847f0cbc38b41f385b2364417d41b381ba0a2208bc1b3022e08fa0d9cd49187a0dbc6a641af90aa2b620bfc33f0e85045e1ba8367187d041667783071a75040e6678460802f041400b87930a42040a089cca3056a338a081c103002e0414084843b1c09040e08185410209040e0818105021237dc3a04103820a152c08b856f0c6e0a541368631022606cc0818680822f005c082810908623812077c3fb1679005e0828bb3020a140400b8021020a12f40a080ef022e0ccc5154117802e04140108141097a13fa077c105002e00840bf814101de12e425e87bb09660bdc2a581af063a0c6c1a08003022e175c27b82a9029e080c146813703e609945398a6709e229b2132c35904ca1c643164359903625620f9cd551ab60db462241af828213fa077c021097a0504270401782fe005c082802b01de0ef40f98333035e0d621dec10502fe07cc00b8b03035e00ac07783598436008417b820712a234da103c5b5146a2b820d7c105002e00840d7833302b906be010810516060572077c1af01dd07ce00b8105004205fc0a082f7096a13840f9853f06360d646648b03170210f410d85bd147907ce010810502fe005c0a084b509c212bc3dd82f70a96081c199831d0006361410d81f3170210f42de8a5a83e7) (ReplayFast.packedGroup 6 0x14ec29b85310a72137410f80bd066a0b7c66c817b0306015c016824b02ca002401c838d0bb60004109824f02c604f2016c56f155a060c02b8083043e0e3c04983970466000c105821303ce077c016824f0b1a1124118402d89c614141c8851f0272201a003c537157a15bc05b84dd043e001c12480a1016a0e3c1cb85af000600240c3820b02f6006c05282e11dae0d4c0c5813b1762059c265825900aa2b8a003c4dd091e2f4c0168007048e16c430b83a4800f02ac05b8e8309ba087c01d80c7091e0e746d5837900a6001c737839303ce33640c381490426006c1378183059a0eac1384007800e063c12740539d060d5c247839d1b560de40a38607019a014c0c781f919b2061c0a481ff0426006c13782cd041e17fa066c4e303ce2e645ce8b35172e16ec5ca818f00b20c541b282e716c23c041a840c79d06390a055c393014b05640b44053891e0e746d58e6f028e181c1c981ff018e084a01dce831c1a07d2016c4dd091e02dc05d802d0052282c74183ba805b13742478bd3035602dc10f802d00763a0c052831100a502960ab80bb015e14dc29c8e0d04b60cb4001820b030e079c0b4834b094a05dc2928ec3015603345e780a5031a060a029c48f1d0602ec0578bd3028e181c2b7839d06f20c8c06980530a4a0e4c66c818703ce05240b4830515b9014e0a38607091e3a0c029856f05ee05e2029c0bb015e115c22e8175080e0d5c6c9826f03f20524029821302d20eac6c1858a81a702bc2b784691b2605d46e8826f03ce052402981ff042605a400d83ab01a6389201dc48f016e137412385b1074a18741bc825b049e059413781f919b2061c02c83b90076096420a8168816f13742a38099029619c436380eb16da36146c3830b070213342df8537016e2c7c05d857b017a08740d8859e833712dc046414b8ce21b1c0758cb510f5041e083841d0296005c424414b820e0b044d641078fb6296433e8a3681c7156432240cf8aae139c50040bd8a8e0cc42b88542815b25ac160882a814f0a540f940a3881e02b2045c2bd058a23b2042c83f057e1fc203fc595174223b202dc273061a05dc02d8e0b0109016e18681770ede066c10281fb00b6069c03f8ce5056a329203fc205061a05dc0d381a100fe016c0fd808b06da329c15a8ce6811708141868177034e016c0fd84f480b7081402d876f0335016e186817704e61dbc05e805b034a114c042c29b05f9016e186876f04fa16340d0807f03ba0bfc051805b01c600cc15a8085040207ec67e408584020db40fd8cfe80b70bfc0d0827d00fe0c343b7858d0146016c15a81fb1849016e17f81a104fa01fc186876f0b1a028c02d82b503f6080460a405b85fe02140d0827d00fe0c343b7858d0146056c70485c3019e014c02d8c5918a2170412e81fb1841016e17f8085034209f403f830d0ede16340bb80bd074e04b4051815b1c12170c067810700a6381c02d80a701160542053c039056a029a02dc27f1aea0d94139827d013e052c03e83d70aea0e6c62781fb04ba016a0a5caa709223122053c1fb17cd022e70485c3019e052c0458bed17e207ec2e0825d17cd022e70485c51d16033c04540a383ba029c6038c01040207ec5fc8bfb0312074c2ea837d0145029e0ee81c1014e00cc03341c183ba335c666820103f632b46598317031216cc0e940a786da0804655407f861a1dbc05340618b1a01fc030419b8796066a0d3c417034b161447041a184fe003a042c085078e066e36680bc828b05143f4416b9a5207020a2c14519d6068442d4145908e33ac44540e79c1a0032007c0e7057e003a01ec4af14ee2ba413981b107fa069a007c00f007a270a007c03d028a0b2400787211222273a0a2c0e7057e051401e89ce828b003c010803d01ce18846c485d7057e066a048c42d0452362419c835902162824008814f012206a435c8ab081cf003c0108637007a230416480e702d6151c186814505c21b5c27c8bb082d7008445840e7801e008401e88c1058a1fb425782c8807b003c010803d01ce157c6eb88b281cf003c010803d0c6e22ec07387ed118613b459980210ca210045e4863281cf008445d84bb118622e427680bf0c9a2cca01ec03d1b9e11fa01ec03d096a2c9c21d82bd104500f601e843b0872271201ec407007a36fc29982bd01ce12ec135882302072aa40818bfe81cf003c6df85330c6e130c07389e513be277405f862d047d039e5548bff078206bc1028250807b18dc00782bd103e368425d89d1138e272443880bf034631ba007c6370b9e003c5cf800f05760a3c15e880b097612d44b1896d12ca11bc07380bf0c5a00f438b40bf89da15646c08387017e2ae2073c4ed0ab2100c28a86750ea500f601e843912b902fe15882fa807b0fc4197831312b9003e44d86c30d8a0b0416187ed1182230c17485590c8622e425a88bb09da24ec2378745017e0c6438b85a90cea19dc33c8615007a10042c882af056a06240e881a51292142420185cb062a0eac18382691c560f5c007834f08a2039c0b5464391360b0c46082c109761fb22e7c017088618dc32182c11056208c21d87c5105a15342af82e90986209c2e784ed0b521f9a036c17700d9190e4b08017088625ac21d8dbf0a6a19543d545cf8376173a31bc6430c6e22fa321c643057e27ca321c9e10c96279c32189690042)) (q (ReplayFast.packedGroup 6 0xdd462c415f854e33b414181c9005202ec0af8123056a332c66d837119ad0726153802b03b507066df8533029506f66df85330382052c0de8041897a01020decb27037a17cc0e08dbf0a62375401d41bd83920cbc0e081bd033e2c9c25d8a53110a0a3c0d185f6839336846df853110a22c9c2618dbf0a6235ea0e0c1c1037f06fc6df853306261864099809d0b5e09420e0ce0b164e1f320dec021037906fe6df8533115218642c281750cad06f659381bd11b21b6459841bd804205220cfc19f007603ec1f38182835716bc18840418c320c34711831101b201020d3c2bd02d5067e07d89c0818b067c0628141034b1264598411f849a181408f419f833e0ecc0df41a1802e26420cfc1a1033e286c2b382bf11a6005c510873b13210686213816d0189067e0628007067503160cf80c4823f0fdc1fc833909b6043c08f419f802e067c00f8d78833f005c16288348337382c0a0418f831e07940f48bfc831f2fec0f88cae831b193c3e2417982862ae20b5c179108503b66c485d6815703b4055409381260f7204bc0971219051e29481470ae22c7c0b5823d0c5605bc44b81c700122ea20c5c4250399014602881d482f3060c4278179058620620bcc1790307373c0bdc43b08da119c0d78d8f13c600540ba812282f30084184884e827704ec0bc8b7b0f0905e601d81790f0a04ec386843b02f6195c21d8151072606ba0bdc1790d72278a0bccdcf027505b6003800e827704ec01086210fd9059e25e800e82cb003c15082bf02ca12dc0de41658972003a0b1c16502c622e20b2c01700422094160896282c7003c15f82bd13d212f44124091812200e430688f682b3024401c88f70c1a05241fd88f8829300e447b803b1bae23242988b4e807318cc01d8039029223c426e88c9000237520a4c09105e223e40a488e30a8a1574464803909be247447d804905d60a320a4c09105e2017447c4091812223cc57d84b50241024657d803b11f6024447b88a3127622dc33a840109da050c47888c90856238c25d849d0fe5050e23784ed0ce619d433b862f0802164438b894906ca141a048c4bd024101761b1803a8073050c0ac809111f2215c0a488f700721fcc319804900ba12b44784159829223dc01c87f311e605643198857179210043288bac82b3052447b863309ce23ea01cc09111f212d40ac88f1029223dc42b863311e6139447d8039028601220acc091097623e20a4c09111f212f404888f910ae1fcc25888f31b9e238c45b834d017212dc47840918f32159c09e88f100760244689414385361e6209ec2f115f504861e28bbd0fe50126024894302c601244a180170291012609084bb009104864018143122e008415e8894809304840248149128501260248545027a02f42af81591b29048600b812082c70b144014159927e12ec25e893d1282249409e80bd1b9e14cc49c894509020cbc0a5c3130075052615f889482870b044014049809222540a181218242200a024c0490287005c44a84bd057e250a09ec0bd1b7d048601082c1122d02f621c803a80930af44014007833601243e18bff097212dc05e8007009204f205ec30d0bca1e92003c141004201241de80bd0c4616040038762817b10840248baf09aa151c288851d0a3e07d427b4049896e023459b83e109aa151c02484ab0aea0e0429c85370a76000405e8dbd0241012626a85470aea000402440078bc2001a09ec831058225d209dc443105504e6179830e80930f8426b848f0956303c02482648243135c1d0886d12ad028627384df0141035e1238151042a0b5a05ac1511bc6035c05a409791ba233409088fd012e159c4db412191ee18143cd411f9416026c58d82d88233139c4aa40eb8fa20d343df402f805600640e4402d821200b4075811f0c3600bc08c8c42805f00b408f802f0af21e0a017c11f01d6186c01682a101a6346467981210b42186c0168c9314ae00bc30c821f1dda1612090ce8316ea341c10f81e3062d047e069802d023204840758109023d046601680d30231048668c81e9188503ae318802d152603ac14a80d30b4205b432a8142823304942d0402d82320bdc31882950caa04840928173005a27c2090c11905ee09b445e85810265046645e83e30232010630c812f002a01044dd81308233292409940d387b22c9c0ec40cd850e0c42063c9fd11f102d61cc8dbb0c7902ae15289ea814311c404c864707a607ba02bc54511e900ee02b803a8127025c29f405780ae087c3e489f70042235405084d709b62c8c0498a2712a228a4511883503460afc51584b5067e2892050c02111aa2d7c0508835004223543e48057043e12d4513829b12a212f425d82070b7a288a050c02111aa02841658a2a8143015c10f80a10f9213cc14d820d12a21dcc0c340a18042235402b819d0f92087c0508a2b09e60a6c4a88e0f16950286010859a812727dc02b87c909ae136c5918a271452288c499805d84c6067c1da4057807621e46d08835057a008446a4055802e0d2201dc979057600ea029c3db00ba38bc42f403b91aa005c160883480731564175892a805b048420f400990a2000626e85390ade14c429b853b000206c405e800900060e3c12582430b5e060c1588148801315bc23982f6800f000c6f68118800315bc003800103560872000c56f000e2ab405b81470c0e) (ReplayFast.packedGroup 6 0x1a5c029807d00f61a1c02b862907621a3430884d30d22001c344405780ae014c03c807d08961a0c1b1868480af1a4c029c06100a61c3c02b86e7002e0b04357405780c2014c15d870e80a7018402f80570092014c02e870302be01e403b807b011e1af417182d10c06037c1d885f10efa1d8c3b584d30ef1023e029805d0e060bdc03e82e519e201e403d863b0c06037c359807700f60c1c115405d80f20174226808f01521bb47628ee117bd02a6047805d089a01e403d80a9002e067c0ce40a9811e0174226807900f60aec0cf86be811f023c02e87dd0dee1c44303854500f201dc17b82e318da08ec2ba408f80ba1f7403c807b011e1c4437b82f705c6337a047c05d0fba023c376807900f60bdc1758cde811f01743ee807900f60bdc1748cde80bb01ec02e808f016e06fc05440b780f6017404780b70dda0bdc1748d34816f01ec047805d05ee0bac69a40a985ee34d2047c049011e02dc2e6805300f201ec1698603076202a43ab84d309561d42047c053037e15dc04740b780a6023c3b084f10ead01760d58053090a0172054c07900ee01ec05b405d80ba02a205bc7030ec2012435987590c7617ac2f840a980f601e467087610eae139c278875909621732047c07900ee01ec381876100921acc356863b0aaa180c2e680df096217c43ac405d89c601e403e807b0e061d8402487570c761e242684053811e02a4029825300ee01f403d8c8500ae0174648894d1211017603e805300ee02a402e8c99016e035c64b85771421017602e80a900ee01f4029805704a63b44648894718d2035c64b80f90826325439f807700fa129c15b8c7c816f023c03e805300ee02a402b8253128e31a406b8c9715a202dc26f8b4f074233245e18c9101ee326427d81a701f22a1c2098c94834f157c03e807718d22b442a28363056e31f4253873d0ada17d207bc0a900fa01dc02980571786324406b80f7192d023e02b80a900a6094c03e807700f6321405d85ee80a7035c02b80a9037a069c53f807700f62b0c03a8ed118fe023c5a78052811f01ec03b8a7f128e319c6448ac30706023c635841301f1069e0548a7f00ae3b4405480d7034e1d820dec0570bb606f417c81ab01ae015c054807900ee31c46398c6d0aee06fe38882e30ded06f602b8af481ef15dc3b040d78152111402b80a9149e366c2a2807d00ee2b4412980f70e5a150c06b805d08b1035e03b807d00f632141e783cb08fa035c2e6405780ae1caa0d3c07700f6322c644857718fd03e637f874d05ca1bba06bc5b704ae31f2054c0990e55023e4a383830a8a158439e842306be02ec07c405f8a8a018404781a71af6361402f81bd034e02a202fc545034e361402f8cbd070631ac03b807b08362eac6408c8706ca1c4a02fc1a700be02a621a80d680bf119c03b807d037e094c0d384f3047231e411a8c8f043e0bd4648825302e201dc03e81c118fa31d404e846d0152017c0f680db17d9070603e807703be02a463a41bf834e15146c28baf1756119406b41ab95ea17ba0d3c607163e15bc10e86071c0201f403d8afd170e10146298b90811f01f403b807b011e181c0e58ac3170e38346298468811f018427981a7011e10ec0aa839908d9023e21d808f09e6133c38a81ab037e00fc2a281bd096219a423683430032169a0dfc1a702a906f6236809d171506ae2458340834f0424047c08f085e069c279854500ee01ec0d581bd000e182c25685cd0df21ccc39885f10c3e2de20dec1bd0e0a1d2403c807d00ee01ec36487650be2177c313844b0ed506f62a2807900fa01dc03d86d31b96177c313872908961ce20d5c1ab0d6a372c35841ab8c161ac20d3ccb905761bea0cfc5590af9067637682c10d3901860cf8061029710ec02040d78a8a3614392408f8ca613ca030c6930eee0084373814b061a0b840cf807d00f606743b384d30c920f542ec86f50ade0bcc3bf855915821dec38f84d904f214bc06b83df011e11a4030851e833b052c05b873482971ddc35d81ab0d5e052c03b807b033a069c2ef822c83571aec3bb807700f6005c37381a70bbe198c11541a7833e069c3b380070ef601f403d83890c221dfa0d3c07700f617a20cfc75d017a01020a5c0210dcd04f6178813d002e35e209ec5670279012e02584291b62168c20d815f10a1012e0a584df0b4610a40cf804b071a08bc235419f829624140afc56f143d052e31281111231052614e8ac711fd02460d883e280830104010814b012206f430c814902be11fc0cf8893111e05e447283c9118d067e30c815f08fe05240a58091037a0bac19e81790cea239420084bb0fe20f94319415f8292003c04881bd09da052c01c819f0cae06fc2268ae50cea10045ed849d0fdd05260a581490296382c3cf40918042052c0af8b27098602440df88dc82bf052c0af81588297052c02081a703562f6c0cf41ab838218640d58e2283932c946f7414b8c32388c0d5814a833f18640d7865682bf12ec0c1414b9b7e14cc0a582bd02be2f6c0c1415f8a06003c0de819f164e18640e4815f09da13940e682a7050600a405d812302650736007815f026607340da82b1092a045c4dd80e9193a2f9464f41cd909a07ec09a830f01d226ea0dac1b504aa0dd41b78d1e83932c9c27c415f82be07246b78d6906d2318a0e4c1c91aca0dbc62741c986ce)))) (q (q (ReplayFast.packedGroup 6 0x2162a38545059d01d62a385451a79008e345802300e9020e2a4803a80471a2c2978b491856008a03dc093028a2d5a03bc57309d501d62a4803b00e710c4335405d80ba13c42728a7080c3298c0398a6480bb0b1c535405b81260512013ca911546125455a400f801e00040b3813a801f003c01383b302c5009e0b6802702c6003c0b28141004222da013c13d001f003c4e1802716aa273a013c027002e0084056405580020172028c05b062101360828301060633a2023c2290879010e02180471316005c15d88e6808f020c02388e7002e010a023c2bf020d010e000883a8083000440780171656257402084bb12f50106000880f002e2cac02084b512f901060208981130a000440780171656227c32e8179034605744b788650ade346a020c0391306000425e880e8073015458240378a56151c5b1403180723862016c039071500a62628007098d009e460816502990006013800103ba0652013c0b702b200040ee80270f8a128c0ec402783ba0392000c02701160002013c02100030004589805109fa00a401380010b4a0bdc1368631009a03fc5458bb3052a15bc589854b005a157c58e8085064d00b6013800105ee2ecc5414029804e000417b826d0ade152c223805103ba130a013c2c1016e009c45381cf00a222ac00082e1115e0f343194027816e0b0416288ad0abe1f146eb81ea800300a418682c1058a1edc028830d0002077416080b7004e10e405e8131026622ac457810f025e00b425688a70942073c276867b1a3900b621c8a06804f01440ee8027031a00ea013c30d058202dc44f8051061a0774160818313360774028830d095a0104013839316ee0b0401889af039e00b2018c1dd00a20c342568041004e0b0401b80308083011c1424037821a12b40ee8393030604bc06c84a116ee219c131897d039e13b468a403180520c3400081dd058204b41c981830f6218c42ac8001058202dc0e7804905d602e40898c9b006e31ea016c30d0002077402882c1050a21bc1318caf0566343a014c00115f20c3401482c1016e00b4099812d087200c2016c1dd00022be41868029058202dc1c98041026210ec0164041821600c6084889e805b2ca40ac402980a207741f187410caa14ec21f40278002063c15a82b3008100060138021004e00b40218029000207740288047098606342af8dbf086604a409381230c620aa40598921058226642af805103ba04d4219812305162f740cb80770061011e05e81bb09ba0a5c1368741055a11e4023404383721d52020cc1d03e2343a016c041005a049c013854b00a207746ca404183ba00b4013802900a20a1415681c5017a00040208135086610ec091800f043202ec6268275070901060ee802d004e010c156402d83ba01441428027005a0ab401381dd00a20a140168029055214d43e28029000207740288285095a123c6e78051001e077409180af017631342c08283070900b60288029001e12b401380bd00020774092810d024e042401681e10156123c24481ad01ee062c309835519da057c0774029804e0084162802700ea2bac162801f014d009e0138535023a014416080b7005215846d2804080530774030402783ba02dc0134001816e03a40798001055603c408e81dd00a20b0416d802900820182014c0f3016e03a400082ab03ba009e0ac87c500c1000607480f101ea03cc0148015004e04740ee85b900f60b6c15481c7018612242a1800106b9030e05b81dd00a20b0407280418a9a15ac2af80411156229c4578891039e02e619e829305d60ffa03dc1dd01d21a6411b403782b60384061803701f9014605c802100a202e40ee807b0222154416280a78582267203dc051058a01d6160898280a307740c1807b0ad602e40ee85350ac20aa401680bd09620b040eb8da900a2160409280b1117a1ef414185dd0d4210344bb4051817201ec29a8da90962075c2b581dd0ac2037c29880bd00ea091414180f70f16014203ac2f7117a2c4c03a80a681ef06d4158811681bf0b0405c80bd12b901ee05c80bd00f502e605b80df058a0b0404588a5115a226c45785450962373c2ac88a71142073c237834d11d202e431c863f10a6164c26c889d113e10e448e806905ee224414982eb0a1e0ae42058d5081cb022c1f140df858a037c16084b7000e267206fc0210115035e01d80bd9bae044432040b7816e020c15081dd0306048205bc1dd171e0a8404540a988720102045c08b00820af4162879d01160af47058158811f36640208007001e119c22a8453011e04d40998e1b083202a461483eb085a046c4f5847481532aa408d8906811f0c4406c859d0301022e03e82bd058a056421b88de810b152c2b7829504da06640c880e48107010403ec43b017901ee3e2803a80f3088c1138d0080ef0c8c19584a880eb020c3554061861a0f8a02fc08b010901763c382bf0f01015e179813f0272053c0a886a70e960b72029c7e30fc2139c3f2403980a60b0c01c805f00ad00e602b805d0072014c00b84b900c100e602b803900bb008403b403980a60afc02b82f100ba005c03c81b7035201d43678337007101e600b80530bc61b3a03bc053058a0afc34d405f8042014c178805e80c30afc370405d80a6017402fc2bf0da901760298017058a1aa202bc05300ae1b0416280170d3d015e15f805380a6) (q (ReplayFast.packedGroup 6 0x1d60058b1480d7002c47a40698016162202fc00b1b09015e005831e8073002c28d40358aba1f42011c023006a12e401c803b0b8e311c02b8035004612bc2a983390b8e00e402f84db0ace0afc04b831b11e500e601a8057004603b402b8141006a136c02f85c7007227d40338567057e025c43e879e80cf002c48e8575061a121c0c287a51daa3784234812b01cd00e60cd8c47057e159c04b846d07a6046401c405f806a015c01185c7084a196401d819b0b69015e2e38460809f002c2ba4039857e1e7a011c0230b8e159c1f185010a9e00042b4865f1b02311c01c816b0e8e183a01cc5c7188e008c280854f0ad2199c1d48001006a12ac1d684f116420ac46f340238ace171c1f18035001e109c1fd802300bd00d602780350071013e02780d10216013c09e80d1086e292c04a84e8809f00d42b3829d002e205201ac2bf00690116005860d061a236c4418ed5177d00de00586711b0a18243634035804200d417888fd12021cec31940358c1a0084049403382862b92017c46708da015c5ae402b80162d32013c00b16d9008e218808e80330dc40074013888228f2005c68b0622002c2a38545002607ec6b64013805e002c00c8013004615142a4820515221a2c13e82b505622a1454d85831c421634234843c8017151c2a2800b098a07ec10280330016006401185450ae6041c0158069004d002e00c800b0046149c2a28573092600bc0ee820103f608142598037156a2a34548825f031224bc55385d11d02084454a803300560d141908233009e0e72019c00b0a8e152c0a083b304e62162017c0190a8e15142a58075099209dc0e1807b01b201dc019402b8a8a15244ff40198056008c2b98045068a0c8412f802f1992006413985490a8a1462017c02b004615cc12f8045068a0c841ce83610032151c2a5802f0069011600c81dd004600ac2a385450a9215cc2a58341040207ec24f872f00ce011424984bf0b322462033c5470a920d04007802b0e5e2bc40118019040215141b989ff17b20fa40428140808b2edc5a88b671782032c6a1401980ea008c01585470a8a15cc2a584c904ee070c00c83450067002c2a488768057002c2a385450a960114033806b178e132428182770a26070c5e68b5300560ebc019808880d7019c022800b001e151c2a2854b06da132413b81c300560fbc5ab406780ea0116022806703f62dac00780230a8e1524391806b05622e944dd82b5160d019e0ee81fb0402003c01185470a920db41b4804516ae2edc5b8803300d6019c0918b0d02fa2d02033c1570e362d02005c5470a96087c00582010385002e10f8023010607740058205008a0d8412f8a8719da124c01a8a8d153e2a9c0fd849f15222ad45a1892f152a09ec2e84035804601145438035077e07ec28e80dd03ba004c03381b3061a1494043406781ba019c17f8288806b00d40198b50810f2cbc15a8af2808b14740028d748017020c10280870a92008c2a2843d0106087c005804501aa022c5ba809b002a16b2045c0830a8a15242a5846900a22caa043c0230a8a152c711846d15f5011600780230a8e15242b98ad3010e2b241a0834507422b3418e836d068e01145404087801e0dcc1028a808107002c10f800f0a8a152403a808301b216bc1c9807715922b4c4ff837107d211ec56b4083843e002c03a802b0a8e15142a5807b80b62a32015c00f0046151c2a4857300322b4c1b68373159a2b241a283408033151c2a2854b00f6003c2a385450a960db41b983770032016c5a9401981aa008c2a285490ae6097c190839d1776027c21e80190a2e11a2005c02b00ea00ac041821f0046151c2a2854909921314005821f0056004c01185470a8a15242a58d45028a2d641f1866b1701002e21e852b0a4e15142a583e3032611a4186828100161382015c083043e021c01582050156008c027cb4306c100ae0458087001e008c2a285490ae6152c0fd8205009e0e940158aab153e0dc44ff8aaf12320fa4042c43d00a211a2015c00f004615142a48af10e46085c01582a70a2e09d425980b1051211a421e808517c1013e04380230a8e15242b98341068a0e845518b5316d60c740608f15009e165c5738e8b0dd22cea045c087001e151c2a485730696029c031836906da02ac0458bb68157004c2a385490ae6037405540a78696021c05380dd0026151c2a48573040a02ae28e82891aea0edc1e18ccf061a2bbc29282f3074604b410d804e814f003c2a385490ae608145558365153e022e1a083a1063a2a841a34083804615cc04385470a92022c1a08345014e003c04185fb01560db4056822500ea2d5a056c075171102ae54a82251519020e043808b010615142a38549145e020c2a3854900d60d0410f8573015a0c741d0851d015604540a8891f0b7e0c3424640ad8a8a15240118547009e0d1c0228135087a2f44055c5450a921f3a041c0230a92154c2a3834104c215cc2a580c502820ecc13f8c4b0ad2199c2c8850d07a60e840418dbd08d1022e04380230ae602ac1a2808b014d02ae2a385450a9227fc1d989f88117022c043800f0ae60da405583a5015e08940568a94815f2a34056c20500e902ae007836706d2087c2a2854913fe0fa4055822516b211ec54640ab971a11ec54a40a796a608945c1408b96a208945bf40138a92151c2b980130e4d) (ReplayFast.packedGroup 6 0x362405d4009817a000c0038001000a01146bb8009000e0004002826702fe0092004c53d04d602440234007800e00a40008003000a13bc57d400780520ccc00240018052000c0028007000200246fe8afa800300140858001002e19546c68c5d0105001e01480030542008c57d4003800a000c02281a48007024c0038159000602c4006805f0179000e0058005008a00c4001809517be02c43398601057a3b1404d8137095e00bc5d18080801700ac024400380161834001400b802a00ac0018007002612fc00280c109f2011419c8d890452136c5c98203036206dc008824f02162cb400582d88027001400184bf007a004a00ac003000a011430681030006001407680148027344c01440038006015c26340038006005400380c68007032c00385e700b600bc23784830c6a00041e880370006031a003c01f000b0194053802900c20084003850300ce00ec188830d00a211a401f8d9904c2004c17083d3000a2ec430580070a1619346c080b5019e023a003c001000d00e62968038800f001c02e860d0041001e0328073000e0172033c023007500860328b2a800f00ec003802080cb005c030c00100c100ae0158028808b0d8c6e1802880732104233402b80d602f200ac4c1002a00bc00b8da1004201fc01580770051005600a80291b420112010c0230051005600a8021019600bc001805b0cca18d41e88001006f016c1518072802b00dc0144003829600a407d8155002a11a40a78003110e00e2001ce0d1daa000a01cc0fb02aa00542348037009e0e64291401580a203ec00a814f02aa00e401b839300ca072c62985d3030e082c265803e8073382c231870c802b03ec01c8311029e05c43b78d7f078e00542b78e95000500560a7815308da10940b88281000e00dc0aa8069013e00546ee8075087600ba01cc0fb029e00dc0aa846906860dfc00a83110072385400140658622013c06a82410199015e046802880ab22f458983ec806302fc049402b806200aa007c365001d014e1b5800e80970d9c0074035869a003a019c437023d0026004809709b200a405b815907c202641178468801300fc0458009005e00a405080b68013002405b402b807e02ac071808a8053031405880c3086e047c014803300ca021c1f98293007e00bc0198035018602c45d3832f1396044403d805506f60aec0568da1011100a601580c30052005c16a84c8805301ec05780c3005200bc01f8471006601942b78085009618b424181a300be02b2025cd81019d00ce01980c301621e8c2148a7b07ea168c2b180c507ee02e4025810100ad012e06180b100ce00bc2d1832f010e00fc029804b011202b4104890300f5014e05880c3018a021c03c803f00ce00bc2d1832f0f4603ec010895b00f60a4466880ad00be179c02985d280f3030c05885a308b62aa2033c0c30162168c19c80c4806700cc062405980b2019c64182211919019e03c85c8806700cc0618067019602c405285f90b4600bc19787170c5a02b4043808507121c2c01f40a5801e032c068803e8067030c01480c3001e032c058802f016610a42d1832f010a029405881c90065034604280d10bda0192059c02f01960214032800f089e00cc052c02b015d019e0628027018a032c06180b109be021c0428067015e001c03485e70b56012c04485fd01b20b944854067810a003c0658067005e050c19e4067818600a6058806701da00a2033c4af000202ca02ccd0118ee088c681403f80b2029400082bb00ce005c3194023804600fa017c023005d00d6011803480a7008c02940c78046031a06cc02301d503460118cc68197008c08340c580461f1a061c0230f9d03060118a74817f008c5b940bd8046283a05dc0230e6d02e60118694816f008c46740b580462812059c0230f0d02c601187d4815f008c3f140ad80461e3a055c0231131029e01188de814b008c4d9409b8046211204ac0231111024e0118a60811f008c522408b8046243a044c0230f6d021e01187a6810b008c3f24083804620c203fc02310b501ee011879c80e7008c3fd40678046212a032c0230fa10186011883880bb008c520405980461f840118059006e296a02cc05d00c2019c02c406180461f8202ec0230fc228540118115079200ba02cc02314b5004e011827f002500c6011890f0a42025a00dc05d00c1002e2b2800a801b0c4413c807b00fe02641198083010a05a4052818700e60584118800d089201947068aef04de0e9c00d824f00b20964018408580f635c403f40838ade3b4c186407f8ae215bc2c78b1f02a101ee29d8da10caa0c4411e814702a101ce2b78baf0f4a000a01bc67d1b4200dc000882e807f000401f80730cfa368441c4073807e0a8404a8b2a807f01cc150802f007e10dc595802f000201ec03b883080f701dc022403f854201ec0aa8135022a00fa03dce0b02162caa039c2a100ce32e45954067830a0c3470580bb02ee05bc03380b508d100be03d89a5005e29543eb807f1c160c340c2847700cd00be52a802f00f626943b48072805f1f5c52a807b134a00bc21b8a2e80ff0004306884680f70bfc40a8017029100b637e807b0002204400b88a100fe263c25d8993001e12d44c48043017e19742768179006619340d182ef05da141c016850880ff000440884bd00f7068403f400b80160a7a03bc00b1b95))) (q (q (ReplayFast.packedGroup 5 0x46102800f801a0094030855b189a2b62004c03f008201840038009002a015400780108033005401c400f80c2002403485310a660054006802517fe0c4c04e81af009e13fa004c00700c2002400680250082002c626803b008a007c36d805508be2b64051830306020814351400980c200dc0038061008200fc023800d004a00546768055006a119c0d7800f00c6016c004801102ea019a007c04100c2011c003801500aa00d4006802519da003c025803f00ae0f040d784ff00e201bc12d8205004e01dc3f5803d00b2068c0368d04801f001c03080330082011c01f805708de1564025800d004a0074158800f002a01a402a8533006a126c31c802f08ce02742a081af09fe009c01e400f80c200da006c06507a600fc0208061000e11b4010800d00f2056403a84ed001e006403d8ab90cea100424b846f0576014200cc01900a501ee03d807d089e00b203ec30319ee007c01d407b9be601ec181805080f733dc35b8cf880f3056415d805e80a7014c03c8072805300a401640098d4207f4004400f801e00d403940138022004a03cc159057600a203ac2bb006d01ce016804300aa01d438b831900e5005e02183d3065e20f46f784e514a1004600b801080eb00b415d88e480ab0154016404f872a013a039c2bb11dd015615d88ea8017002c02a401d80160072035c00b024100060bd800080d31f1400040678dbe0002032c6190001018625e800080bf002c4cb405d801626a2016c00b0059016e00582f680af002c4d1405180162652025c00b1155012600588ae808f002c4d54041896a000201fc4bb000100f6005886a806f002c4cd4033801626e2018c00b134d00ae00589ae804b009415d8001000e1c340ac4025800201f40008b27004a00bc018802b1a5500c602282b1056a356466981730db500be0058040805700ac012825703fa07dc0fd8d3918b634240648d468057002c01280d31a560ad41588cd314923562012c0010016001c012855f096a1f1409040258002373c0058001000e00ac012846d09760482015c00b005a010401a8aa9132d0096005802d004a001c2368029801605644cd89950042265c6f9855909da0a3c23784090b0d00960058001000e12f40908aa90081008e03e80008043001c005899f02b1007e02286f30649005e00580410576237446c88d7006a24ec2378df0802b10bc0004013801600040208007085e15fa008c00b000e0ca2006c5550aae010a005c00b0076052c000400b81520002004cc01056630fa003c00101ae000400b8182800b01340258578800736fc000c0050002001c3a780010012001401980031231002600080050012) (ReplayFast.packedGroup 3 0x2e0108003800a00b4004800d007e001c00185330a9a119c1f9800f001600c4024846f051e34bc1978313005d003e226800500120034020802b073e0172005cd0d089a119a002c061000a0034012801900150016032800d004a003c06d804119da00440268579001200fc0308005089a365c034853300260c4c1ad8125002a006c2088043002e3434526401b97ea0c04650401589f633b402682990036005c2088bf51945004e0068025001e036c03080051b2e010401f800700250016006802500c201046768011009a15e4002803f002a0074208840d17ea32a200ec00700e50056030800d004a119c62686db0075)) (q (ReplayFast.packedGroup 1 0x1c0328003000201aa001c065000a0104001805f001a00940308003189a0014016804119da002401f8007006a002c2768ad901b60fb41e180291add) (ReplayFast.packedGroup 0 0x46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25437 : (runProg 6 (evenMask 217) (s25437,get4 s25437 0) p25437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h45 h46 h64 h76 h80 h87 h94 h100 h109 h116 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u48 := (R u62 (R u46 (R u45 Z2351 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2354 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2356 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2358 45) 46) 62)
  have good : Claims4 f s25437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5103 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1009 116),(R (R (R Z5716 u38 38) u42 42) u127 127),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z2185 u110 110),Z6757,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3591⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5281 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,Z5954,Z1228,Z1228⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6974,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4082 u14 14) u42 42)⟩,⟨⟨(R u76 Z470 76),(R Z5407 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1611 28),Z6198,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7505,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4436⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5614 u42 42),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1898,Z6464,Z1898,Z1898⟩,Z3317,(R Z4905 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5129 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5760 u42 42) u127 127),Z1077,Z1077⟩,⟨Z2240,Z6811,Z2240,Z2240⟩,Z3690⟩,⟨⟨Z298,Z5343,Z298,Z298⟩,⟨Z1288,Z6000,Z1288,Z1288⟩,⟨(R u116 Z2646 116),(R Z7191 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4142 u100 100)⟩,⟨⟨(R u76 Z526 76),Z5519,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1695 65),Z6264,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),Z7607,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4508 u100 100)⟩,⟨⟨Z879,(R Z5639 u117 117),Z879,Z879⟩,⟨(R Z1974 u110 110),Z6532,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3375,(R Z4966 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5174 u48 48) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z5786 u42 42),Z1118,Z1118⟩,⟨(R u46 (R u45 Z2297 45) 46),Z6851,(R u46 (R u45 Z2297 45) 46),(R u46 (R u45 Z2297 45) 46)⟩,Z3801⟩,⟨⟨(R u7 Z335 7),(R Z5361 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6052,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u116 Z2714 116),Z7261,(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z4263⟩,⟨⟨Z646,(R Z5569 u48 48),Z646,Z646⟩,⟨(R Z1759 u100 100),(R Z6330 u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2963 121),Z7707,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4582 u42 42)⟩,⟨⟨Z911,(R (R (R Z5656 u38 38) u48 48) u100 100),Z911,Z911⟩,⟨(R u71 Z2012 71),Z6626,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3467,(R (R (R Z5001 u14 14) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5231 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R (R Z5852 u48 48) u127 127),Z1182,Z1182⟩,⟨(R (R Z2453 u109 109) u127 127),Z6878,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3859⟩,⟨⟨(R u1 Z389 1),(R (R Z5381 u42 42) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z6124,Z1553,Z1553⟩,⟨(R Z2821 u117 117),Z7342,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4303⟩,⟨⟨(R u7 Z719 7),(R (R Z5591 u48 48) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u100 100),Z6408,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z3047 121),Z7798,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4671 u48 48) u127 127)⟩,⟨⟨(R u28 Z972 28),(R (R Z5690 u48 48) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2070,Z6690,Z2070,Z2070⟩,Z3528,(R (R Z5052 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5114 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5733 u38 38) u48 48),Z1023,Z1023⟩,⟨Z2190,(R Z6764 u80 80),Z2190,Z2190⟩,Z3610⟩,⟨⟨(R Z268 u14 14),(R Z5296 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1232 u87 87),Z5968,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u116 Z2590 116),Z6979,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4099 u14 14)⟩,⟨⟨(R u76 Z478 76),(R Z5413 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6208,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7557,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u1 Z814 1),Z5619,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6474,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3322,(R Z4923 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5135 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5771 u42 42) u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2269,Z6815,Z2269,Z2269⟩,Z3738⟩,⟨⟨(R u7 Z315 7),(R Z5348 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6008,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2665,(R Z7199 u80 80),Z2665,Z2665⟩,Z4167⟩,⟨⟨(R u76 Z581 76),(R Z5529 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1703 65),Z6284,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2950 121),Z7615,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4519 u38 38)⟩,⟨⟨Z894,(R Z5643 u117 117),Z894,Z894⟩,⟨(R u7 Z1981 7),Z6580,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,(R (R Z4978 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5185,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R (R Z5798 u48 48) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u45 Z2310 45),Z6857,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3809⟩,⟨⟨(R u7 Z340 7),(R (R Z5366 u38 38) u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1407 28),Z6070,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7267,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R Z4271 u38 38)⟩,⟨⟨(R Z651 u109 109),(R Z5577 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1764 u100 100),Z6352,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7769,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4599⟩,⟨⟨Z915,(R (R Z5667 u42 42) u100 100),Z915,Z915⟩,⟨(R u71 Z2019 71),Z6636,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3472,(R (R (R Z5014 u14 14) u42 42) u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5243 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1202,(R Z5856 u127 127),Z1202,Z1202⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6911,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3866⟩,⟨⟨(R u65 Z415 65),(R Z5386 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1560 27),Z6144,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2828,(R Z7437 u80 80),Z2828,Z2828⟩,(R Z4311 u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5595 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z6420,Z1822,Z1822⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7814,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4688⟩,⟨⟨(R u28 Z978 28),(R Z5696 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2077 u100 100),Z6723,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3546,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5118,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1046,Z1046⟩,⟨Z2198,(R Z6786 u80 80),Z2198,Z2198⟩,Z3633⟩,⟨⟨Z288,Z5327,Z288,Z288⟩,⟨(R u57 Z1242 57),Z5978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2611,Z7003,Z2611,Z2611⟩,(R Z4111 u14 14)⟩,⟨⟨(R u76 Z482 76),(R Z5509 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6224,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2910 116),Z7582,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u65 Z843 65),Z5623,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6484,Z1957,Z1957⟩,Z3335,(R Z4939 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5146 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R (R Z5778 u42 42) u127 127),Z1103,Z1103⟩,⟨(R u76 Z2275 76),Z6831,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3778⟩,⟨⟨(R u71 Z322 71),(R (R Z5352 u38 38) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6016,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u116 Z2697 116),Z7220,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4211 u38 38)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z5541 u38 38) u127 127),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6300 u80 80),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2954 121),Z7636,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4539 u38 38) u117 117)⟩,⟨⟨Z903,(R Z5647 u117 117),Z903,Z903⟩,⟨(R u7 Z1990 7),Z6600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R Z4986 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5191 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R Z5813 u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2420,Z6863,Z2420,Z2420⟩,Z3828⟩,⟨⟨(R u7 Z344 7),(R (R Z5372 u38 38) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6080,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7275,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4286 u48 48)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5581 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1788,Z6370,Z1788,Z1788⟩,⟨(R u57 Z3020 57),Z7778,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4651 u48 48)⟩,⟨⟨(R u27 Z935 27),(R (R (R Z5671 u42 42) u100 100) u127 127),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2024,Z6656,Z2024,Z2024⟩,Z3500,(R Z5027 u14 14)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5248 u42 42) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1207,(R Z5861 u127 127),Z1207,Z1207⟩,⟨(R u57 Z2512 57),Z6929,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3881⟩,⟨⟨(R u65 Z424 65),(R Z5397 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1577,Z6172,Z1577,Z1577⟩,⟨Z2836,(R Z7455 u80 80),Z2836,Z2836⟩,(R Z4406 u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z5601 u38 38) u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,Z6430,Z1829,Z1829⟩,⟨(R u126 Z3197 126),Z7831,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4703⟩,⟨⟨(R u28 Z987 28),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2083,Z6730,Z2083,Z2083⟩,Z3551,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5124,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5755 u42 42),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2233,Z6806,Z2233,Z2233⟩,Z3649⟩,⟨⟨Z293,Z5338,Z293,Z293⟩,⟨(R u121 Z1271 121),Z5988,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2635 u52 52),Z7026,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4120 u14 14) u127 127)⟩,⟨⟨Z486,Z5515,Z486,Z486⟩,⟨(R u1 Z1672 1),Z6244,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2917 116),Z7601,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4486 u48 48) u100 100)⟩,⟨⟨(R u65 Z856 65),(R (R Z5634 u48 48) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1966,Z6508,Z1966,Z1966⟩,Z3353,(R (R Z4945 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5155 u42 42),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R (R Z5782 u42 42) u127 127),Z1109,Z1109⟩,⟨(R u76 Z2284 76),Z6835,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3786⟩,⟨⟨(R u71 Z329 71),(R Z5357 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u27 Z1367 27),Z6036,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u116 Z2705 116),Z7226,(R u116 Z2705 116),(R u116 Z2705 116)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u45 Z615 45),(R Z5552 u48 48),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1755,(R Z6320 u80 80),Z1755,Z1755⟩,⟨(R u121 Z2959 121),Z7678,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4551 u38 38) u127 127)⟩,⟨⟨Z907,(R Z5651 u127 127),Z907,Z907⟩,⟨(R u7 Z1996 7),Z6612,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3427,(R (R Z4990 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5202,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5845 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2449 u109 109),Z6868,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3835⟩,⟨⟨(R u71 Z366 71),(R Z5377 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u94 94),Z6092,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2813 126),Z7287,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4296⟩,⟨⟨(R u7 Z707 7),(R Z5586 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,Z6386,Z1805,Z1805⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7787,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,(R Z4663 u48 48)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5678 u100 100),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6674,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3519,(R (R Z5047 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5270 u42 42) u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,(R Z5868 u127 127),Z1223,Z1223⟩,⟨(R u121 Z2542 121),Z6953,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3886⟩,⟨⟨(R u65 Z431 65),(R Z5401 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6182,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7483 u80 80),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4427 u38 38)⟩,⟨⟨(R Z754 u80 80),(R (R Z5610 u42 42) u48 48),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z1002,(R (R Z5711 u38 38) u42 42),Z1002,Z1002⟩,⟨(R u121 Z2119 121),Z6750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3570,Z5085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5108 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1012 116),(R (R Z5718 u38 38) u48 48),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2187 u110 110),Z6759,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3594⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5284 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u87 87),Z5956,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6975,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z4083 u14 14) u42 42)⟩,⟨⟨Z472,(R Z5408 u117 117),Z472,Z472⟩,⟨(R u28 Z1612 28),Z6200,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2878,Z7515,Z2878,Z2878⟩,(R Z4443 u48 48)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5615 u42 42),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1919 u109 109),Z6466,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3318,(R Z4908 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5131 u48 48) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R (R Z5768 u42 42) u48 48),Z1079,Z1079⟩,⟨Z2241,Z6812,Z2241,Z2241⟩,Z3691⟩,⟨⟨(R u7 Z304 7),(R Z5345 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6002,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u116 Z2648 116),(R Z7193 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4150 u42 42)⟩,⟨⟨(R Z545 u91 91),(R Z5520 u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1698 65),Z6268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2946 57),Z7608,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z882,Z5640,Z882,Z882⟩,⟨(R Z1975 u110 110),Z6572,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3378,(R (R Z4967 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5175 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R (R Z5787 u42 42) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u46 (R u45 Z2299 45) 46),Z6852,(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,Z3803⟩,⟨⟨(R u7 Z336 7),(R (R Z5362 u100 100) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z6056,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7262,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R Z4265 u100 100)⟩,⟨⟨(R Z647 u109 109),(R Z5570 u48 48),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1760 u100 100),(R Z6332 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2964 121),Z7708,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4588 u42 42) u127 127)⟩,⟨⟨Z912,(R (R Z5661 u38 38) u100 100),Z912,Z912⟩,⟨(R u71 Z2013 71),Z6628,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3469,(R (R (R Z5002 u14 14) u38 38) u42 42)⟩⟩,⟨⟨⟨Z141,(R Z5234 u127 127),Z141,Z141⟩,⟨Z1195,(R Z5853 u117 117),Z1195,Z1195⟩,⟨Z2485,Z6880,Z2485,Z2485⟩,Z3860⟩,⟨⟨(R u1 Z392 1),(R Z5383 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1554 27),Z6128,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2825,(R Z7414 u80 80),Z2825,Z2825⟩,Z4304⟩,⟨⟨(R u7 Z720 7),(R Z5592 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z6414,Z1817,Z1817⟩,⟨(R u121 Z3058 121),Z7799,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4675⟩,⟨⟨Z973,(R (R Z5691 u48 48) u100 100),Z973,Z973⟩,⟨Z2071,Z6700,Z2071,Z2071⟩,Z3531,(R Z5054 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5115 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1025,(R (R (R Z5734 u38 38) u48 48) u117 117),Z1025,Z1025⟩,⟨Z2193,Z6778,Z2193,Z2193⟩,Z3613⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z5301,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1233 u87 87),(R Z5972 u80 80),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u116 Z2598 116),Z6981,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4103 u14 14)⟩,⟨⟨(R u76 Z479 76),(R (R Z5414 u117 117) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6212,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7567,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4460⟩,⟨⟨(R u1 Z817 1),Z5620,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6476,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3325,(R (R Z4933 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5136 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5772 u42 42) u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2271,Z6817,Z2271,Z2271⟩,Z3756⟩,⟨⟨(R u7 Z317 7),Z5349,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1339 u94 94),Z6010,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u116 Z2693 116),Z7208,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4170⟩,⟨⟨(R u76 Z587 76),(R (R Z5531 u100 100) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1704 65),Z6292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2951 121),Z7623,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4527 u38 38) u48 48)⟩,⟨⟨Z897,Z5644,Z897,Z897⟩,⟨(R u7 Z1984 7),Z6584,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,(R (R Z4979 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5188 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z5800 u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u45 Z2321 45) u61 61),Z6858,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3823⟩,⟨⟨(R u7 Z341 7),(R (R Z5369 u38 38) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1409 28),Z6072,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2735,Z7271,Z2735,Z2735⟩,(R Z4272 u38 38)⟩,⟨⟨Z683,Z5578,Z683,Z683⟩,⟨Z1765,Z6356,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7771,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4603⟩,⟨⟨Z916,(R (R (R Z5668 u42 42) u100 100) u117 117),Z916,Z916⟩,⟨(R u71 Z2021 71),Z6644,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3488,(R (R Z5015 u14 14) u42 42)⟩⟩,⟨⟨⟨Z164,Z5244,Z164,Z164⟩,⟨Z1203,(R Z5857 u117 117),Z1203,Z1203⟩,⟨(R (R Z2505 u80 80) u128 128),Z6920,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3868⟩,⟨⟨(R u65 Z418 65),Z5387,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1566 27),Z6148,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2829,(R Z7440 u80 80),Z2829,Z2829⟩,Z4369⟩,⟨⟨Z728,(R Z5596 u100 100),Z728,Z728⟩,⟨Z1823,Z6422,Z1823,Z1823⟩,⟨(R u116 Z3105 116),Z7823,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4691 u127 127)⟩,⟨⟨(R u28 Z981 28),(R (R Z5698 u100 100) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2079 u100 100),Z6724,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3547,Z5075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5120 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5746 u38 38) u127 127),Z1049,Z1049⟩,⟨Z2207,(R Z6788 u80 80),Z2207,Z2207⟩,Z3642⟩,⟨⟨Z289,Z5331,Z289,Z289⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5980,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2613,Z7005,Z2613,Z2613⟩,(R Z4115 u14 14)⟩,⟨⟨Z483,(R Z5511 u42 42),Z483,Z483⟩,⟨Z1659,Z6232,Z1659,Z1659⟩,⟨(R u116 Z2911 116),Z7585,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4471 u38 38) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5624 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,Z6492,Z1960,Z1960⟩,Z3339,(R (R Z4940 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5148 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5779 u42 42) u117 117),Z1105,Z1105⟩,⟨(R u76 Z2278 76),Z6832,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3780⟩,⟨⟨(R u71 Z324 71),(R (R Z5353 u42 42) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6020,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u116 Z2699 116),Z7222,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R Z4227 u48 48)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5544 u42 42) u48 48),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1743,(R Z6304 u80 80),Z1743,Z1743⟩,⟨(R u121 Z2956 121),Z7656,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4543 u38 38)⟩,⟨⟨Z904,(R Z5648 u117 117),Z904,Z904⟩,⟨(R u7 Z1992 7),Z6602,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3413,(R (R Z4987 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5195,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5838 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2432,Z6864,Z2432,Z2432⟩,Z3829⟩,⟨⟨(R u71 Z361 71),(R Z5373 u42 42),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6082,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7283,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4287 u48 48)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5582 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1789,Z6374,Z1789,Z1789⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7779,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,(R Z4654 u48 48)⟩,⟨⟨Z940,(R Z5674 u100 100),Z940,Z940⟩,⟨Z2030,Z6660,Z2030,Z2030⟩,Z3501,(R (R Z5039 u14 14) u48 48)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5249 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1219,(R Z5862 u127 127),Z1219,Z1219⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3882⟩,⟨⟨(R u65 Z427 65),(R Z5398 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1582,(R Z6174 u80 80),Z1582,Z1582⟩,⟨Z2837,(R Z7457 u80 80),Z2837,Z2837⟩,(R Z4408 u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R Z5604 u38 38) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6432,Z1831,Z1831⟩,⟨(R u126 Z3204 126),Z7834,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4706 u127 127)⟩,⟨⟨Z997,(R Z5705 u100 100),Z997,Z997⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6741,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z3564,(R Z5081 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5125,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u117 117),(R (R Z5757 u42 42) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2236,Z6807,Z2236,Z2236⟩,Z3651⟩,⟨⟨Z294,(R Z5340 u100 100),Z294,Z294⟩,⟨(R u121 Z1279 121),Z5994,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2637 u52 52),Z7098,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4127⟩,⟨⟨Z491,Z5516,Z491,Z491⟩,⟨(R u65 Z1689 65),Z6248,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2920,Z7602,Z2920,Z2920⟩,(R Z4494 u100 100)⟩,⟨⟨Z864,(R Z5635 u48 48),Z864,Z864⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,Z3357,(R Z4949 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z5783 u42 42) u117 117),Z1112,Z1112⟩,⟨(R u76 Z2287 76),Z6838,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3787⟩,⟨⟨(R u71 Z331 71),(R Z5358 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6040,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u116 Z2707 116),Z7229,(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z4247⟩,⟨⟨(R u45 Z618 45),(R Z5558 u127 127),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1756,(R Z6322 u80 80),Z1756,Z1756⟩,⟨(R u121 Z2960 121),Z7698,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4562 u42 42) u48 48)⟩,⟨⟨Z908,(R Z5652 u127 127),Z908,Z908⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3441,(R (R (R Z4992 u14 14) u42 42) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5206,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5848 u48 48) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6874,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3837⟩,⟨⟨(R u71 Z367 71),(R (R Z5378 u42 42) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1496 u94 94),Z6100,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2815 126),Z7289,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R Z5587 u38 38) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u100 100),Z6392,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7790,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,(R Z4666 u48 48)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5679 u100 100) u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2055 u48 48),Z6676,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3521,(R Z5049 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5274 u42 42),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R Z5869 u117 117),Z1224,Z1224⟩,⟨(R u121 Z2547 121),Z6962,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4056 u14 14)⟩,⟨⟨Z440,(R (R Z5402 u48 48) u127 127),Z440,Z440⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z6184,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2874 u87 87) u117 117),Z7490,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R Z4431 u42 42)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5611 u42 42),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u45 Z1885 45),Z6452,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R (R Z3233 u61 61) u64 64),Z4723⟩,⟨⟨(R u116 Z1003 116),(R (R Z5712 u38 38) u42 42),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u121 Z2123 121),Z6751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3575,Z5086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5111 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1015 116),(R Z5723 u38 38),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z2188 u110 110),Z6761,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3596⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5293 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u87 87),Z5962,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6976,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4087 u14 14)⟩,⟨⟨Z476,Z5410,Z476,Z476⟩,⟨Z1614,Z6204,Z1614,Z1614⟩,⟨Z2888,Z7532,Z2888,Z2888⟩,Z4447⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R (R Z5616 u42 42) u127 127),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R Z1920 u117 117),Z6468,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3319,(R (R Z4909 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5132 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5769 u42 42) u48 48),Z1082,Z1082⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,Z3696⟩,⟨⟨(R u7 Z305 7),Z5346,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1322,Z6004,Z1322,Z1322⟩,⟨(R u116 Z2649 116),(R Z7195 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4154⟩,⟨⟨(R u76 Z574 76),(R (R Z5525 u48 48) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1700 65),Z6272,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7613,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4515 u38 38) u42 42)⟩,⟨⟨Z885,Z5641,Z885,Z885⟩,⟨(R Z1976 u110 110),Z6574,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3380,(R Z4976 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5176 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R (R Z5788 u42 42) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u46 (R u45 Z2300 45) 46),Z6855,(R u46 (R u45 Z2300 45) 46),(R u46 (R u45 Z2300 45) 46)⟩,Z3805⟩,⟨⟨(R u7 Z338 7),(R (R Z5363 u38 38) u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6060,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7264,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R Z4267 u100 100)⟩,⟨⟨(R Z649 u109 109),(R (R Z5571 u48 48) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1761 u100 100),(R Z6340 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4594 u48 48)⟩,⟨⟨Z913,(R (R (R Z5665 u42 42) u48 48) u100 100),Z913,Z913⟩,⟨(R u71 Z2016 71),Z6632,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3470,(R (R (R Z5005 u14 14) u38 38) u48 48)⟩⟩,⟨⟨⟨Z160,(R Z5237 u42 42),Z160,Z160⟩,⟨Z1197,Z5854,Z1197,Z1197⟩,⟨(R (R Z2501 u110 110) u128 128),Z6882,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3861⟩,⟨⟨(R u1 Z398 1),Z5384,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,Z6136,Z1557,Z1557⟩,⟨Z2826,(R Z7416 u80 80),Z2826,Z2826⟩,Z4306⟩,⟨⟨(R u7 Z722 7),(R Z5593 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z6416,Z1819,Z1819⟩,⟨(R (R Z3069 u91 91) u127 127),Z7802,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,Z4683⟩,⟨⟨(R u28 Z975 28),(R (R (R Z5692 u48 48) u100 100) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2072,Z6708,Z2072,Z2072⟩,Z3534,(R (R Z5056 u14 14) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5116 u38 38),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5735 u38 38) u48 48),Z1032,Z1032⟩,⟨Z2194,(R Z6780 u80 80),Z2194,Z2194⟩,Z3620⟩,⟨⟨(R Z270 u38 38),(R Z5307 u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1235,Z5974,Z1235,Z1235⟩,⟨(R u116 Z2599 116),Z6985,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨(R u76 Z480 76),Z5415,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6214,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7569,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4462⟩,⟨⟨(R u1 Z823 1),(R Z5621 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z6478,Z1951,Z1951⟩,Z3326,(R Z4934 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5137 u100 100) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5773 u42 42) u48 48) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u76 Z2272 76),Z6818,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3775⟩,⟨⟨(R u71 Z319 71),Z5350,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6012,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u116 Z2694 116),Z7210,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4171⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5537 u38 38),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1706,(R Z6296 u80 80),Z1706,Z1706⟩,⟨(R u121 Z2952 121),Z7624,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4531 u38 38)⟩,⟨⟨Z899,Z5645,Z899,Z899⟩,⟨(R u7 Z1986 7),Z6588,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R (R Z4984 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5189 u117 117) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5806 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,Z6859,Z2401,Z2401⟩,Z3826⟩,⟨⟨(R u7 Z342 7),(R Z5370 u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z6074,Z1461,Z1461⟩,⟨(R (R Z2740 u54 54) u61 61),Z7273,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4274 u42 42)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5579,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1773,Z6360,Z1773,Z1773⟩,⟨Z3018,Z7772,Z3018,Z3018⟩,(R Z4619 u127 127)⟩,⟨⟨(R u27 Z922 27),(R (R Z5669 u42 42) u100 100),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u71 Z2022 71),Z6650,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3495,(R (R Z5016 u14 14) u42 42)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5245,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1205,(R Z5858 u117 117),Z1205,Z1205⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6923,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3875⟩,⟨⟨(R u65 Z421 65),Z5388,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1571 27),Z6152,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2830,(R Z7441 u80 80),Z2830,Z2830⟩,Z4371⟩,⟨⟨(R u71 Z742 71),(R (R Z5597 u100 100) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z6424,Z1825,Z1825⟩,⟨(R (R Z3120 u92 92) u128 128),Z7824,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R Z4695 u117 117)⟩,⟨⟨Z982,(R Z5699 u100 100),Z982,Z982⟩,⟨(R Z2081 u100 100),Z6725,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3548,(R Z5076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5121,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R (R Z5748 u38 38) u117 117),Z1054,Z1054⟩,⟨Z2220,Z6793,Z2220,Z2220⟩,Z3645⟩,⟨⟨Z290,(R Z5333 u48 48),Z290,Z290⟩,⟨(R u121 Z1268 121),Z5982,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2632,Z7016,Z2632,Z2632⟩,(R Z4116 u14 14)⟩,⟨⟨Z484,Z5512,Z484,Z484⟩,⟨(R u1 Z1663 1),(R Z6236 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2914,Z7587,Z2914,Z2914⟩,(R (R Z4475 u42 42) u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z5632 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,Z6500,Z1962,Z1962⟩,Z3351,(R (R Z4941 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5150 u42 42) u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,(R Z5780 u42 42),Z1106,Z1106⟩,⟨Z2280,Z6833,Z2280,Z2280⟩,Z3783⟩,⟨⟨(R u71 Z326 71),(R Z5354 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6026,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u116 Z2701 116),Z7223,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z4231⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5548 u42 42),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1744,(R Z6308 u80 80),Z1744,Z1744⟩,⟨(R u121 Z2957 121),Z7657,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4547 u38 38)⟩,⟨⟨Z905,(R (R Z5649 u117 117) u127 127),Z905,Z905⟩,⟨(R u7 Z1993 7),Z6604,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3422,(R Z4988 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5198 u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5841 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2434,Z6865,Z2434,Z2434⟩,Z3830⟩,⟨⟨(R u71 Z363 71),(R (R Z5375 u42 42) u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6084,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2809 126),Z7284,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4291⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5583 u117 117) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1790,Z6380,Z1790,Z1790⟩,⟨(R u57 Z3029 57),Z7781,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4655 u48 48)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5675 u100 100),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6664,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3503,(R (R Z5040 u14 14) u48 48)⟩⟩,⟨⟨⟨Z194,(R Z5255 u100 100),Z194,Z194⟩,⟨Z1220,(R Z5864 u117 117),Z1220,Z1220⟩,⟨(R u121 Z2535 121),(R Z6940 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3883⟩,⟨⟨(R u65 Z428 65),(R (R Z5399 u48 48) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z6176 u80 80),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2839,(R Z7460 u80 80),Z2839,Z2839⟩,Z4415⟩,⟨⟨(R u71 Z749 71),(R Z5606 u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z6436,Z1833,Z1833⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7847,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R Z4707 u127 127)⟩,⟨⟨Z999,(R (R Z5708 u38 38) u42 42),Z999,Z999⟩,⟨(R u121 Z2112 121),Z6748,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3566,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5126 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5758 u42 42),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2237,Z6809,Z2237,Z2237⟩,Z3663⟩,⟨⟨Z295,(R Z5341 u38 38),Z295,Z295⟩,⟨(R u121 Z1280 121),Z5996,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2638 u52 52),Z7145,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z4135⟩,⟨⟨Z493,(R Z5517 u117 117),Z493,Z493⟩,⟨(R u65 Z1692 65),Z6252,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2923 116),Z7604,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4495 u100 100)⟩,⟨⟨Z875,(R Z5636 u48 48),Z875,Z875⟩,⟨(R Z1971 u110 110),Z6516,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3372,(R Z4950 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5161 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5784 u42 42) u117 117),Z1114,Z1114⟩,⟨(R Z2289 u100 100),Z6848,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3789⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5359 u100 100) u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z6044 u80 80),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u116 Z2710 116),Z7239,(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R Z4251 u127 127)⟩,⟨⟨(R Z620 u14 14),(R Z5566 u48 48),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1757,(R Z6324 u80 80),Z1757,Z1757⟩,⟨(R u121 Z2961 121),Z7701,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4570 u42 42)⟩,⟨⟨Z909,(R (R (R Z5653 u38 38) u42 42) u100 100),Z909,Z909⟩,⟨(R u71 Z2007 71),Z6616,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3443,(R (R (R Z4998 u14 14) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5222,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6875,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3854⟩,⟨⟨(R u71 Z370 71),(R Z5379 u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1497 u94 94),Z6104,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2816 126),Z7291,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R Z5588 u42 42) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),Z6400,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7791,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,(R Z4667 u48 48)⟩,⟨⟨Z970,(R (R Z5687 u48 48) u100 100),Z970,Z970⟩,⟨Z2058,Z6680,Z2058,Z2058⟩,Z3524,(R (R Z5050 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5275 u42 42),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1225,(R (R Z5871 u117 117) u127 127),Z1225,Z1225⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4068 u14 14)⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z5405,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6188,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7494,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4433⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R Z5612 u42 42),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R u45 Z1888 45),Z6460,(R u45 Z1888 45),(R u45 Z1888 45)⟩,(R (R Z3234 u61 61) u64 64),(R Z4727 u127 127)⟩,⟨⟨(R u116 Z1006 116),(R (R (R Z5713 u38 38) u42 42) u117 117),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u121 Z2125 121),Z6753,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3579,(R Z5087 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5112,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1017 u92 92),(R (R Z5732 u38 38) u48 48),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2189,Z6763,Z2189,Z2189⟩,Z3609⟩,⟨⟨Z247,(R (R Z5294 u48 48) u117 117),Z247,Z247⟩,⟨(R Z1231 u87 87),Z5964,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6977,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4095 u14 14) u48 48)⟩,⟨⟨(R u76 Z477 76),(R Z5412 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1623 28),Z6206,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7535,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4453 u117 117)⟩,⟨⟨Z811,(R Z5618 u48 48),Z811,Z811⟩,⟨(R (R Z1921 u109 109) u117 117),Z6472,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3321,(R Z4919 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5133 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R (R Z5770 u42 42) u48 48) u117 117),Z1088,Z1088⟩,⟨Z2250,Z6814,Z2250,Z2250⟩,Z3733⟩,⟨⟨(R u7 Z309 7),Z5347,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6006,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2658,(R Z7197 u80 80),Z2658,Z2658⟩,(R Z4162 u48 48)⟩,⟨⟨(R u76 Z576 76),(R (R Z5528 u100 100) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1701 65),Z6276,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),Z7614,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4516 u38 38) u42 42)⟩,⟨⟨Z892,(R Z5642 u127 127),Z892,Z892⟩,⟨Z1977,Z6576,Z1977,Z1977⟩,Z3382,(R Z4977 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5181,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z5796 u48 48),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 (R u45 Z2304 45) 46),Z6856,(R u46 (R u45 Z2304 45) 46),(R u46 (R u45 Z2304 45) 46)⟩,Z3806⟩,⟨⟨(R u7 Z339 7),(R Z5364 u38 38),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1405 28),Z6068,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7265,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,(R Z4268 u100 100)⟩,⟨⟨(R Z650 u109 109),(R Z5576 u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1762 u100 100),(R Z6348 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7723,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4595 u48 48)⟩,⟨⟨Z914,(R (R Z5666 u42 42) u100 100),Z914,Z914⟩,⟨(R u71 Z2018 71),Z6634,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3471,(R (R Z5010 u14 14) u38 38)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5240 u48 48),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1198,Z5855,Z1198,Z1198⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6905,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3862⟩,⟨⟨(R u1 Z405 1),Z5385,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1558 27),Z6142,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2827,(R Z7418 u80 80),Z2827,Z2827⟩,Z4307⟩,⟨⟨(R u7 Z723 7),(R (R Z5594 u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z6418,Z1820,Z1820⟩,⟨Z3071,Z7808,Z3071,Z3071⟩,Z4687⟩,⟨⟨Z976,(R Z5695 u100 100),Z976,Z976⟩,⟨Z2076,Z6718,Z2076,Z2076⟩,Z3545,(R Z5061 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5117 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5736 u38 38) u48 48),Z1044,Z1044⟩,⟨Z2196,(R Z6785 u80 80),Z2196,Z2196⟩,Z3632⟩,⟨⟨Z287,(R (R Z5309 u117 117) u127 127),Z287,Z287⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5976,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u116 Z2602 116),Z6986,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4108 u14 14) u117 117)⟩,⟨⟨(R u76 Z481 76),(R Z5417 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6216,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2905 116),Z7579,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4463⟩,⟨⟨(R u65 Z840 65),Z5622,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6480,Z1954,Z1954⟩,Z3328,(R Z4935 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5138 u38 38) u42 42),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5777 u42 42),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2274,Z6828,Z2274,Z2274⟩,Z3776⟩,⟨⟨(R u71 Z320 71),(R Z5351 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R u27 Z1343 27) 28),Z6014,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u116 Z2696 116),Z7216,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z4183⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5538 u38 38) u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1712,(R Z6298 u80 80),Z1712,Z1712⟩,⟨(R u121 Z2953 121),Z7627,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4535 u38 38)⟩,⟨⟨Z901,(R Z5646 u127 127),Z901,Z901⟩,⟨(R u7 Z1987 7),Z6592,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R Z4985 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5190,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5810 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u45 Z2413 45),Z6862,(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3827⟩,⟨⟨(R u7 Z343 7),(R Z5371 u38 38),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6076,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7274,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4275 u42 42)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5580 u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1787,Z6368,Z1787,Z1787⟩,⟨(R u57 Z3019 57),Z7777,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4620 u127 127)⟩,⟨⟨(R u27 Z926 27),(R (R Z5670 u42 42) u100 100),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u71 Z2023 71),Z6652,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3498,(R (R Z5019 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5246 u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1206,(R (R Z5859 u117 117) u127 127),Z1206,Z1206⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3880⟩,⟨⟨(R u65 Z422 65),(R Z5389 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1572 27),Z6168,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2833,(R Z7454 u80 80),Z2833,Z2833⟩,Z4387⟩,⟨⟨(R u71 Z745 71),(R (R Z5598 u38 38) u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z6428,Z1827,Z1827⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7829,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4699⟩,⟨⟨(R u28 Z984 28),(R (R Z5701 u100 100) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2082 u100 100),Z6726,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3550,(R Z5078 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5123 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5754 u42 42) u48 48),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2222,Z6795,Z2222,Z2222⟩,Z3647⟩,⟨⟨Z291,(R Z5336 u117 117),Z291,Z291⟩,⟨(R u121 Z1270 121),Z5984,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2634 u52 52),Z7024,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4119 u14 14) u127 127)⟩,⟨⟨Z485,(R Z5514 u48 48),Z485,Z485⟩,⟨(R u1 Z1666 1),Z6240,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2916 116),Z7598,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5633 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,Z6504,Z1963,Z1963⟩,Z3352,(R (R Z4942 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5153 u42 42) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5781 u42 42),Z1108,Z1108⟩,⟨(R u76 Z2281 76),Z6834,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3784⟩,⟨⟨(R u71 Z327 71),(R (R Z5356 u48 48) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u27 Z1358 27),Z6028,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u116 Z2703 116),Z7224,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4235⟩,⟨⟨Z599,(R (R Z5550 u42 42) u127 127),Z599,Z599⟩,⟨Z1746,(R Z6316 u80 80),Z1746,Z1746⟩,⟨(R u121 Z2958 121),Z7659,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4548 u38 38)⟩,⟨⟨Z906,Z5650,Z906,Z906⟩,⟨(R u7 Z1995 7),Z6610,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3425,(R Z4989 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5201 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5842 u48 48) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6866,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3833⟩,⟨⟨(R u71 Z364 71),(R Z5376 u42 42),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,Z6086,Z1487,Z1487⟩,⟨(R u126 Z2812 126),Z7286,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4295⟩,⟨⟨Z705,(R Z5585 u127 127),Z705,Z705⟩,⟨Z1791,Z6382,Z1791,Z1791⟩,⟨(R u57 Z3030 57),Z7783,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4659 u48 48) u117 117)⟩,⟨⟨(R Z966 u87 87),(R Z5677 u100 100),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2053 u38 38),Z6672,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3505,(R Z5045 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5258 u38 38) u42 42),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1221,Z5866,Z1221,Z1221⟩,⟨(R u121 Z2541 121),Z6952,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3884⟩,⟨⟨(R u65 Z430 65),(R Z5400 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z6180,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7470 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4419 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5608 u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,Z6440,Z1836,Z1836⟩,⟨Z3231,Z7850,Z3231,Z3231⟩,(R Z4715 u117 117)⟩,⟨⟨(R u116 Z1000 116),(R (R (R Z5710 u38 38) u42 42) u48 48),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u121 Z2117 121),(R Z6749 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3568,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5128 u42 42) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5759 u42 42),Z1076,Z1076⟩,⟨Z2239,Z6810,Z2239,Z2239⟩,Z3689⟩,⟨⟨Z296,(R Z5342 u42 42),Z296,Z296⟩,⟨(R Z1282 u91 91),Z5998,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u116 Z2645 116),Z7154,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4139⟩,⟨⟨(R Z515 u12 12),Z5518,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1694 65),Z6260,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2928 u128 128),Z7605,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4502 u100 100)⟩,⟨⟨Z877,(R (R Z5637 u48 48) u127 127),Z877,Z877⟩,⟨(R Z1972 u110 110),Z6524,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3373,(R (R Z4951 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5163,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R (R (R Z5785 u42 42) u117 117) u127 127),Z1115,Z1115⟩,⟨(R u46 (R u45 Z2296 45) 46),Z6849,(R u46 (R u45 Z2296 45) 46),(R u46 (R u45 Z2296 45) 46)⟩,Z3792⟩,⟨⟨Z334,(R Z5360 u100 100),Z334,Z334⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6048,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7258,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4259⟩,⟨⟨Z628,(R Z5567 u48 48),Z628,Z628⟩,⟨Z1758,(R Z6328 u80 80),Z1758,Z1758⟩,⟨(R u121 Z2962 121),Z7704,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4571 u42 42)⟩,⟨⟨Z910,(R (R Z5654 u38 38) u100 100),Z910,Z910⟩,⟨(R u71 Z2010 71),Z6620,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3445,(R (R Z5000 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5223 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5850 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2452 u127 127),Z6877,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3858⟩,⟨⟨Z387,(R Z5380 u42 42),Z387,Z387⟩,⟨(R Z1498 u94 94),Z6120,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2818 126),Z7334,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z5589 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u100 100),Z6404,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z3046 121),Z7793,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4668 u48 48)⟩,⟨⟨Z971,(R (R Z5688 u48 48) u100 100),Z971,Z971⟩,⟨Z2064,Z6688,Z2064,Z2064⟩,Z3527,(R (R Z5051 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5276 u42 42) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1226,(R Z5872 u127 127),Z1226,Z1226⟩,⟨Z2560,Z6973,Z2560,Z2560⟩,(R Z4072 u14 14)⟩,⟨⟨(R u76 Z469 76),Z5406,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1606,Z6192,Z1606,Z1606⟩,⟨(R (R Z2876 u87 87) u127 127),Z7496,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4435⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u48 48),(R (R Z5613 u42 42) u117 117),(R (R (R Z781 u12 12) u14 14) u48 48),(R (R (R Z781 u12 12) u14 14) u48 48)⟩,⟨(R Z1894 u38 38),Z6462,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z3235 u61 61) u64 64),(R Z4731 u127 127)⟩,⟨⟨Z1008,(R (R Z5715 u38 38) u42 42),Z1008,Z1008⟩,⟨(R Z2183 u110 110),Z6756,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3589,Z5102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25437 ok25437)
