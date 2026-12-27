import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s42809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 88521223348365) (lf 9371909858729212428340) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550758555) (lf 6493929530858903093260) (lf 12550758555) (lf 12550758555)) (node (lf 1603345245797105732) (lf 999917875672891430) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 756688309476966532) (lf 1053928084040663068) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 55528894341157) (lf 116561923440716) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 7010456383720266088468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192090831) (lf 1044946176975650878) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879587985) (lf 7822239225953552613400) (lf 11879587985) (lf 11879587985)) (node (lf 128104984289417) (lf 738667312957390860) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714443) (lf 8191246163922941165590) (lf 16040714443) (lf 16040714443)) (lf 3227907)) (node (node (lf 1253401) (lf 139648446742556) (lf 1253401) (lf 1253401)) (node (lf 11745452199) (lf 7453151213295266594824) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 972888580924456992) (lf 50033349713947) (lf 50033349713947)) (lf 3375405))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 10805829787) (lf 8043618185729653817398) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 972865489837752332) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040927463) (lf 972885283060613162) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136196747268) (lf 12214919222) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125905424130181) (lf 125358553464916) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575865442438) (lf 7231979442191768993812) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974385) (lf 1071984267817238596) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 8486484142194890063896) (lf 46731190542357) (lf 46731190542357)) (node (lf 96218878664867) (lf 909811794976522266) (lf 96218878664867) (lf 96218878664867)) (node (lf 131956429389968) (lf 7010510430214329516058) (lf 131956429389968) (lf 131956429389968)) (lf 3293453)) (node (node (lf 119307280507017) (lf 8412679160297501147176) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030849705) (lf 972868788104249352) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232909938767) (lf 1044928583044513828) (lf 52232909938767) (lf 52232909938767)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 2214830097) (lf 117659958689846) (lf 2214830097) (lf 2214830097)) (node (lf 175926021586976) (lf 7305703363693911605260) (lf 175926021586976) (lf 175926021586976)) (node (lf 1080992019110461608) (lf 7453340386469849055280) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 647199) (lf 14630469639) (lf 647199) (lf 647199)) (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (node (lf 129207314784459) (lf 1044957169273520148) (lf 129207314784459) (lf 129207314784459)) (lf 811059)) (node (node (lf 117108257235077) (lf 8633832917002489233436) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941055131661) (lf 855780694075883568) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497259668) (lf 8781559990880253329434) (lf 14497259668) (lf 14497259668)) (lf 3326231)) (node (node (lf 85231410240267290920763402) (lf 98967589650476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557187605) (lf 8781505937789120135176) (lf 3557187605) (lf 3557187605)) (node (lf 123710025162911) (lf 8191264186018032074788) (lf 123710025162911) (lf 123710025162911)) (lf 3424585))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 1008894837821472912) (lf 9371900854828492554298) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5704884293) (lf 972886380558991372) (lf 5704884293) (lf 5704884293)) (node (lf 130857655943338) (lf 1044946176036126768) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 6198808653873847435288) (lf 1695919) (lf 1695919)) (node (lf 3288670247) (lf 128658162139236) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 6494019608349008805910) (lf 112713566560397) (lf 112713566560397)) (lf 1007675)) (node (node (lf 84023517438318590189256710) (lf 9371783744745506291740) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 792728653582860428) (lf 127556637335622) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967038103) (lf 1044931881311010848) (lf 14967038103) (lf 14967038103)) (lf 3326241)) (node (node (lf 8043618172539944263818) (lf 125355869110316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 450613) (lf 5682263784414951669772) (lf 450613) (lf 450613)) (node (lf 193520556818464) (lf 7305766428382346068006) (lf 193520556818464) (lf 193520556818464)) (lf 3539285)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 720662262378037388) (lf 123157382692916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1532077) (lf 6272586616372495335436) (lf 1532077) (lf 1532077)) (node (lf 128108474179749) (lf 7010555475006696325162) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 221195) (lf 11275395112) (lf 221195) (lf 221195)) (node (lf 88255274378863047984037892) (lf 123158993305676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839118407) (lf 972862191839690772) (lf 5839118407) (lf 5839118407)) (node (lf 140203907735759) (lf 1071975471321563198) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1543675923) (lf 7822257240352062128152) (lf 1543675923) (lf 1543675923)) (node (lf 1044928033423917192) (lf 855760903269236748) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101190349) (lf 8781559988681230073878) (lf 15101190349) (lf 15101190349)) (lf 3318163)) (node (node (lf 18143619768329) (lf 98967321215016) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 7453160220494521352200) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 999917875270238240) (lf 122610245001371) (lf 122610245001371)) (lf 3211569))) (node (node (node (lf 1597579) (lf 3506539) (lf 1597579) (lf 1597579)) (node (lf 10671579287) (lf 8633913996089433210934) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 1044925282898968588) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257831) (lf 1044943976610185258) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 12483354682) (lf 112711552966797) (lf 112711552966797)) (node (lf 6641602578041397330052) (lf 9371981933915436531796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 180324605132808) (lf 1044939577087213588) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175194345) (lf 1071975471858434118) (lf 16175194345) (lf 16175194345))) (node (node (lf 83417800140907063963435012) (lf 8486511163792654336024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129205167038635) (lf 855771898385514528) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933395) (lf 1044931880908357658) (lf 5704933395) (lf 5704933395)) (lf 3260687)) (node (node (lf 119307817394313) (lf 8412724196293774934056) (lf 119307817394313) (lf 119307817394313)) (node (lf 132503030800529) (lf 7305676339897124077576) (lf 132503030800529) (lf 132503030800529)) (node (lf 69825364418591) (lf 972874287541518372) (lf 69825364418591) (lf 69825364418591)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 6509830161) (lf 8634103147273783115830) (lf 6509830161) (lf 6509830161)) (node (lf 5033746499) (lf 7231979437793722482700) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 8781505959779352690736) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 127005338443943) (lf 126458467762266) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043708269824413548682) (lf 7010483406417541988374) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 958549)) (node (node (lf 117110136283269) (lf 8412490002516081475612) (lf 117110136283269) (lf 117110136283269)) (node (lf 1351106279510458380) (lf 127555160989744) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232641372183) (lf 7453223284083444187168) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 7822257251347178405932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148048020) (lf 972886380290555912) (lf 12148048020) (lf 12148048020)) (node (lf 140202699612375) (lf 1071975469576732708) (lf 140202699612375) (lf 140202699612375)) (lf 3244363))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 8191264172823892541452) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574823) (lf 1071984266475061296) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 9371648634557661675544) (lf 2214731789) (lf 2214731789)) (node (lf 26940786647049) (lf 128658296356966) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 972874286601994262) (lf 5302214727) (lf 5302214727)) (lf 1720444884832075870)) (node (node (lf 100615582834835) (lf 8486484144393913319452) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 15571026043) (lf 4228259887) (lf 4228259887)) (node (lf 119311441764505) (lf 972881983854592032) (lf 119311441764505) (lf 119311441764505)) (lf 3309861)) (node (node (lf 18143888236565) (lf 131952938975276) (lf 18143888236565) (lf 18143888236565)) (node (lf 434217) (lf 6272559594774731063308) (lf 434217) (lf 434217)) (node (lf 123710025179297) (lf 7453367402570055188518) (lf 123710025179297) (lf 123710025179297)) (lf 3490135)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 4228128799) (lf 9371972909123995729972) (lf 4228128799) (lf 4228128799)) (node (lf 1417373) (lf 7453178237092054122508) (lf 1417373) (lf 1417373)) (node (lf 127558718357668) (lf 1044931881982099498) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1269899) (lf 11543830572) (lf 1269899) (lf 1269899)) (node (lf 99517145063587) (lf 128656551526476) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151012419) (lf 7305631310497920057364) (lf 56630151012419) (lf 56630151012419)) (node (lf 140203773485263) (lf 972886384317087812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 112160387203096) (lf 10134659219) (lf 10134659219)) (node (lf 32438747504683) (lf 909804098797781004) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101173905) (lf 6125039693076896153626) (lf 15101173905) (lf 15101173905)) (lf 3211529)) (node (node (lf 2214797333) (lf 9371765736944066543656) (lf 2214797333) (lf 2214797333)) (node (lf 7583703087) (lf 7010483398720960593928) (lf 7583703087) (lf 7583703087)) (node (lf 14698496154) (lf 7010510435711887654948) (lf 14698496154) (lf 14698496154)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966579351) (lf 112162400469046) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196298398) (lf 7453232280287582666764) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 131407143297191) (lf 8781559999676346351658) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412526040113556504708) (lf 131955623329876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 972886381095862292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124957360) (lf 999917878088810570) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167022243) (lf 127554087247904) (lf 129205167022243) (lf 129205167022243)) (node (lf 1744981) (lf 8191210137324945391642) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 972861642219094152) (lf 125355600674856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1080961229026328720) (lf 7453277314084833198088) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105785658228184424395685918) (lf 972881984123027492) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954585) (lf 9371981917422762115126) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 8191210129628363997196) (lf 13356277955) (lf 13356277955)) (node (lf 13355992209000575549482) (lf 1044942877501194288) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1302667) (lf 15436144742) (lf 1302667) (lf 1302667)) (node (lf 8486285992611741450374) (lf 139652607492186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 6125057705276382412822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2089143)) (node (node (lf 7822230218758660702340) (lf 8412526031313100505116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686315) (lf 118760007491646) (lf 11879686315) (lf 11879686315)) (node (lf 1540282755446259734) (lf 1044926383752790048) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 3440925)) (node (node (lf 120407060603027) (lf 8412670155297269645356) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309015) (lf 8191264170624869285896) (lf 4228309015) (lf 4228309015)) (node (lf 9371954918371161194702) (lf 7453250308979743342630) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3440973))) (node (node (node (lf 1677860873) (lf 1138695) (lf 1677860873) (lf 1677860873)) (node (lf 11476983971) (lf 9371972912422530613306) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 127557845483532) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324303) (lf 1044942878440718398) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 8633832914803465977880) (lf 3288604689) (lf 3288604689)) (node (lf 92919941079177) (lf 139653681234026) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 972881983183503382) (lf 7449731143) (lf 7449731143)) (lf 17114718399)) (node (node (lf 118209782161559) (lf 8634085118581622439964) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468971) (lf 5460866824533992112136) (lf 7449468971) (lf 7449468971)) (node (lf 1008925627905638552) (lf 7453367399271520305184) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260711)) (node (node (lf 1279039888305635348) (lf 8412634130898297126964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 7305577262904345001996) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 7453376409769309945894) (lf 6913040483) (lf 6913040483)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 6375596059) (lf 9371999930721760002100) (lf 6375596059) (lf 6375596059)) (node (lf 8523341883) (lf 7010483400919983849484) (lf 8523341883) (lf 8523341883)) (node (lf 1612349146651181126) (lf 1044939578563608618) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 42334217805837) (lf 12080701492) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119098552453) (lf 119860995244116) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023109831) (lf 7453232284685629177876) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 1044946177378304068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 8265105198911463276568) (lf 1220629) (lf 1220629)) (node (lf 90068884478223274941366282) (lf 118757188919316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159128408208) (lf 7453205266386399789082) (lf 123159128408208) (lf 123159128408208)) (lf 3178765)) (node (node (lf 84122774184073) (lf 9371783751342576058408) (lf 84122774184073) (lf 84122774184073)) (node (lf 7583703081) (lf 1044925282630533128) (lf 7583703081) (lf 7583703081)) (node (lf 53332690034767) (lf 7231889378995314442276) (lf 53332690034767) (lf 53332690034767)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 6509830175) (lf 8486457137089800208438) (lf 6509830175) (lf 6509830175)) (node (lf 516145) (lf 7453250294686092181516) (lf 516145) (lf 516145)) (node (lf 128108608659625) (lf 1044957170749915178) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 385041) (lf 14362435670) (lf 385041) (lf 385041)) (node (lf 88858040197222780681601030) (lf 123159664394326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 1044946174157078548) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007715) (lf 127558248759390) (lf 1007715) (lf 1007715))) (node (node (lf 86321931657349) (lf 6715371533333206204444) (lf 86321931657349) (lf 86321931657349)) (node (lf 8633913990596238000266) (lf 909820591069544490) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544308434414017740820) (lf 1044943975536443418) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211543)) (node (node (lf 32437673631771) (lf 131952670539816) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 7231979435594699227144) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862875) (lf 7453376408669798318116) (lf 140202833862875) (lf 140202833862875)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 725166411895472272) (lf 112162668904506) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1613893) (lf 7453367388276404027404) (lf 1613893) (lf 1613893)) (node (lf 15973834954) (lf 1044943977012838448) (lf 15973834954) (lf 15973834954))) (node (node (lf 1433735) (lf 15704612970) (lf 1433735) (lf 1433735)) (node (lf 1384489) (lf 9371999954911015813216) (lf 1384489) (lf 1384489)) (node (lf 1495237412451287052) (lf 7453223278585886048278) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 139653413519542)) (node (node (lf 30238650343447) (lf 7822239228152575868956) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686309) (lf 891820486613844036) (lf 11879686309) (lf 11879686309)) (node (lf 14564384967) (lf 7305703374689027883040) (lf 14564384967) (lf 14564384967)) (lf 3178785)) (node (node (lf 120409073901723) (lf 117659287601196) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292327) (lf 127557845450760) (lf 12819292327) (lf 12819292327)) (node (lf 9371954918370892693662) (lf 972874287675736102) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 10201653272) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894275619) (lf 9371999934020294885434) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839618) (lf 7010438369321756573716) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110621361578709332299202606) (lf 1044943977952362558) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187981) (lf 94568200896536) (lf 1187981) (lf 1187981)) (node (lf 128104447402121) (lf 666609718516678668) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827023) (lf 972885281718435862) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 125354795368476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702699) (lf 7453115184498247565320) (lf 11879702699) (lf 11879702699)) (node (lf 123159866671256) (lf 972886381901168672) (lf 123159866671256) (lf 123159866671256)) (lf 3195179)) (node (node (lf 88521223397525) (lf 8412670159695316156468) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957843482) (lf 1044916486805815308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913024067) (lf 972888581327110182) (lf 6913024067) (lf 6913024067)) (lf 3244383))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 10805813397) (lf 8412697181293080428596) (lf 10805813397) (lf 10805813397)) (node (lf 105015911211163) (lf 7453160222693544607756) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603345245797105700) (lf 127557845696550) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 756688309946753158) (lf 10470088732) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 55528357404677) (lf 117661435084876) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026937276964839556) (lf 7231817312605183361044) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507192090799) (lf 8781560010671462629438) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1319057) (lf 8633895965198249279512) (lf 1319057) (lf 1319057)) (node (lf 792726454291169416) (lf 792710508083281932) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972615) (lf 972888580253368342) (lf 14966972615) (lf 14966972615)) (lf 3252619)) (node (node (lf 18143619768341) (lf 8412490009113151242280) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226795) (lf 972858892499451912) (lf 12819226795) (lf 12819226795)) (node (lf 12765696389844703002698) (lf 8191264183819008819232) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391789))) (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 10805829783) (lf 8264979114614571089974) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 7010501415318493364236) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777095) (lf 1044942877098541098) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479126669) (lf 12214255627) (lf 112710479126669) (lf 112710479126669)) (node (lf 125906229502117) (lf 8634112170965712289876) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 7453340371076686266388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 24696987758) (lf 1044946177512521798) (lf 24696987758) (lf 24696987758))) (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204361732267) (lf 909811795379175450) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839167571) (lf 7453232287984164061210) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 88520954912905) (lf 117659019165736) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318390276241) (lf 1044926382142177288) (lf 97318390276241) (lf 97318390276241)) (node (lf 69825364451415) (lf 7010555471708161441828) (lf 69825364451415) (lf 69825364451415)) (lf 3211583))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 53328528777233) (lf 119858981978166) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 7453277316283856453644) (lf 1597507) (lf 1597507)) (node (lf 128108541542568) (lf 972881984928333872) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 647215) (lf 14630838362) (lf 647215) (lf 647215)) (node (lf 100616656707747) (lf 139652339056726) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509461699) (lf 7010456384819777716246) (lf 129206509461699) (lf 129206509461699)) (lf 679987)) (node (node (lf 117110136316053) (lf 92369446043676) (lf 117110136316053) (lf 117110136316053)) (node (lf 24741897609229) (lf 909823889604427824) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295793812) (lf 999917874867585050) (lf 14295793812) (lf 14295793812)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 8412535047308448284716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3557072917) (lf 7453367386077380771848) (lf 3557072917) (lf 3557072917)) (node (lf 140202833862863) (lf 1044946175230820388) (lf 140202833862863) (lf 140202833862863)) (lf 3457353))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 1008894837687255184) (lf 117660227125306) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6778626117) (lf 8191246158425383026700) (lf 6778626117) (lf 6778626117)) (node (lf 1957999) (lf 8781560002974881234992) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 8412417942723020161048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26940786663433) (lf 9371999957110039068772) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 7453250300183650320406) (lf 13758931085) (lf 13758931085)) (lf 25502367860)) (node (node (lf 84023517546408279848181766) (lf 112160655638556) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1433647) (lf 127556637384774) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 7231979448788838760480) (lf 14430036119) (lf 14430036119)) (lf 3178789)) (node (node (lf 8043618171440365453450) (lf 126455380754476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3691421737) (lf 5903624713299868942348) (lf 3691421737) (lf 3691421737)) (node (lf 193520556818464) (lf 7453340380972290916390) (lf 193520556818464) (lf 193520556818464)) (lf 3359063)))) (node (node (node (node (lf 286731) (lf 3539297) (lf 286731) (lf 286731)) (node (lf 1302559) (lf 8486529193584326639668) (lf 1302559) (lf 1302559)) (node (lf 1532061) (lf 7010456379322219577356) (lf 1532061) (lf 1532061)) (node (lf 15571132612) (lf 7305703380186586021930) (lf 15571132612) (lf 15571132612))) (node (node (lf 352267) (lf 11274616843) (lf 352267) (lf 352267)) (node (lf 88255274414891845003001860) (lf 125358016593996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 6125039689778361270292) (lf 6912860231) (lf 6912860231)) (node (lf 140203907735727) (lf 1044957172092092478) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (node (lf 1044931881915957384) (lf 891789699885613068) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16174932173) (lf 999917874599149590) (lf 16174932173) (lf 16174932173)) (lf 3482023)) (node (node (lf 2214797335) (lf 6863008542915004121128) (lf 2214797335) (lf 2214797335)) (node (lf 16040583343) (lf 972859992011096072) (lf 16040583343) (lf 16040583343)) (node (lf 14899962058) (lf 127557845647392) (lf 14899962058) (lf 14899962058)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 6494001588452941152268) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608413863) (lf 972888581595545642) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 12483387450) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8412526040113757855906) (lf 8855491114249139077204) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 7453367392674450538516) (lf 1663051) (lf 1663051)) (node (lf 132507192074417) (lf 1044957172628963398) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980732527781374738436) (lf 123155503644696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816082649251) (lf 909815093511405600) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107619411) (lf 7231979445490303877146) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 720660063086346376) (lf 123156577386536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 797232803100295312) (lf 7453250292487068925960) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 105784551419033653416149022) (lf 1044931881579446308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (node (lf 87046200935750735069642768) (lf 125356540198966) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570617411) (lf 7305766414088694906892) (lf 5570617411) (lf 5570617411)) (node (lf 61030076801099) (lf 7305793455477668479024) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302673) (lf 15033524320) (lf 1302673) (lf 1302673)) (node (lf 127005875314855) (lf 128657491050586) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634004080183119200394) (lf 7453205264187376533526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 958517)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1351104630041640972) (lf 909831586185822270) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1540282755446358086) (lf 972867690203217952) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3293467)) (node (node (lf 87421711769747) (lf 102266124582956) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 8191246156226359771144) (lf 1499191) (lf 1499191)) (node (lf 122610245099679) (lf 1044957170347261988) (lf 122610245099679) (lf 122610245099679)) (lf 3260747))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 2886000675) (lf 9371927876426256826426) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1044946173620207628) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897103) (lf 7453367415764194721854) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473613) (lf 6862945483724127797272) (lf 3288473613) (lf 3288473613)) (node (lf 2751766537) (lf 131956831289446) (lf 2751766537) (lf 2751766537)) (node (lf 6375989323) (lf 7231979443291280621590) (lf 6375989323) (lf 6375989323)) (lf 1720444884832075838)) (node (node (lf 118207768879251) (lf 119857237147676) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 130856380178542) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509721) (lf 8191210140623480274976) (lf 123709622509721) (lf 123709622509721)) (lf 3162407)) (node (node (lf 18143888236557) (lf 139649520484396) (lf 18143888236557) (lf 18143888236557)) (node (lf 434201) (lf 6493920523659648335884) (lf 434201) (lf 434201)) (node (lf 15101321377) (lf 972885282792177702) (lf 15101321377) (lf 15101321377)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 8634112153373526245428) (lf 6375612447) (lf 6375612447)) (node (lf 102266662387868) (lf 972862191302819852) (lf 102266662387868) (lf 102266662387868)) (node (lf 1892455) (lf 7231979454286396899370) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 11543863340) (lf 1400971) (lf 1400971)) (node (lf 125905424130211) (lf 131955086458956) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687948871) (lf 7453205263087864905748) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203773485231) (lf 8191246189211708604484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 8265096191712208519192) (lf 10403094675) (lf 10403094675)) (node (lf 58826892337187) (lf 999876090942701580) (lf 58826892337187) (lf 58826892337187)) (node (lf 16174915729) (lf 7010483408616565243930) (lf 16174915729) (lf 16174915729)) (lf 3227913)) (node (node (lf 1677893641) (lf 8412553059507934543912) (lf 1677893641) (lf 1677893641)) (node (lf 3288703017) (lf 7453205256490795139080) (lf 3288703017) (lf 3288703017)) (node (lf 122060489179290) (lf 7453232293481722200100) (lf 122060489179290) (lf 122060489179290)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 14966841503) (lf 7896161326730020814902) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196232862) (lf 1044926382410612748) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15503777959) (lf 999917875941326890) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 14228217940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8412526040113757855876) (lf 9372026969911710318676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291179273090748661770) (lf 8191246162823429537812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958563) (lf 127557845991498) (lf 958563) (lf 958563))) (node (node (lf 117108257235091) (lf 128653061865496) (lf 117108257235091) (lf 117108257235091)) (node (lf 6862972516324592599178) (lf 792723702625468452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 7453367395972985421850) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 972865490711134344) (lf 9371972902526925963304) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1080961229026295952) (lf 972874285662470152) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 105785658223678075989245982) (lf 1044939578160955428) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457347))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 128655075131446) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624713411) (lf 1044939576550342668) (lf 13624713411) (lf 13624713411)) (node (lf 13355992209000575352874) (lf 7453376415266868084784) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1433739) (lf 15435874315) (lf 1433739) (lf 1433739)) (node (lf 8486322021408760414342) (lf 125359358771296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 6272631657866327261206) (lf 1679437) (lf 1679437)) (lf 1892567)) (node (node (lf 7822230220957683957892) (lf 8633886960198017777692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611234469) (lf 999903578733396030) (lf 11611234469) (lf 11611234469)) (node (lf 122610110881991) (lf 7453250305681208459296) (lf 122610110881991) (lf 122610110881991)) (lf 3473693)) (node (node (lf 120409073885339) (lf 8486457131592242069548) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691307031) (lf 1044946173351772168) (lf 3691307031) (lf 3691307031)) (node (lf 8265145767599913156766) (lf 1044928583178731558) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457357))) (node (node (node (lf 2751668233) (lf 702645114081869848) (lf 2751668233) (lf 2751668233)) (node (lf 93469629776035) (lf 126456320278586) (lf 93469629776035) (lf 93469629776035)) (node (lf 117111747289221) (lf 1071975467966119948) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291535) (lf 7453376422963449479230) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940489) (lf 92369177608216) (lf 9731940489) (lf 9731940489)) (node (lf 128104447402149) (lf 139654083887216) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449862223) (lf 8191210135125922136086) (lf 7449862223) (lf 7449862223)) (lf 17114587327)) (node (node (lf 100615985488019) (lf 123155772080156) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243495) (lf 5682227753418909384712) (lf 4228243495) (lf 4228243495)) (node (lf 1008925627905638552) (lf 972885282389524512) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309863)) (node (node (lf 1279039888305635340) (lf 8633995059783214399540) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 32439015923739) (lf 7453151215494289850380) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 972886382303821862) (lf 7181475939) (lf 7181475939)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 4228112407) (lf 131953475846196) (lf 4228112407) (lf 4228112407)) (node (lf 4228309023) (lf 7231844329804901122060) (lf 4228309023) (lf 4228309023)) (node (lf 1612349146651181094) (lf 8781505956480817807402) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 80999653353768227677749252) (lf 12080021515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (node (lf 963883583311200390) (lf 7453250299084138692628) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9372026984762365821102) (lf 999917877686157380) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 15944596496403) (lf 117657945423896) (lf 15944596496403) (lf 15944596496403)) (node (lf 90068884532267570048622602) (lf 909809595953266710) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 131955221430416) (lf 972865490777276442) (lf 131955221430416) (lf 131955221430416)) (lf 3195149)) (node (node (lf 119307280507029) (lf 112161460944936) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494582086001678942224) (lf 6272640657369000624136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69825498701915) (lf 7305676355290286866468) (lf 69825498701915) (lf 69825498701915)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 18143888220177) (lf 8634031089679745056822) (lf 18143888220177) (lf 18143888220177)) (node (lf 516129) (lf 972870987395973132) (lf 516129) (lf 516129)) (node (lf 132506789404841) (lf 1071984266072408106) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 647185) (lf 1144031961552699403) (lf 647185) (lf 647185)) (node (lf 88859811084653856798556166) (lf 125358687682646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 8781559987581718446100) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007699) (lf 1071978771601277022) (lf 1007699) (lf 1007699))) (node (node (lf 99516339658901) (lf 6862945485923151052828) (lf 99516339658901) (lf 99516339658901)) (node (lf 8633913991695749628042) (lf 909820591472197674) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1531287650685190164) (lf 972888580521803802) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3227927)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 7453340364479616499720) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 8191246171619522560036) (lf 123710025195679) (lf 123710025195679)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 8264866511433774596240) (lf 9371864826031473524794) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6778560579) (lf 1044942875085275148) (lf 6778560579) (lf 6778560579)) (node (lf 15973834922) (lf 8781541988576371720240) (lf 15973834922) (lf 15973834922))) (node (node (lf 1695879) (lf 16107266160) (lf 1695879) (lf 1695879)) (node (lf 26940786663461) (lf 131956428636256) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098150412) (lf 972867689532129302) (lf 182524098150412) (lf 182524098150412)) (lf 1040507)) (node (node (lf 47830836387863) (lf 8633895967397272535068) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318390243469) (lf 118760410144836) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441649815) (lf 7453277327278972731424) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 120409073868947) (lf 119858310889516) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292311) (lf 1071975467697684488) (lf 12819292311) (lf 12819292311)) (node (lf 9371950412022486253726) (lf 1044931881713664038) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424597))) (node (node (node (lf 6198790635083801870468) (lf 10201686040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 7453160227091591118868) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 110621361574202983892762670) (lf 8781541996272953114686) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715081) (lf 8633886957998994522136) (lf 10805715081) (lf 10805715081)) (node (lf 97318121808009) (lf 666609718919331852) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 1044942875756363798) (lf 1958095) (lf 1958095)) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 126454307012636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879702695) (lf 5534689829625983565832) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 8191246169420499304480) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 10805813403) (lf 116560312827956) (lf 10805813403) (lf 10805813403)) (node (lf 11585104749883086422042) (lf 8781316788803793485836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913024035) (lf 8191264187117543702566) (lf 6913024035) (lf 6913024035)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 10805813389) (lf 119858847760436) (lf 10805813389) (lf 10805813389)) (node (lf 104466155389082) (lf 972859992279531532) (lf 104466155389082) (lf 104466155389082)) (node (lf 13134604253569890156580) (lf 1044957170481479718) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1138699) (lf 10470121500) (lf 1138699) (lf 1138699)) (node (lf 55528894275589) (lf 119860458373196) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 7305604288900155785236) (lf 1630279) (lf 1630279)) (node (lf 132507192058063) (lf 999917877283504190) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1450129) (lf 100065759117336) (lf 1450129) (lf 1450129)) (node (lf 1044931881915957412) (lf 792710508485935116) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714439) (lf 8191264178321450680342) (lf 16040714439) (lf 16040714439)) (lf 3260675)) (node (node (lf 13745439023113) (lf 94569274638376) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452267) (lf 5903633718300100444168) (lf 16040452267) (lf 16040452267)) (node (lf 12765696389844703002650) (lf 1044946174962384928) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (node (lf 12819112095) (lf 8412553067204515938358) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 7453223273088327909388) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407277777063) (lf 7453376411968333201450) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 12214951990) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692565637) (lf 8855473099850629562452) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294601) (lf 972881983049285652) (lf 4765294601) (lf 4765294601)) (node (lf 202317723713584) (lf 999917877820375110) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801187861) (lf 9371927857734559154200) (lf 46732801187861) (lf 46732801187861)) (node (lf 102815948431523) (lf 792721503199559712) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 7453250302382673575962) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 119307817394325) (lf 8486484150990983086120) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 8781397851398063046664) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232909938719) (lf 7305703376888051138596) (lf 52232909938719) (lf 52232909938719)) (lf 3277119))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 6509830173) (lf 9371927874227233570870) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 972874285930905612) (lf 4765294659) (lf 4765294659)) (node (lf 131957033582760) (lf 8191210149419573297200) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127004935774371) (lf 123159932829786) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314800843) (lf 7453178242589612261398) (lf 129207314800843) (lf 129207314800843)) (lf 13651140117477859147826)) (node (node (lf 117108525670533) (lf 7527046286976412385308) (lf 117108525670533) (lf 117108525670533)) (node (lf 26941055082509) (lf 909823890007081008) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551593620) (lf 127557845598234) (lf 118761551593620) (lf 118761551593620)) (lf 3195163)) (node (node (lf 85232590957989897477251082) (lf 8633895976193365557292) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11363716796102272647188) (lf 972885280778911752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140202833862815) (lf 8781559996377811468324) (lf 140202833862815) (lf 140202833862815)) (lf 3490121))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 1335331) (lf 9371909862027747311674) (lf 1335331) (lf 1335331)) (node (lf 6778691653) (lf 1044943974596919308) (lf 6778691653) (lf 6778691653)) (node (lf 62129856929895) (lf 999917876343980080) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 8486204919017992585240) (lf 1187857) (lf 1187857)) (node (lf 2751782921) (lf 131956697071716) (lf 2751782921) (lf 2751782921)) (node (lf 112713499443340) (lf 972870988067061782) (lf 112713499443340) (lf 112713499443340)) (lf 2089087)) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719403) (lf 1071965570817966150) (lf 3288719403) (lf 3288719403)) (node (lf 999917878962077846) (lf 7305766425083811184672) (lf 999917878962077846) (lf 999917878962077846)) (lf 3195173)) (node (node (lf 8043618172539877081226) (lf 128654404042796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 450601) (lf 6051198665889813790732) (lf 450601) (lf 450601)) (node (lf 23623114784) (lf 1044939578295173158) (lf 23623114784) (lf 23623114784)) (lf 3408215)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 2214846491) (lf 8634103146174271488052) (lf 2214846491) (lf 2214846491)) (node (lf 1482925) (lf 7231817308207136849932) (lf 1482925) (lf 1482925)) (node (lf 15571132580) (lf 7453277332776530870314) (lf 15571132580) (lf 15571132580))) (node (node (lf 614411) (lf 11275427880) (lf 614411) (lf 614411)) (node (lf 88255274414894044227608580) (lf 8855473095452583051340) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6912925767) (lf 7010483405318030360596) (lf 6912925767) (lf 6912925767)) (node (lf 140203773485287) (lf 8781650082664010203198) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812127763) (lf 9371783742546483036184) (lf 1812127763) (lf 1812127763)) (node (lf 1044931881915941000) (lf 891789700288266252) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16175079631) (lf 1071975468637208598) (lf 16175079631) (lf 16175079631)) (lf 3383707)) (node (node (lf 1677910025) (lf 8633895973994342301736) (lf 1677910025) (lf 1677910025)) (node (lf 8781505959783715651750) (lf 5903651732698609958920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14899962010) (lf 1071975469308297248) (lf 14899962010) (lf 14899962010)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 14966579355) (lf 8412634131997808754742) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 7231871351402665394188) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16040911047) (lf 8191264189316566958122) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 13691347020) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8412490009117514285188) (lf 128657088397396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829979623499) (lf 1044942875622146068) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194289) (lf 8781650087062056714310) (lf 16175194289) (lf 16175194289))) (node (node (lf 83418980840614172431630340) (lf 9371954879332323426328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 129204361715875) (lf 909815093914058784) (lf 129204361715875) (lf 129204361715875)) (node (lf 5839151123) (lf 7453340374375221149722) (lf 5839151123) (lf 5839151123)) (lf 3326223)) (node (node (lf 7969714099905612644488) (lf 8486529186987256873000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026328744) (lf 1044928581165465608) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105785658228184424664186910) (lf 7231979450987862016036) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 88521357631641) (lf 9371972910223507357750) (lf 88521357631641) (lf 88521357631641)) (node (lf 6644359235) (lf 7453340366678639755276) (lf 6644359235) (lf 6644359235)) (node (lf 61030076604459) (lf 7453367408067613327408) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 1144037459983581280) (lf 1433745) (lf 1433745)) (node (lf 100617059360931) (lf 9371999951612480929882) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478226456714) (lf 972865490508840982) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2089191)) (node (node (lf 7822122132367603810436) (lf 7527082315773431414812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1351106279510409228) (lf 909831586588475454) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1540282755446358038) (lf 1044925284241145888) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3375389)) (node (node (lf 120407194837147) (lf 9371783753541599313964) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405351) (lf 1044943974328483848) (lf 3691405351) (lf 3691405351)) (node (lf 140202699612367) (lf 1071984265669754916) (lf 140202699612367) (lf 140202699612367)) (lf 3342667))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 8781559983183671934988) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856897071) (lf 972885284402790462) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 7895963151853741735960) (lf 2214731785) (lf 2214731785)) (node (lf 3288670217) (lf 139653412798566) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 7305766419586253045782) (lf 7449731147) (lf 7449731147)) (lf 1720444884831944766)) (node (node (lf 100615985504407) (lf 8412724189696705167388) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 127558247948382) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493337) (lf 1044939577892519968) (lf 123709622493337) (lf 123709622493337)) (lf 3211559)) (node (node (lf 15944730714125) (lf 100067638165556) (lf 15944730714125) (lf 15944730714125)) (node (lf 335897) (lf 7010429357724455305228) (lf 335897) (lf 335897)) (node (lf 15101272225) (lf 8191237165519779430438) (lf 15101272225) (lf 15101272225)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 6125039685380314759180) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 7453340383171314171946) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1663115) (lf 981883684142137396) (lf 1663115) (lf 1663115)) (node (lf 125905692565667) (lf 139651667968076) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 972865490374623252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762366017742) (lf 1044943978355015748) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (node (lf 58827831877675) (lf 127552745021452) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079569) (lf 7231844337501482516506) (lf 16175079569) (lf 16175079569)) (lf 3260681)) (node (node (lf 2214797321) (lf 8633913988392851816488) (lf 2214797321) (lf 2214797321)) (node (lf 62125695672361) (lf 972865489569316872) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826911) (lf 1044926384021225508) (lf 1826911) (lf 1826911)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 8043735279319965663286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019320927797406) (lf 7010528436916257636364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1071984270166769830) (lf 127557845729322) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 139275) (lf 14362402902) (lf 139275) (lf 139275)) (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 972888580119150612) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958547) (lf 1071975472126869578) (lf 958547) (lf 958547))) (node (node (lf 117108525670547) (lf 131951596797976) (lf 117108525670547) (lf 117108525670547)) (node (lf 8633859947400709554314) (lf 118758262661156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287650685304900) (lf 1044942876024799258) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3293461)) (node (node (lf 972865490711117960) (lf 126455112319016) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1080961228892078224) (lf 1044931879700398088) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123710025195735) (lf 8781505953182282924068) (lf 123710025195735) (lf 123710025195735)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 131953610063926) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624729795) (lf 8781505939988143390732) (lf 13624729795) (lf 13624729795)) (node (lf 13355992207350703931434) (lf 972886382974910512) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1695883) (lf 15436177510) (lf 1695883) (lf 1695883)) (node (lf 8486322024707362447494) (lf 126458870415456) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 182524098199620) (lf 6493992586751244533782) (lf 182524098199620) (lf 182524098199620)) (lf 1892535)) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 95119232770189) (lf 127556100464702) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967054551) (lf 972870988738150432) (lf 14967054551) (lf 14967054551)) (lf 3490077)) (node (node (lf 102815008776339) (lf 116559775957036) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 8781559980984648679432) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371954918371161194654) (lf 7305703377987562766374) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3490125))) (node (node (node (lf 79790579942186610048679940) (lf 756688309610414104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 9371981919621785370682) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1071984264059142156) (lf 125907840311429) (lf 125907840311429)) (node (lf 110620845065368920025317422) (lf 972886383914434622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 9371702677753190219800) (lf 10805715085) (lf 10805715085)) (node (lf 97318121824393) (lf 909801899371872264) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695947) (lf 1044939577221431318) (lf 1695947) (lf 1695947)) (lf 140203773386943)) (node (node (lf 118209782145171) (lf 9371954881531346681884) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 5903588682303826657288) (lf 7449468967) (lf 7449468967)) (node (lf 119311374647448) (lf 1044942876427452448) (lf 119311374647448) (lf 119311374647448)) (lf 3326247)) (node (node (lf 1279038238836817932) (lf 112162266251316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909034) (lf 972858892767887372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6778806339) (lf 8191246172719034187814) (lf 6778806339) (lf 6778806339)) (lf 3162463)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 6375596055) (lf 139650057355316) (lf 6375596055) (lf 6375596055)) (node (lf 8523341879) (lf 7305631306099873546252) (lf 8523341879) (lf 8523341879)) (node (lf 1612345298024710182) (lf 7305793452179133595690) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 81000833945388945089052676) (lf 12080734260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517145063557) (lf 8486529211176512684116) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035941177349128326) (lf 7453277320681902964756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762097385646) (lf 127557845942340) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801122323) (lf 9371909843336049639448) (lf 46732801122323) (lf 46732801122323)) (node (lf 90068884532266470469812234) (lf 855768599447978010) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069697327248) (lf 7010501423015074758682) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3244301)) (node (node (lf 88520954929289) (lf 8265096200508301541416) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 7010510420318724866056) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690001999) (lf 7453250307880231714852) (lf 53332690001999) (lf 53332690001999)) (lf 3473723))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 2214830105) (lf 116560447045686) (lf 2214830105) (lf 2214830105)) (node (lf 4228259873) (lf 1044928581433901068) (lf 4228259873) (lf 4228259873)) (node (lf 132506789388457) (lf 7231979457584931782704) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 253959) (lf 1144031962425442390) (lf 253959) (lf 253959)) (node (lf 88859811120685952419553286) (lf 126458199326806) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 999917874464931860) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 130857454731374) (lf 1007667) (lf 1007667))) (node (node (lf 117108525703317) (lf 8264898035527627112476) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417261) (lf 999892583617118250) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 8191264180520473935898) (lf 119311307415701) (lf 119311307415701)) (lf 3277079)) (node (node (lf 32437673615379) (lf 8412526040109193527340) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 972881982243979272) (lf 1482805) (lf 1482805)) (node (lf 123710025162959) (lf 1044943976207532068) (lf 123710025162959) (lf 123710025162959)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008894837821505688) (lf 8412670162993851039802) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 46734412128323) (lf 8781532961585907662860) (lf 46734412128323) (lf 46734412128323)) (node (lf 130857655943338) (lf 972888581998198832) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (node (lf 2751782949) (lf 139653010145376) (lf 2751782949) (lf 2751782949)) (node (lf 13758980293) (lf 7453232285785140805654) (lf 13758980293) (lf 13758980293)) (lf 1007723)) (node (node (lf 47832447000599) (lf 100066027552796) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686285) (lf 118760544362566) (lf 11879686285) (lf 11879686285)) (node (lf 14564384919) (lf 972874287273082912) (lf 14564384919) (lf 14564384919)) (lf 3244321)) (node (node (lf 6862900449933387776138) (lf 8634085127377715462188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12282290327) (lf 1071984263790706696) (lf 12282290327) (lf 12282290327)) (node (lf 1843297) (lf 8781442903887011250214) (lf 1843297) (lf 1843297)) (lf 3473749))) (node (node (node (lf 684626317392527492) (lf 756690508633669660) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 972859992816402452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192090855) (lf 972888582937722942) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 98966247473176) (lf 11879456905) (lf 11879456905)) (node (lf 128104984289445) (lf 720652914045222924) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893198023) (lf 7453376400973216923670) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 7896026205551489900678) (lf 128653330300956) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819243183) (lf 5682263782215928414216) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905947) (lf 1044943975939096608) (lf 52232909905947) (lf 52232909905947)) (lf 3260715)) (node (node (lf 10537361557) (lf 9371900851529957670964) (lf 10537361557) (lf 10537361557)) (node (lf 12819325099) (lf 6051207673089068548108) (lf 12819325099) (lf 12819325099)) (node (lf 1876069) (lf 1044946175365038118) (lf 1876069) (lf 1876069)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 10537312397) (lf 8412724202890844700724) (lf 10537312397) (lf 10537312397)) (node (lf 1532085) (lf 6125012663782550487052) (lf 1532085) (lf 1532085)) (node (lf 1603345245796859940) (lf 1071984265803972646) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 106507) (lf 1053934681110429736) (lf 106507) (lf 106507)) (node (lf 88253503491431971867082756) (lf 8634085144969901506636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912794691) (lf 7453178241490100633620) (lf 6912794691) (lf 6912794691)) (node (lf 132507192058031) (lf 127557845893182) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 9371765728147973521432) (lf 1204243) (lf 1204243)) (node (lf 8560081976655523119240) (lf 855760902866583564) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040845519) (lf 1044946174291296278) (lf 16040845519) (lf 16040845519)) (lf 3293443)) (node (node (lf 1677910037) (lf 8633886966795087544360) (lf 1677910037) (lf 1677910037)) (node (lf 12819226791) (lf 7010438362724686807048) (lf 12819226791) (lf 12819226791)) (node (lf 12765696388194831515674) (lf 8781559994178788212768) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 14966595743) (lf 8486340043499488362550) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866551) (lf 972867688861040652) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638257863) (lf 972886382572257322) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 1053944576715079738) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229436549) (lf 126458065109076) (lf 125906229436549) (lf 125906229436549)) (node (lf 22012280900) (lf 8191210134026410508308) (lf 22012280900) (lf 22012280900)) (node (lf 24696987696) (lf 127557845958726) (lf 24696987696) (lf 24696987696))) (node (node (lf 46732801122309) (lf 8412724187497681911832) (lf 46732801122309) (lf 46732801122309)) (node (lf 129204227498147) (lf 855771897982861344) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704933443) (lf 7453277323980437848090) (lf 5704933443) (lf 5704933443)) (lf 3244303)) (node (node (lf 119307280490633) (lf 119858042454056) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833297) (lf 6494019600652427411464) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451407) (lf 7453277329477995986980) (lf 69825364451407) (lf 69825364451407)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3473779) (lf 4630814725) (lf 4630814725)) (node (lf 6509830169) (lf 123157516910646) (lf 6509830169) (lf 6509830169)) (node (lf 5033730115) (lf 1044931879968833548) (lf 5033730115) (lf 5033730115)) (node (lf 131957033566376) (lf 1044939578966261808) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1187979) (lf 1144034161448697946) (lf 1187979) (lf 1187979)) (node (lf 100617059377319) (lf 125358956118106) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768067) (lf 8191048005539336503318) (lf 129207314768067) (lf 129207314768067)) (lf 958565)) (node (node (lf 117110136348821) (lf 7822194192156302082076) (lf 117110136348821) (lf 117110136348821)) (node (lf 1351106279510458404) (lf 127555160940592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1761367) (lf 1044957169676173338) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 85232590957988797898440714) (lf 100067101294636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12148056213) (lf 7453376393276635529224) (lf 12148056213) (lf 12148056213)) (node (lf 122610245099727) (lf 999917875538673700) (lf 122610245099727) (lf 122610245099727)) (lf 3195211))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 8634058113476532584506) (lf 2617548835) (lf 2617548835)) (node (lf 6778560517) (lf 972888579582279692) (lf 6778560517) (lf 6778560517)) (node (lf 69826572574827) (lf 127557845778480) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 85772107743256) (lf 1140957193) (lf 1140957193)) (node (lf 3288670245) (lf 139653278580836) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 7453277321781414592534) (lf 1695823) (lf 1695823)) (lf 69826438225983)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 122060287156318) (lf 3288719399) (lf 3288719399)) (node (lf 123709622509781) (lf 7453340377673756033056) (lf 123709622509781) (lf 123709622509781)) (lf 3227941)) (node (node (lf 1286173) (lf 9371999926323713490988) (lf 1286173) (lf 1286173)) (node (lf 450585) (lf 6124985642184786214924) (lf 450585) (lf 450585)) (node (lf 15101321433) (lf 7305793449980110340134) (lf 15101321433) (lf 15101321433)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (node (lf 1482909) (lf 7305604284502109274124) (lf 1482909) (lf 1482909)) (node (lf 15369535652) (lf 972874287944171562) (lf 15369535652) (lf 15369535652))) (node (node (lf 1155211) (lf 963864887586111532) (lf 1155211) (lf 1155211)) (node (lf 95119098552483) (lf 126457528238156) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834057990211) (lf 7231844334202947633172) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407411994799) (lf 1071984267414585406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570256915) (lf 7822338305145354944536) (lf 5570256915) (lf 5570256915)) (node (lf 1400875) (lf 909804098395127820) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 1044957169407737878) (lf 16175079629) (lf 16175079629)) (lf 3178761)) (node (node (lf 18143619751945) (lf 100066832859176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 7453178234893030866952) (lf 1450033) (lf 1450033)) (node (lf 122060489179290) (lf 1071984265401319456) (lf 122060489179290) (lf 122060489179290)) (lf 3391797))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 12819095703) (lf 8633995060882726027318) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196298414) (lf 7305658327697637818380) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16040911015) (lf 1044946175633473578) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 981901276328181844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412526037914533249156) (lf 9371999948313946046548) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829979639883) (lf 7453376399873705295892) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145137) (lf 1071984267951456326) (lf 16175145137) (lf 16175145137))) (node (node (lf 86321931657363) (lf 125354526933016) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167055019) (lf 118757994176544) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107586627) (lf 972881983451938842) (lf 6107586627) (lf 6107586627)) (lf 3178773)) (node (node (lf 972865490711134356) (lf 8855464068462118993960) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8855234388183685070992) (lf 7305703361494888349704) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 105785658228184424664121374) (lf 7453340379872779288612) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954589) (lf 126456051843126) (lf 123705863954589) (lf 123705863954589)) (node (lf 97322144410151951708749891) (lf 972881982512414732) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13355992209000575549514) (lf 972885283463266352) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1695889) (lf 15301959780) (lf 1695889) (lf 1695889)) (node (lf 6715398561535624495238) (lf 131956025983066) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058123378647646346) (lf 1044923084546768918) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2089175)) (node (node (lf 7822230220957885309074) (lf 8264952078723155656732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318390292645) (lf 118760007442494) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540278906820018198) (lf 7453232291282698944544) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3391773)) (node (node (lf 102814874558611) (lf 112161729380396) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309031) (lf 972888579313844232) (lf 4228309031) (lf 4228309031)) (node (lf 140202699612319) (lf 6494019617145101828134) (lf 140202699612319) (lf 140202699612319)) (lf 3391821))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 999917873928060940) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 8191237178713918963774) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 8264898033328603856920) (lf 3288473609) (lf 3288473609)) (node (lf 97318121824421) (lf 131957099724906) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 7453340372176197894166) (lf 6375989319) (lf 6375989319)) (lf 17114718431)) (node (node (lf 118208171548823) (lf 8486511165991677591580) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 130857453920366) (lf 4228243499) (lf 4228243499)) (node (lf 123159866687700) (lf 8781505950983259668512) (lf 123159866687700) (lf 123159866687700)) (lf 3227943)) (node (node (lf 18143888187405) (lf 102266661453876) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 7231790286609372577804) (lf 1531963) (lf 1531963)) (node (lf 123709958062240) (lf 1044942876830105638) (lf 123709958062240) (lf 123709958062240)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 4228112411) (lf 128654940913716) (lf 4228112411) (lf 4228112411)) (node (lf 4228341815) (lf 6272613637970259607564) (lf 4228341815) (lf 4228341815)) (node (lf 61029808136231) (lf 972881984525680682) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 12080021511) (lf 1155085) (lf 1155085)) (node (lf 125906229436579) (lf 117661971955796) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 7453223277486374420500) (lf 118211393151171) (lf 118211393151171)) (node (lf 9372026984762366017710) (lf 8781541999571487998020) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84672462880915) (lf 8043744270026546003992) (lf 84672462880915) (lf 84672462880915)) (node (lf 90067113590792198824411146) (lf 127552745070604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429406412) (lf 7305631313796454940698) (lf 131956429406412) (lf 131956429406412)) (lf 3293449)) (node (node (lf 88520954929301) (lf 102265856147496) (lf 88520954929301) (lf 88520954929301)) (node (lf 7583703085) (lf 7453223270889304653832) (lf 7583703085) (lf 7583703085)) (node (lf 53332690034775) (lf 7010528450110397169700) (lf 53332690034775) (lf 53332690034775)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 8265096208204882935862) (lf 1318945) (lf 1318945)) (node (lf 9371806279240076607646) (lf 7305676342096147333132) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 132506789404901) (lf 1071975469979385898) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 253969) (lf 14362001419) (lf 253969) (lf 253969)) (node (lf 56628540153895) (lf 119861129461846) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 8191264177221939052564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958515) (lf 1071984268219891786) (lf 958515) (lf 958515))) (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (node (lf 8633913991695816810634) (lf 855777395541000234) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531287650685304852) (lf 7453376403172240179226) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3162391)) (node (node (lf 1269787) (lf 128654135607336) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 8781442887394336833544) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195727) (lf 7453367401470543560740) (lf 123710025195727) (lf 123710025195727)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 123705863905425) (lf 139650191573046) (lf 123705863905425) (lf 123705863905425)) (node (lf 111063963566275) (lf 7305793435686459179020) (lf 111063963566275) (lf 111063963566275)) (node (lf 131407411765419) (lf 8191246178216592326704) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 15704580202) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 128657893703776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524098199564) (lf 7010501420816051503126) (lf 182524098199564) (lf 182524098199564)) (lf 1761463)) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 1237015) (lf 1237015)) (node (lf 11611234445) (lf 1071961172771455038) (lf 11611234445) (lf 11611234445)) (node (lf 122610110881943) (lf 7231916398394055458848) (lf 122610110881943) (lf 122610110881943)) (lf 3522845)) (node (node (lf 120407194820755) (lf 9371900847131911159852) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 999917873659625480) (lf 105015642742935) (lf 105015642742935)) (node (lf 9371954918371161129118) (lf 7453277330577507614758) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375445))) (node (node (node (lf 92919001325701) (lf 1053925885017407512) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528357404707) (lf 128655343566906) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182341) (lf 5903633724897170210836) (lf 125908377182341) (lf 125908377182341)) (node (lf 110621361578709332567638062) (lf 8191246185913173721150) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 8633850929201975492632) (lf 11879456909) (lf 11879456909)) (node (lf 128104984289447) (lf 909801899774525448) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695943) (lf 7453367393773962166294) (lf 1695943) (lf 1695943)) (lf 140203706269886)) (node (node (lf 6715326495144419672198) (lf 8486529180390187106332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449600047) (lf 7305541231908302716936) (lf 7449600047) (lf 7449600047)) (node (lf 123159866687640) (lf 7453376406470775062560) (lf 123159866687640) (lf 123159866687640)) (lf 3162411)) (node (node (lf 1279039888305586188) (lf 8265096207105371308084) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104751532957909018) (lf 8191020978444014092300) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 1044943976341749798) (lf 7181492323) (lf 7181492323)) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 6375858207) (lf 7822257256844736544822) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 7453205258689818394636) (lf 69823216705591) (lf 69823216705591)) (node (lf 1612349146650951718) (lf 7453367404769078444074) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 81000834017446539126980612) (lf 12214255623) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229469349) (lf 8634103163766457532500) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 1044931880505704468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9372022478413690945710) (lf 8781650085962545086532) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29139004497941) (lf 8265123213309972791320) (lf 29139004497941) (lf 29139004497941)) (node (lf 90068884532267569981440010) (lf 891797396467007514) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429406352) (lf 7453223280784909303834) (lf 131956429406352) (lf 131956429406352)) (lf 3260685)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849709) (lf 7453232278088559411208) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701911) (lf 972870989006585892) (lf 69825498701911) (lf 69825498701911)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 9371900852629469298742) (lf 53328528777241) (lf 53328528777241)) (node (lf 401441) (lf 7010555458514021908492) (lf 401441) (lf 401441)) (node (lf 131957033582820) (lf 7305766433879904206896) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 385055) (lf 1008926172627337306) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 128657222615126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 127557845549076) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 1071984269562069086) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 8412471988117571960860) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941055131685) (lf 1071950177655177258) (lf 26941055131685) (lf 26941055131685)) (node (lf 14497259716) (lf 1044946174559731738) (lf 14497259716) (lf 14497259716)) (lf 3293463)) (node (node (lf 50031738740763) (lf 8633886968994110799916) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187621) (lf 1044939576281907208) (lf 3557187621) (lf 3557187621)) (node (lf 140202833862871) (lf 972888581192892452) (lf 140202833862871) (lf 140202833862871)) (lf 3408201))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 1008894837821505680) (lf 116560715481146) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042021443) (lf 7453376395475658784780) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772237994) (lf 8191264192615101841456) (lf 15772237994) (lf 15772237994))) (node (node (lf 1695903) (lf 17046790270) (lf 1695903) (lf 1695903)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 1044926383081701398) (lf 13758980237) (lf 13758980237)) (lf 1007707)) (node (node (lf 84022336846697872777953286) (lf 102265050841116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11611185293) (lf 999907976779907142) (lf 11611185293) (lf 11611185293)) (node (lf 122609976533143) (lf 8191147090228696973344) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 8043492070650799079562) (lf 123156845821996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104465886920854) (lf 5534689831825006821388) (lf 104465886920854) (lf 104465886920854)) (node (lf 23623114846) (lf 7231979452087373643814) (lf 23623114846) (lf 23623114846)) (lf 3490133))) (node (node (node (lf 756683911430455428) (lf 963856091493089308) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 55528894308389) (lf 8634031101774372962380) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276495052932) (lf 6125012668180596998164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735787) (lf 8191264200311683235902) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187977) (lf 6863008534118911098904) (lf 1187977) (lf 1187977)) (node (lf 128104447385737) (lf 720652914447876108) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972619) (lf 972886381230080022) (lf 14966972619) (lf 14966972619)) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040468655) (lf 5903624711100845686792) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 8781541979780278698016) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 10537361549) (lf 117659824472116) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 6272568601973985820684) (lf 12819325083) (lf 12819325083)) (node (lf 55531981545509) (lf 8781559997477323096102) (lf 55531981545509) (lf 55531981545509)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p42809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c39d807502be0b641e582cea0d7022c7eb506983ce0962833c449208d419600280749f4f3e9c062506386da3dda830c10520bd1ed63da87c790a61f1a82fc09306f2038a266c095099941761e782be874f0e9c071505b8dce16ca7d4c0c51f520582268c09509a14166035837b01c5414610b808920a1415e1e78f76a0ab13e42ed505387aa3e3a828c10d209f0f547eb504d863e003c0e0504b9fb21dea800c05f007209a4800831e8e5b1cb4062504980be06240b050478c9a12da822c7230189410e7bc82baa08306347c75033a0660312421c85910861b1281fc419131540f635783b2a077017c16f803900e940e6228849aa06f062407682e306ce3e3a81ac0cb01ba1b9c33c86a107653e3e02f8fb30ffa1dcc15c800f000a3e3a7d9c05f0e2e1cfc7d94fa79f4e0af2819c7290f4b20bc3d2503186b640be35783aea05b0cf41d5502b821a085404583f107aa070480c90299f561d1a381c013018a1c0c37e50278ffa1dfa812c0690462155c0bc47bd8f521ef2811c6ab0765408613782a8a03f1c94062501d81960eaa80dcfd90e394066086815e862f0fc418b50178a56165c2c24f7180d63dc280ac22b20270df4219501181160c5a807c8670f3321643cc500d905e1df2805c3192013026c803c77f0ffa1c82802c0f706b60eaa801c08f01ee0d6c7e650018efe004c3fe87069ee30dec7b84fff90ce1fb642c87ec9ffb3eac3bd4ffb8e5603127fcc7e9101221b23ecc8590fb13fde1f089be8ddb167c3764ff5845610da7dcc04901e6019c7dc4ff38776107c1fb4ff181ea3e927f7c19d01013fb64ed85a313b13fae27d80e29fd30f0c1434fe7809602027e2c0f31f893dce06580d11ee53f9618c8fe3818a1c0c3bc4fe190a21dda79ac04d1e693f7e1358617057d3f76426876e9fb71d747ecc84d0e253f4e03182e31fa53f5e03080c51f5205923cbc8650f2d3f5608187898bda09821cdc7790f120e6a7e9c03700e91c6e429871a9db71b143718edb10813f467a888638dc63b6c431470d8e1a218c7a84fcf9d9a20327c3c6c51f0e20327e6c05301553f2e045806304d63ef418c876d1f93214c3bc4fa79f4e1dba7e3c0631f793f16047804901553f0e39380c48f6f21343db4fc18ed63ef27dfc7730ffa1eea384c70907353ef613582ba9f77080412c4fb9830201f27dbc4490a921252794c04b1e513ed60268eec9f6701d4001815e9f63013477d478990a61e227d7c0951f5b13d4071478b8f1603127d5c84d0e753ea639d8fa7909a1c9a3c5c7291e4e057a384c7090f153e9604782011ee53e8e42887368df7018437d4fa180c200e407681891eeb01d40628f750e1d3e7e41787489f173e2c3b54f9d842a057a7cdc06700f93e66428876a9f2f019c03d4f9590a61d123acc0c50e8a1c0e42987248dff1d6412541e18122078237dc10d018a1c8c39287270df61bfc38187590e8a1cec12581c30b2e05827c9c11102ed3e4639e882f0ee13e3e0af80751f1b1cdc7c5c8510e1d3e2642987309f0f219442042b381260aca7c2c0491f07067403e4f15812a3c527c0c2691eff0f0c02182869efb1c243b94f7b90ce208e42c88229ef31dcc06287090e550ace1c1833685570aac00d82b2817b02fc05e8f7784d60ae27bac8510e453dce02880aa9ee309b4167408180ce02027b7c06b070e09b41684f6d90d620ee352870b8e1620ea7b5c01d1ed300bc1544431809e3bb20f2c09103c910be21880dd085d3d9e27d869e9ecb06ec0f8478f90b21e3a7b1c10304bd3d86246854a9eaf08cc21980e10bb1178e37185e31eae215a7afc5e11ebb1b2429188050fb614da7adc5df1eb31f647abc85910053d562b48f53827a15027a8c6db0dd93d3e2468ea8908b21143624f4d8ea21f6e42787da9e971fcc404879e9e931f5c3f5c8650fd53d1e08083aa9e8b152c3eb87e390ca1f8a3c8c84f0f213d0e1c183329e830e0419a45218db61ba4351886310ca20d228bc517019e148279fc6c90a4614d279ec019005a11ea79dc26f06a60cca79cc55f022d3cde03380fd05f601ea79ac06705fe0202799c09509fa11542684f318222052a797c5030462157c2e94f2d819e037c12d4f2b80da1274369849a9e53019c07d81a300f91ee63dc8f27905e1cf2792c62709393c8e1138f219e121b3c2eb4f1f81aa036c0184f1d8d8e181c78dc6e31022213c42d4f198da6159403684fd09393c5e03684fd09353c5627f84d09e2727a4788c40914f53c3e07d8223033a0962786c50701c53c2e27c8f09844e174a783c0fb0446067412d4f0581f6019c0d4807c8feb21443fa42638192035c12f425d84c6032c12e4f038bd63c0627c851e9dff037412f4efd80ce03f417d807e9df7019c17f807e9df304041d84ef78d9a18fa77ac37f0d393bce14f86109de315943698eee9dcf02542298ee69ddf13dc2eac06d08a212722e8c5d501be1742776c06701fe01fa775c06709ee1272774c06701fe01f2773c4dd09ea1322772c4f709353b8e153829700613b8636f84ad1dbf160c76ec6e30fd63b6e43288549db309c41994ed78dbe12b4329480f90b2203a76ac6df1da70d1c768c6e30f0a20f442e4ecf8dbe12b42c34ecd90ca218a765c3970d4d3b2637083bb082e0fd2763c27107020b5a762c6df0b2e14ac2c14ec3872e0d1a760c48d094d) (q (ReplayFast.packedGroup 6 0x214442986f90ed61ddc39880131f7a3ddc18c85f9079a0cf419f8daf00a602ac0f387138256149c76d40c59f26328c696811b177639041118e1500d205f406282191cfe155c73e40c5806e0b8c077810b04d602241b380631cfa156c2ab8e73018a39fa20dc1c31f7a17e429783f31db5046e07a80691f0901f60c2807d0ee642f408d906508363e94044836907e209ac18f871305c6415a389c369172642a45bc441b81120da46e88b9f1a9e30c41f880ef03d600d41a0872a8237046c84b40c589de0314821872510a61bf4243801282373e4c111836900d2022c85f8c871a462e3c608803700c609ac07782e306820c643bd877f109a1ff4389876f0e4242e47bb809b0302046c20d8177005a1de285fc08b1f260da410b83f1218209ac18f877b109a42fa861cb8103da2de2860c08b186232641a0810b03da0c6c80681c09f27088c03481971f251dce03e8773217b349c6eb90bb9c1a02241f8837304d642ea858c089021607a40e047738ee6425a3c2c83d0f091dce03e90b10ee64194135808b06d20fc485dc31f0ef6213485e50b7887a2e4a858c08b06d201f40c290b104d642dc0c08197217e21343bd831f07e22e3c64390b91f1642ea85fc369217b1dbc85dc063079e424c7bb50b981de3f4a85bc223216b0814859477984d6018c045877b0ef2213442987010ede1c940098fbd018a121c30984e7093a34da859c0f504b142c607a808b06d201f40c28b9f1a46017c077821707e242c40c0819719320bb401b810b00ea1c3c42887430eee07040f38736a16303d411190af84c242ae2f68df88f4703d4047835f015501f60c2807d1a4e1e8c6eb501980d2088c0ce81768f4738341b9826b212201a4111819d1e1e05dc0f38107201101f60c287a3203201f47d2501980fa4062854c0eb068207ac84650a7820e0444804909da13a07ac0f48bf2a13b307c0f68c92a11b022c1f8831f0efe1ff439090090006026a834c03f050d4066832826b0116018c1b483f1063e1dec426876f079e406282bc77b109a1dbc031836920ad413618c877f0ffa1c84834809aa0730d0419f8c24a013022c10b83f1214e07023d1c07d0ee710f46a7474581161d7c3ad882f10a61df43a2904c80fb01a4111819d02ee006403e472ba0120c6a03ec069033a03ec03e4185830a1cac6f18e411a5a3854677873b0e7b10fc6b3473b84d6043410a808906ce018c39d8c4d06820c643bd884d0ede0f4c80c473b84d60d9c03183d305c23ddc3b8882f0ede1cf4426815f0ef6061c18c8ca3067a3fc2395c4391a4e375c7068ce70112085c1f8810d00c60dcc13583d5063e1e9c3bd87790efe213442987fd0e761e8c3a58fcd02ca10840e08181047a168c0f38d5b1cbe03ec1138258891f03ac031806704ce0b6c01f82b90ee61ff439587070e7e031400981650886123c2a38ee51c4940ce7948c989f4b10f46a9407b86d240cc66283d5207209ac0458063009203cc033818100f60b647bb876f109a1dec18c833d0316061c7d28d18a0730f5410d83692072419621e8d18a07309ac045806301e60b847bb87730ede1ff4426873f0ef6057c18c8109067a3e967d28c86a06709ac045836907e20c7c3bd884d0ede018c1b4908f20330b847bb4fcd842e018c1ea90189e1717ac7854185830a42746964fc181de01d401d8e6b1f67023c19e84e3015d128e0318fb309461c3c30988511f813ece03a803b207239aa7c7c01f005a12723d3c089215106168468f8f1bae37445cf8d2319ba423c0c247378116023c18f831b04d20cf47e68d92830b043410b80ef00be0fc40458369030a07240e081e70e9237ec39b81891a9e03d43d34737842e03bc02f83f101160da480c87370e7a2144417870f1f661df41c9831a9f67017c0458fb30ffa1dfc832831e8f4f060412d8df88e9316847eb81650b4e1cfc3d384208b43168c2d090330841061602f808b0e8e1d24426882f0e761df480c831b0312061419e8d4f1fe232627c7d08d211e3e3a84ac5ed0a3d3e3e1b98063212a2e3c6938d25198a03bc171808b04d6086c81b8f771f1e34643b78185109a321c3bd8ff1067a0c6284ac37300c6022485583f104d60c7c3bd884d0ede42547bb50aba156383212dc2270bd2096a856c06d094542ae1b9821719c62eac820c2e3208142a60e490a7a01a0c7a852c5910bad428e33f86f6a01b40343a4509f8206146a846d08d213a423c84f90a18872375a3d3c7fd0f4d427e10b8373212610e45d88ce7188606340738f8ea08303bc820509385c2424a84ecde31c822eec677836701de0b8c0c6909b842a42661e98f8ea12f10e470650958872424e1728bb0a12310e421d8d5a948b423c2c78a4508321014510508f879e0f4466e508d9a4634b45c78d27198a0dcc17183d501de063410d8f8e8f9b1ea43e64f37809a3cda836c04b20d9422e4288742830704240c1815ea11300b42405087812208b4838407f80ce01fa842c11300613bf60268efca1070ee476d50818446038a83fc169022d41f613682ac9fc73f8c18f507b809e3ba283cc3850d3d16062c08edaa0bb018c82e507781f63e6a83ac06720e91ca639480c4a0eb15ac03e502b80c640aa839c10509ee038a838c10520df13e40714f8380d23e0a836c19900f51c9e071801700f91c8e02f80c500be1c8c3938851109a) (ReplayFast.packedGroup 6 0x40c857505181d60d041b2803f04d20c643bd90271fb23eac3b38721050e026c0f383eb07c23cec03a8cdd1e1e2e7a823c2ed173d3ede03a8f8d1e751c963928b9f05da1c945cf807b044a3edc3d18d929f6f03bc1b28039067e09a4720831919321dec39d8fd9030201d2720c365067e063e021807d84d20f0c18c82870ece1dea03dc07d07963edc031807b031e39046938e0d16862d14621836f07e2085c044826b063e1dec3be8fc91fba3e7c3d282bf0842411c6ad81eb01d2071480f85a70ce6412643186e8a08f39041359043193a0dbc1f883cb063e1dec7ee82b905b2424c822c0fb0346012c7cb504383da1cf281bc8571f97201c2ef418f831e3f2a81ac1030a31405e11181ed1936065c0888fbca01713543ea8856a00340046ce9009809a3e6a800c0eb06ce00fc133834505721db438d809b1fe7079c7874fdf8afa3b6a0c7cfb706ce01ec03e83cb04d6063c60883411fbe0c620c7c26b06ce063c7efc77b1fba0b8415c4fd39fba3d020c7c31f06320fc41a08c4c80f73edc03d818f1c8242ec6934fd183123cea0c7c18f1f97425c70a4fc19b3a1e8e02982050f453e9e19e82a8969b42e464d873b840242ca0c7cfb706ce01ec03e83cb04d61cec7e08bbb16962d346968d6705c6063c7a08ca30eda3df47e48717063201440ca80f91f4d3f067e082e3216d3f06135836707963d043b68fc9063e0fc48324fbd8dae05e239dc26b06ce0f2c7de8bbb05c63d043b68f7d1f921c5c18c833d1fe21cec6514fbd8796424c13583671e821db47be8fc90e2e0c7c18c83f1067a2e3c7f88c870e77064c85c407b80f61cec8488e408e7701ec7db807d07961cec6a9843d1c291cee39d90651a591cee170873a8e7b042c42f473b84d60d9c7a0876d1f920c7c1f8873c80f701247db807d079601ec7208d271c1a0dbc1f8826b063e1dec7ee82b905b23fbc1ef407b80f610e470a407b809203cc7c18fb700f633bc39d8d2c9f6f42846f14fa780be3f02391c06b0e451d2610f87489f4b13cc81a45a1843e168237dc2190df53e861b7908c9f3b018c8214f8580c63e9a7bbc6db1fa13c960368f249e87012c7cd486581164002430c20f1f41217e1b79008862f022c18b485d811a411a42dc08d20cd2166279905a90ab0dcc828485380ca3f7a428c4eb1f6d060e1078182909f01b4839484d841e4122422c20f206d20f61b68fca90671b847f9407580be01d2329c6dd0ca5195636e86548ca31b74328464f8dba193a2c1c6df0b0518163638604838302240e042b980c60ae204fc087013d028604380a0863b022c18e431981160c620e1c0890385072604481c88137021c04d44b3811a12ca24ac0650929071604481c4857f018c15f42bb80c60aea15ec06305790596030816482c301840b0416380c2058a0afc06102bd12c604684b0896b023425a409d810e02721e2c6cb078914ee364853a8a731b2429c45378d9214da18fc08b063d12de04684b68dd31b6c37443f58dc20fd22c3c6df0b0d161636f858487f71b841fd43f98dc20fe21fbc6e107ed14d636485348dd71b6c375431b81160c6a0e3c089038d181e36386068c031b1c30046038d8e180a418c06920d920be4278844903b213c40e47e7909e1f9a3e0c84f0f81204642788109013216442a47cf90b21f3a3c1c8590f051d3e42c874e8e0321343804767909a1d9a399c84d0e651ec642890448df3214437c47af8f621eba3d0c7b10f411e563d887948f0f1ec43c347578f621d5a403c809100d1fce40487f28fd320243f447df90121f7a3eac8090fa91f1640487c48eab20243aa444f907a113a413c83d104d207e41e881e8fa720f43e947c3907a1f0a409c83d10251c1e432870690432194410481990ca20623d4c7a910651ffe3d487fe8ffb1ff441847698ffa1da23fdc82f0ff51d7e417875e8dfb214c37e476590a61d92371c8610dc5215e42f86e290ab215c371484b90aa1b8a424c85d0dc5211e42d86e28d8b212c362484190921b123d9c8470d891c1e42086c4889f1ecc22740138e0e004a382c70500251c0638080128dfb1bf400946f98df2004a7a0c06320c53cee08680611f393c5e10690b09e0703cc0248f969df71b7c80b46ed8db61bb2772c0931e813b660498f429d8f024c79d477f80b63bea3bcc06d1dc91dde0818f028993025426440b3811e02ca057c08f015d0b3e03582ce8997025426544cf812a133a16bc06b05ad0b4e03582d285a301ac16842d580d60b5219dc09306750cce0498332866b024c19a433781260cda3b9c0931db10ce60498338893b01b424e417780d205da0bec06902f905fe034817e8107019c04140ad811e02b2055c08f015502c604780b082f701a40bd417980d205e20efc09103bd077604881dc83c702440f1449f80da127a250c06d0941126e036849a8edf115478b476b81fe3ec23a1c04f1e091cc60358ec68e5708040d190b28e4b061420dc1a91bf1061602480f31f3503161c58fea80fb061403e80c51bc5063e17180f1041a09ac044836700c6042c0c781e9006e3f4c38788510df21d0c3b58013083642c2062ce410e7a38541358d2d011239041b38f931946031462680eb068200f40f6900a818b34b47c98ca30216385413580891c820d9c0318b4d1696023c07a811b177603bc1718037018a06047e9870f0e22))) (q (ReplayFast.packedGroup 6 0x407c777848b1ca51c167938704a1ef13dc28c50f58fe6160a872d0e504bd43ce3cb884aa1e300bc23e401380263462877c54902c943a6071838b1cc5437e3d086c4a1830e2c34e4b2b887e2caa814c59d0b32058481481c296571c9417080128e2730943b58c6a80271c94135836500f6004c0778b2b0e26307c1a0803506321dec7ec90eb00e91c4e0818712a0971c3c81cc26b21d12c4607790b900ea00d45f947139656004c077872504d60d9403d8713162206040cb90d5068200d48254b11844a03bc135806306ca022c81c8b11031a319c6018f9302220f2c0bc90251e82156c6348f7d2182317a588c26b044a40e486a88fb87b63e4a389cb2b002603bc392826b00c60d9404588fb030242dc86f8341161e2c445f9810b006e42e438787111fb23e647f086f91f120ae47e3831f0bf20f3438986130886139c248849d18bd1c4e7e181b90e2543b62af90aca1bf0604135836506321dec7ec90dea09b184c8568c5e91f701ec1128b2b00261c94135903917e623ec1e58f411efa1c5c48190b891f71c94135801300f6089481c8b2b120623ea81cc0ef06ca022c1a080352099240e0c98bf291f701ec11282590816103c216838b0cba240c1f088fa9657004c077872506ca01ec81c90eb165543962bd90e4a1d7022c0c98c930302018c0c68d81199608bc088817702f240941e5855b1b063d046bb82191efa42fa872c1e703852cae81c872500f6439459550e99f323f84873c2b921220c7a872d0b719960444806819b1b01438e19e90e1840e02aa806c22f07b605da596c1c1201a0c7a595d039002601146a48053165a2cac392826b00c60d940458c93021642e401b870f0e223e647f086f91f123f1c18c831f0bf20cf41f9871303ce437607c80aaa073004c392807b044a03d481c81811f76064c86e87a3192d433e7c58f40a07340e43d190cea1bf42e486f819f18f5437e85c8cb4a19f011485ad0b719b2067c6df5039844a42d2022c0ef06ca0cfc82840138e4a09ac1b28013219e40e40228c1ea07309ac1b29039008a2de281cc18101f6402481c40458682011281cc26b06ca40e402250cf802606048678185172543761358365067e011286dcfd30ef54366367842ea19f01ec11280130302435c39d90cea1af03d405ec1812179011618c877b1fba0f9c15c40138e4a004c07280eb008a307c5bc80bd009a3e0c86a40bd81d609ac1b29039184a0c643bd8fdd05720f2c86a8e411f262fca022c0130e4a01ec0228b93017a3fde6a4876b1b0902f61358365067e0c643bd8fdd05720f2c85b8e411996324c11781991785011639280450f4602f23bfc67717a902f61358365172e0cfc18c877b1fba0ae41e5877f17023e4c05e477f9c822e5a022cf290e4a1e8c022819d216e33647208c7a808b01240728f9a80271c94135836500f601140098c1f17260d0418c877b204e3f7439082b907961dfc7fb90b7199608bc5e1c11102ed1dfe60f909d21a6324a009c26b00c60d94045877f16f20d0441e83190c261dec8138fab1fba1c8415c83cb20d23e4c5c48215021a05847fd85470926139c5e390ad088611440098041178541a65bc90c321a62e024c3c7af0dc51dfe79480fb130e1dfc0268f9b033a43541a09068a1ab42dc601506984d60d9418c90270e4242dc63d8c0311ef00f40f6809a8eff09ac1b2903906320e6c3bd8fdd05720f2c86a877f033a41a23bfc22511ee102c3bf865ca1ab09ac81c839b1e1e41a61358365072e0c643bd87671fba0ae485b83e119b241a46014987930e0d82869c03d0135261e1358365067a0c643bd8fdd05720f2c112840d08221024787842d0716197433582ff07c2261a335d0b71a0d0116392807b008a01443358b9301e63e6c7fbc19921a119ae11280f5040209640d18197017b42dc5c440458e4a09ac03d8045172603cc02480bd07360cfc6a4807f05fe36121cdc36507360c6205ec0f3011e43547e2840b081e434c1cb806704d6018c1b2808b107a0c64335877b204e3fec7ee80bd04320f2c6c1842f0dea19747fb50d5992639041af8d488cd7139c33580e30716361a869c22f21a342dc6654045808a433e5c08e410f462e5a866c2050155432e37a838b0869011602290c9867a431e1028fc4a18b3c6c30250c1843242fe2778ffaa17731ec85bc3d321633d047c88f3a8eff0e2c216404581ea1c94135836506321dec3998fdd057242c41e983e1216e042c7208129008a42ec85e819d19b21dfc67b50bd80923e6a85dc04901ea3e0c68350b7809203d47c18c7aa16309ac1b283190ef63f7415c81e71f8a3c3c1e98c7b1c820d7c66c50a98fd22102850c0f300fd425e086820d0e3a1c647d5908b02be0704848c3cb07de10b2846c7eb0b32160a839c45108f941b607c906789c602ba828c2690072412e18c904b00e91c963929050a0c700fc13490578136401c18c5051887e353a823c33d03ce3f12392c36500f61c94618834101d6414482382d901f6411464c81ed021600f404d871d0e321ccc7d58fe1063209a46c9804d1fde3e5c66e81811e760f8c0945051986203ac1a090511b26415c64c81ed007a026c38e8fd920c62e7c0c98074a0c730c464c803d01d607b404d871d1f561ccc085906303020674094906599ba0f8479d5063809a41da82bd05720b706946fc5057844a) (q (ReplayFast.packedGroup 6 0xfcc37e844d08961a9c883c70b0f6543a604780c51cc608bc706826b01120db403190e90c2620f47e3833d0eda1dd47f88fc90f52327418f867b021600dc1f786e50dfa110c102877904b205c421750e989ee12842ad8e5c9c9b09ac044836d00c643a4621803500ea1c3c3888f991fc21c6c7c48f4106320f2c1a18f931b4e327408581ed0df204ac04e84430a62134c22e8e4d00b611ea874c22f00d209ac1b68063011e03d4883861321d2397c70f8b2b1cc6185c72950e981ea023c04482192216139c27990e8a217407c3d88fc90e1e0c6403a833d006e3fc464e510786da20f47e3833d1efa3fc438b8c9d006e01d2392c36d018213cc87c8e5f00ea2cac38786131f323f1a062c22f00d203120c2c0131bae061416e910a830b004c3928d5b1bae38341358d2701120db403190b719ce061407280e9188601247cd8199193a042c0f491071ca6442c021807d091e0cf439780af0df2138c2228e4ca20f349c6ad8c9d03d2042c706808909ee441c885cda70ed63982883c26b06da018c021848f0e5e3e6437c8fc7088643f6309849c830b375c69390b719ce06140d08e5ca1eb139c27890e8830b375c6938d5b06da061462190ed83d63c2c8318da701020bfc73050e582f200b424d475b8e361d6a392c0131bae03ec39282d905ba369c86bc04d00fd1c9607d80131c1a375c1b68d27216e339c0ce87252183310c83d8e4d00823ca47cd8c9d009a369c800c34300f93c2e025804d193a369c5a6c1ed20c51c960098e0d1bae349c85b811b19cd123e0218045878604a2009c07b0e4a004c022848f175606540c681931aa6338c47d8c9a891f06041708d2501120d9c031848f1aa603c410681910316326c7158ce3022208bc0bc8177204a156c1e58e2d1c4a13bc7fd8f7d057238bc1338f351b39123e86b8c3901f60604170848f19c6400407d818107964064588c0191f35123e0c38f29193501160098045087e354a1e6d0f307e90116392801305c234941b383cd01ca03ac0778c391756012458880451e761cfc7be90fc879b01ec112872500260b846928367091e2eac84d8ce3079a30e478582191c5a42cc5a650b988a2126a5a6c2e117560d9c84d8ce3169a00648604b4d85c22eac01a80750e223e2438d870f1f320d9c84d8ce3169a0ae4132800f04ce367485c8c9b022243068128e2aa1732eac01a81ed0252026c1de833d05520ac4185863d0eed3c2e1708bab06ce426c6718f0b2167067c7154f0b80c60d9c04482e1175600d403a870f0f62139c7cc908b2136338c1128b4d05720af40078613216605e40168111215a326c71281ed09de070c716857b1e1542ce8598e2d09de38942ad8e2aa167184c273855f1c4a13c47188e2f0d5243025a6cbab006a01d43888f89079605dc7c98107193607b4395c3e102510f36009872506ce3494170848f1756426c671806900f6089404780f50e5608647168e1f1c622d340cb8c9b006e42e438787111f320f3415e86130c2e3894281855f215a00b41ed817e879b349408582e101122ce459d8367079a3f02786c50321d90f361e687651f12018c13383c305160aec37e812d0be2117c30b8527089f113c3d94b4d844a0d9c1708bab2136338c034808f01ea1cac10c8e2d1c3e38c45a6873b21661c3c3888c9b03ce3e647c4810b006e04a41f082bd0c26185c5958e249c3f0e2c7864b2b8a06441a019c08900c600cc028805300aa01d464d8d9d1c3e1c44085826707863e243b286fd025a117c145472b81ea023c1b382e12136338c03482250112018c39581971936042c85c870f21161ec427380e3071638c427984f11c5a38942f5855f21ca3c22395c0f5011e0d9c170909b19c601a4112808900c610545a6873b21661c3c3888c9b03ce422c3d88f89021600dc0e181c109ce04a4095852501c60f041c583f51c621e7c27990f4891f004c69280fb0e5630e48858b2b091d442e019804b009a326c6ce810b03da0d14884c3c3013604a47f9c7330e39123e009872b18721c941708d2501120d9c83b819d0346338c64d810d07a63cec0f6803d1fe6123c39c873f1b3a1c6c7c48f7d013604a415c833d077a09941544ff3821602241b383d3091e3fcc6ce472b81f601ec392801305c234941b3804916221cac595c21500891cae112872b1936042c0248b2b21fb0ae41338f839f0636727f9c2ff1c5d3e0e3b58e2e965703ec3b88f2702be0112588c04901f60f4c022cf8319c5004e392836704d6004c1a083190ef63f7402282e107ce3d02022c72504d60d9c009834106321dec7ee8fd901d6025c59582e11e8210fc1e583d31a3233147c98c87162200f45c78ff321f9004e392807b165630441708045030244240098195030a2e3a884c181044a03d439d8c87032642f45c74045887e01127e9c1991f3539063bd83d31fa501165958c111a321c94170807b1c822e3c02291089c8308943958c8705c23904884c7a31a3d441e2af84a0a1c301448704fdb9fb6092a882c5030935440e75a84f31d61430637a90c0a2033eac87fc3d31e75418e1a19062a0af00d40739056a09b0ee41fa4493831209ac03180750e1e3e8c7cc87b10df221347e384e70886151c249904ca1fb0d0482b47259a461c946e850fb8abe126a87cc0f906da09ac03180330076393427180af067a0c6441e8fc90c26) (ReplayFast.packedGroup 6 0x26c00787190e3e422c3d8875f038613cc278824b0af637ec6f885dd04663cbc84b8cdc8e6f004c6918dd100f62e7c0228c31063a112c1be80e7006a040439b83711bfe393662187110e36026c19e8d5b8d5a0ec239bc0131ba201ec0228c310e6e0c72621c07505b2310a39bcd23173e0404225837d01ce00d48318d931ab61c4438d809b067a1cda6adc10100ea219616c8e0c8897079c0f581ed1a9e3264080822510c90c7603d8b9f008a30c407380351ba2348c0098de306de0fc410b831d0896117c3a2871905b2026c04e833d09a6356c0828d4f049617741d58de981c214626adc07b173e37446f1836f008a30c4073831d20c6364c01a8d230896117c16c8719013a026c19e8de91932080c00981011a4637440228c3100f62e7c01a8de3063a0dbc07390631b26117c16c844b0e32027404d833d1bd232646ad83aa9bd3112c397810b208604a40958265077a1184154805b1bd10c766918dd100f62e7c0228c3101ce00d400981e703d607b46a78c9902020c7403a82d905d6364c6ad8e0d86b20eaa6adc10101ba219682d8258863b07ac6a781011bc6085c1f8836f01ce017c044870f21163f843d8831f0636003c134833d0392364c2bd831d0e6f1cdc1d5484d8bd6097a18ec4e706fe37fc2798dfb0bd63c8a022c07b173e004c02282d9063a0df417590051b250c7618e8d4f0876378a18ec20500f62e7c022801320060bac6c94045802603dc047807b173e348c6e880451a9e03b418e845f1bc60df44268039006e364c64c820720052136076820d00be022403a870f0e2a3f647d1908b0ebe092c4328cdd021a21347e881c10386165c1e583ef1bf63276119842c90cb01a411780e309ce3f0c1b880c51bfd117e225870f00ea000c002885e88970fc41b7908b1fc2117c007831e863b03dc0f381e919320144188c35d0155011600980f700f62e7c6e88d2308960c746f1837d044a1e8c6c98039008a02e41888201193201f419e874787560ec4096c6af0611011603a87111f1204b41008c990216011218ecb9f063a080464c810b006e217c22f826504d21d1c6c9873300a60d6c09483bd05521cde17e8dfc88bf0fc410b81c08897004c07b807b1ba2348c0f3831d1bc60894188d0ab04bd04b61128259007209a402f8075025a416c64c412d8e221d947c4870f0112042c1e186f9050e0a2c096833d08be0c4218ecb9f2006364c07b836f07e2112c39b877b0ece00e4134810b078601f4432828b067a116c188c0ab00aa37a203dc0131ba203f403d83111862348c64e8d4f03d610ec6f1837d1ab60c726d3c71d0e660fa40944d5b81d20b648318dfd06e2408c6ff4c9d98620b6407e8dd1208a326464e8de306fa0ecc3578dfc993b07b401e810b06de0fc410b90430382099413487470e96364c3999027009a04a418d83bd1f4d0c4603d82d90026030e07e804900fd01ee6918dd100f6353c0618c3100263274188831c9a4f197c443431181d207ac134803f0686418c04d83110e3a32647d58767033241941434c9d9a9e30c40748d2303d603f479b8d9320c60c447a18c988187004c6918dd100f6353c21d8de301861c923fac2071f891cd61be823320e1030e6738d93193a030c3fa831184d2042c02183c3091e1cbc39a908b0ed23c5c188828699cf0df449c40c386fa1fd407e804300fa0cf406183aa993b07a43facc99034e37e220dc2331c3d02fe07e8f9a80f7004c6e88d2300f6106c61880bf033a068c66e8c990fea02e418e898b807a40023fac1ed021a0df407e87f506e237fc4c58d9305f6310e1d986ab1bf92ec634080e2931700f41a191088feb418c18ecefd1b2502fe112837d01fa3cdc12c82611b26079c2ee803f068602fc05c807d19324114061c3011bf902fe1a1803f04d2418c04d80bf01860dc438e87191bfe3eac3b38fe10fea0a1c18e83c307de3264216843307961b9437a8f3b1bf633742d881110a8e05e220dc41b0e4924e617d90048e77432403e472581fa42f203dcdd11a46004c6f183f100f630c43928d9305f601348228fef19320f7c84781ed1316102c49c472584d2410c819407b9a46378c10b8dd107e2004c392819d034633748478c99021a057c03d87391b263e5480181e703811c966e88d231bc6004c79b8d9300f6112e64c818586ba3fc203dc26906de042c021885f208e01f2009c07b0026375c6938e0d00c60db404481850302112c5d89093032a06340c98d5b1cba339c64e82250e763e4c0888c43079640940bc80e71e82397c2ad8f7d043242fc729444b8302375c22582dd0e49112e0c08dd7089603946d38d5b03223d0c64e4da781ca0604706836d1f724302225c1811bae38341b68fb91886112c8768d5a8e4b369c79a8e608897375c1b68f0b030241da0c2c0131a4e02247068dd706da018c03d81851762424c85b8ce7045e112c6ad820d01da1c94621803503d601d438787110e2a1ec438d875f2072139c04e824b019a2d1626985dd0a311c9607c808f01da0834117806901120db403187251ca643d43d8870f21f201d2392c08f01da0834044836d00c643e406280751cc61c3c39287b0968704440bf444b9c1a42dc673826b01120db40318b451686393407280bb01ce310c04780c51cc643a47298617107a3f1c19e876d0eea3fc47e487a9193a0c7c33a810b006e)))) (q (q (ReplayFast.packedGroup 6 0x419443a887303320824800887c90e70094117837d06da09ac0bb887310ee0f2c7a0876d1f920c6419e83b12046425e33f865ca0cb42740258fd29b0b08bc033837d06da09ac0458063011e038c2738d8505b24194106908d9ff6409c83bd02d06313616033822f06fa023c07184e706da41dc10682191b06387c2818d871aee185c41e8fc7067a1dd43d486750d420ebc1808d84a0ef019c117837d20af023c43a4d059a0a4354823c2dd1dfa3092682c11b1a0a411c82b8ce71a11415e832808f00ce0df41b6808b20ae08cc83b86fb021a40a412591010eb941de16e8ce71b814196673905b85ba352282bc36d0116018c07184e722023f0a823c36d04d6079c2259003067a0c643bd8fab21fe342616e8cd89a0b023c08d806706fa0db4135808b00c642dc43a8d051f863fec7ee90270ffa3d0418f831907960fbc19e842f07621b9435086ad0cee3422682c2331a0a0df42798d090d5a40ce1ae83b090eb038c27382008237083410a8cca821f019c1be8225021e06747878f3704c2046c612902305ba21d407184e70b86080410c8c68a047102c219487590ea40061808c6a84030db4135808b00c63f0c7fd8fdd204e439a087c22506fa0db408781e7031e300c10087a318f6336408582dd1fcb123c81c872e831f08941be836d04d608540868b2d07de10b41e590b11fca3cea087c22506fa0db412c81a3021e300c63d90031f8a336419e82dd031d043e1b6826b00c6085408790d521fe3f9616c873907563f2419e8318821f019c045808f1f8a038c19e84e71fc901ee0098105008a004c03d8d2d021e2e3a7ddc36d04d60d0c18c877b1fba394c7a0410f821e1d1621d8d1883070db413580630306010c08487390e7e3e247e48f7d02520c6413d8f40821f0db408781e71f4e30443a29063198a347c0ce8f369f4f01247d38cc51fde3ee61808d3e9f4f0f3c1008c8703ce086c084815f0e723e242478fa19a3e1dac69f410f86da09ac0e28c110e8a33140ce8f371a3e0d0c087474586da09ac1ea821b0ce6321c82282d905f63d0468f876d06863f2418c467386da09ac0458063007a04240af87390e7e3c9c37e8f7d0e52110c15f84e70922184c24e8d36838b0db413590031f8a347c19e810f85ba0c641e790da80f701141b6826b0116018c009807b0ce616847918fa115ea2bdc5dd8b9307e2217c3a2831f021e092c3be8fc91f3e407c425908d03893e861b690631f423bf46d74fa186da418c13590432056215473181991e6e10ec6a44f23812e0db413581e703d642745c98d6700960fc418f877b1f561d9c7e68ccb214e06644188f3702960b646a483bd007e0d0c143467386da09ac04580631cc23c8c5dd83f1042e410c7d0902b063e2e0419e8b890ef61df47e48f931fba1e9480f83cb057e10847a0867305b22f54797c37f07553c8e1b690631e5e36bc17d804d1fde3c8a797c36d04d60fc442f904320560c7c083877b1fba1cdc0ce90191e6e0f2c64b8f4105b24112730c09706da09ac0f381ed1bfe2eec86183f1063e1dec7d58fcd1712088c0cb82589bff37fc651904505b242dc7878cee9bff0db413583f1063e1dec7d58fdd1f9a3c3c39bcc7b208a0b642ccd08f1e8101ee022836d04d6022c031801300f61cdc2d08dff17762de45c983f12056023c3a2831f1712092c3be8fc900d217747cf901f038a139c2bd859917a208c479780e3178e0dfc2788bd49bff37fc626843b183d37fe02280131bfe0124730807e9e47397c6774f0b86fe40126ffc36d04d60fc442f902b063e042c3bd8fdd10aa37fc731c43b1925215621d8cca8e6f01ec022826b0e6e2eec5bc885f2056042c5c48b810446065c7dd473780f601141b6826b10aa31341f8885f20560c7c083810b18061dec80c8bf310623f741e5873690ab081442a4e6186023a0272fd0b71ca70b6403f4e4d82161ccc7d5848f063a36bc17d8fee98870db413583f110be40ac18f810b0ef631ec7ee8c431fdd1cde16c8f4080f7011403d87371be32eec21d8b928e6f0db41358df10e6d37fe62188309be3079c1b6826b1f8a012419e83190ef63eac6f88d6703d2328c6fdcfd3063937c60f38fc5067a012403f8dd184d60db418c877b1fba310e16c8b45879e3d0203dc07b03ce01141b6826b0116018c42a8bbb16f20fc410b808f063e1dec7e48fab203e3f342738b89148b01a48404855808a0db4135801310aa31341f8831f0ef63eac7e68f0f180521561b6826b20063f1419e83190ef63eac7ee8f0f063a3f348478cd905ba3d0218ed0ff19dd01ee0f3804500260c7403d8b7906ba112a03dc36d04d601ec39bcc4d213a0fc4025831f0ef63eac7e68fd3180501ee0f3807a8b43085c1068d668897079c7e280ab172601440f48b80863b004c1bf80dd06da09ac045806304be17ac18e8bbb17aa2f441f8821709e63f8a18ec01306fe037412f85eb0dee0db404580631e1e0f7c03d8c4d18da31a460183f1211e291427985a110a901ee7e28049073a01fa022c0131a46374403d8b9f008a30c418e837d08961cdc08283711bfe039c01a8e4c8e6f004c0828dd10026348c03d8b9f008a30c418e844b01ce1cdc6a7820d006a017c0448c430e1e1c4438a87b10e361d7c273809d168a092a621c20d08960df4073803500be022403a8c4305b237fc1d5833d20ae) (q (ReplayFast.packedGroup 6 0x331208dc2e509160864106820b06fa0db4135808b00c6124c251811b183e360c01a80750e1e3e647f08f411f8e0c7c1e5861307de06f421b86f90dea110c6c386171e1a35da2d0c5032159128e2ea84938916086404784930946167403487350f463702251c08f0432083408d8d8300d21cd2249c20b06fa0db4825903a89170b942518673020a09ac1b6848b06320cf41be85a10e1e124c117903889270cf42498e5f07560bf433545a180ea168401d8035006e31645f98c6b05fa18241e382aa8ce7128c2eac37d06da040411290390e1e01d401a803721aa25045f9449386da022c01c83431806307c08684928b4340ec03a80351849128e2d082e506fa023c07b836d00c6022c2ea870f0f62139c395826b1fc20c6419e831f07de3e647d18f410796219433984a3200119ce1be86730859219684d8cca8e5701a411780e28ce7081c7b945d585ca40ec07b837d00ea00dc3399005011e1752339c67320060bf41038cb88ce703dc047837d0bab397c034822f10e916861be836d044a1684387903909230b7c24845a1844a03dc047837d2076124410084e701c601a42cec7a31cbd124607b82d9200a0ecc3578dc2821f01ec0878045092234b41728c11006a01d43878f991689124669687451a5a0db413582e5079e3d043b68f7d1f921c5c18c8075067a00dc7f88c86821f004c082807b008a0b94087445f984a410c64b444f9806410c63d41b9846205da087c07b008a0db4135808b00c6004c2ce844f042e16840878c4d006a01d438787111f323f8438d8f891e820c7c18c83cb037206f41a18f93013a1be46d78ca309a6110c095853108ba39ac02d84810c123a02087c2170b420db4135810f1fe2328c085803700ea1c3c3888fe11f120c7c0dc848f0f4636ba227c013008a01ec2ce836d04d6022c031845f09160c7c37083f107e62d2c626803500ea1c3c38887151f321ec438d8f890ebe3d047e384e70796113c6518f931ace07ac04e824b09a6177428e86af1d01113e845844e89170db404580630ef63f247ec8fdd203e01d47e384e7007600d4245861318b2175462f445f8026011403d859d06da117c08784911ace128c8708ca28947042c01b81e900ea1c3c3888f991f121cac7a04491811e01a41b6826b0116018c1118ff11946042c01b80750e1e3e643d886f91f8e139c221849101c639cc1bf84a31d06157c2798e7e88bf0db4135808b00c60fc422f831f03ce1dec7e490031fb23f7480f903b00ea3f1c273803b0916184c6db85d51b71113e08581ed0df2070c04e812b0bf21244297845d089d16761b6826b0ce633bc1f8845f063e079c3bd8fd9207601d466c80350b3919ce1b6909a8b3b400c601410f867a0d6c8288dae80f70114009807b021e2e3c339859d198a08bc07e837d06da09ac7dc83ab067a0c643bd8fdd1e820f2c204842c8b3b19cc2ce471989e61ab46a046fb87a6057a339c2dd1dfa347a2cec0fd06da09ac2ce820b0182087469e86fb06fa1db43ba8fc90f520c7c18c83ef067a10cc1d886e50dea1a8433b8d408b3b03f4033837d06da09ac04580630e3219cc68c83d31e821db43b88f7d1f923c9c3af8ffb0632058c125833d0b3a0eac69e82fb0466347c43a8343011e3042339c0fd00ce0df41b682250402139c071808f1822418c1e98d1f0ce60bec8228c868e3303f41be836d04d6079c38c8c1111e2089468c81ef190e012c43248f183ce1c6460880fd00ce0df41b6826b0402139c071801710cb0f4c7a08fbb0eda347c7e482fb20ed1c661b6826b1f8a0cf472083188df70f4c7a0410f820a0df408786fb05b240f45e946fb821e1c645c9820d06da1bec5c4822f00d20df44328b7903d6418c43a8b971a4e0bf45e94865841a415a38cc10f06da1bec5c4822f00d20df437f88f716f2418c5cb8865021e0db437d8b890dfe01a411788f716f2418c5cb837d20721c645e982fd07560ecc19e86ab20d219740cb88f0928308bc0cb82038406096247bc37d06da023c3d180e3172e139c16e820104322f4470f850317aa2f1c30b883d1f8e0cf43ba83b10f5221ce35086748dff08bc0f38259033e2f3a37dc37d06da09ac87f90b70e720b645e98fc906320cf4817410f86fa0db4087809711ee1bec37f906310e60b64418836d20c63bf416c8c97021600f46d3902d013521ce117837d10fa3524106887290fb019c17d88311a4e0824071894106b20ebc340865c90e708bc033837d10ea21cc0cc820910fa0c046e146ff845e025c1be836d04d6079c0f5909d00960444418819905b20bec0a58d49077a00fc1a190390ec60a1a37dc8f706da046c6c29063208e08cc37d8cd90ed6341a37dcefd021a0db40458d491b8243fc37d90291f461bfa823c8f706da3614831904705b2019c832908d802e01fa832c11b06fa0db4135808b00c6038c273908ca08f3bf472fd0b719b1361604b81eb213a332c0258e5e91ef0df41b6822511ee0674787826103ce408c8318d8505b210441d54d859e6e019c1be8d8501c6139c2e18201043237026c2c0171f3523de1be836d04d6361416c904507560cf418c877b204e3eac39088f7200343fc63d4d85844a0df41b690390e323414831818f19b20bec82283ab18f60cf48694d0583ce07b412c81a32175043e0878d051b0a411c0878d85183e0834117806706fa) (ReplayFast.packedGroup 6 0x31ec4c58efd19b1071e1be826b017602dc05c80e5011e071c57a8af71702042c1208311165a0fcc22790b7171201a411780c50e6a213c5ea8bd1178e185c7e3876d0eea3e543de87a9038619ec2d1857d092a113476d444f85b20b745cb903117a5112e05d80b901ca1dec4158319067a0ec435086ad0efd09061be82250f462e5c16e9039216e1cbc5c486ff021d071e07280491ca6039405c81c7011e0df41358241045e1cac22580c5109e166419e8319107a1dec3be8fdd1f3e3d041e5842d07de3c5c227459980920df4057850b0761113e65d8617195d112e1be8c9319ce042c6a4804300fa0cf42258fe484830124072807f060219aa0e3c20510c9046e180807e80f700cc022807b0236071c227894104822de40748b92889f071c08d807b008a00cc6f8805101ca090472990b71fa633ba120c26b017203941f8902b063e1dec7ee8b4505b220c442a41c7823601ec0098045006602e412081c70222088c0cb8fbd1f25090605c904506023a0482282d9023209ac1f8902b063e1dec7ee87371e820f2c7c9411b80f60464022803301720394009844f1e46046c1208c1e8237004c0228033017201ec0f3900302362e5c16e8672823709ac05c80e50232113c225833d06321dec7d580511bf609ac18c877b1fba04642278f2303ce046c6e888308237046c2cc444f83ce39846ff8b79038e1d1c339407b808a09ac01980b501720394009807b0e7a113c4c68b211946042c77e8daf05ba01241358063008601f4247833d0e5e02bc7cc86f909c63f1c2218e6b0c263bac2228e72964309ac42f810b1cc5263643a810b10be250662680e91acd21d664980e917e5113e022826b002600cc07280b900f61cf443a844f033a3cdc49c88f10216217c16e8dae927323dc6518c4d131636ba47bc26b0ba9113e2278cef216e0b74740876b1b5d21d613580491886328c726877b21920c6239ecbbb0e7a2e02227c26b2056113a03dc1e700f621d484e900311e207a482d48f185ba325a43ac07b05b2079c1358e6102361d1c5bc8c4d1fde0b74026845e8e8f0b64801874705ba2e5a3a3c0491fdd046e13581c7023609ac8018fc5067a0c643bd8fab063a3f34684411b989a046c60141c784d62eec5c4811b87e23f347fe831e80f7079c339811b1cc201ec17d804d20063fbc86a411b84d617540e3407b8ce6079c730807b1e1e046a339c26b177617561f883cf0917436c18f411b9cbe046c86a80431f8a0d6e19e807c86232e040f48b92838f328c0f48d6682372eec5c480c387aa42c203dcdff170100ce0228013071e01ec59d8b390186046c1728311006630e401a80750e221c6c04d81c704ea3b4a0e3c07b00260114061811b05ca00cc61c803500ea0c44388871b01360cf4037810506fa1d1a019c1c71936081c0194311838e326c1728d2503ce00cc61c803503d601d46a9870f0202089412c8fa3032e23da019c2e51a4a03dc0198310838f0b9420a8d25071e042c01b80750e1e1c44845871b1f12122c087812902560f041ad8c3901360d1c3c087970fd60fd40e081c7043214942c1435b9a4a0b9401b80750e223e24245810f1b3a1c3c7d190ff19c608bc7ec837d0112018c04780f720060d6c3d1872b1aa6139c1068fc306ea0ec481186891c61122e172803700ea1c443b281e703da30e407b8033200602ac6ce833d04ce3fa208dc0c300f6349459c804500260e3c70a8373042e0b941e7909b0236338c6ce8e2f05fa122c1b982e5079e046c6ce821716720e3c085803700ea1c3c388908b1f321c6c15c82650baa30e40f686728bab0b9401b80750e223e24085803306b6400c15481e7077a04a2245cc9b091630e401a80750e1e1c448458f990e360ae400785d50ce7026c76a81c28bab07ac6a990171f25122e1b982e5079e046c6ce835b1fe2175208dc26720763e2c15c40c380f601140098bab0236122c1be8bab01fa34940618c390ce60eac43a88f091ef43fc67148f18822250a43ac1ed03d6326c8228d528e4f141424e40c38e4e030c5d5486586ba3f12393cbab0ce70c04717411b802601ec5d580450236122e16e81bc823701ec70a8013175603f469280450236122c3398d9d05f63832339c3cf042e0dcc07e80670112018c13382b90ee23df47938ffb1f9a139c671843b1aa606741118726891701ec61c8e15008a004c1e78d2501ba03841bf8e310916367425185d58876354a251c04d05f63fbc1ef865d1319122e10b83730112018c133803f05721db43b88f7d1e4e3fec7e684f309e2338c7168e250abe43943bc81990886326c08586fc82372eac70a80fd1a4a046c24589391b39122e04783cf042e0dcc033808900c6099c15c843b0ee23df46a98f271ff63f34273908119c5046e5d5811b037b3bf46ce411b86fe38c407080dd175601241e7821706e603f4044806304ce0ae43b687711efa3e247938ffb1f9a13cc2788ce31c5a38942af90e500fe06740cc839d1936112c087c10b091d01ee022801300f6043c08d81bd18220b942454493820a40f2245c03516462c8420a836d04d601d43878f991fc23d0418f83bb21e60fda0dec2e5023606f4245870f207601d468f80372006081c643448b84160df41b69038837b03dc047837d037a1c3c81d8d1f200a0bf469f41bd86da022c0318f990f623d0427383d30e56))) (q (ReplayFast.packedGroup 6 0xdb449c88f1014231345a68dae814309ac16e845e80f70b6483b4045806601145cf807b032a353a03dc033030201145cf818d19ba004c0c98c990446040410140458066060400980fd00f601146a780e9217a30c2022c0130066060402280a119310116009803303023cdc6c9826901fa348c0228c312086378c11290ae80f7004c019818101fa3d0c03d410f881e053205cc08b06de0fc47f140a181fa3d0a03dc0130066060479b8d931932010c6918269008a30c41a181ed01361c743b383c307da0a1a022c1810e4900ce00980450066039405c807b01422eac07680e71aa630e40c28d251f82043c1be8e2f0d5e40ca087c2df04ce326c70a812919c6088c1e782b90eda3e2408781e721660962094c3d51f9a3e4415c40a180f600cc05a80b70172011400980a11aa604a407481c7187104a66a98d2516722cec0318c9b1dfa042c0f48d9d04ce010c087872f21163e6437c8f17038614bc16e826705720aec2fc83bb079e437c1fa40a19e520114019807b014230e40e28d25016e02e40098c9b03da04a41be8225037a042c133810f0e5e422c7cc81c121220ae20e2c2dd1f0504a603d8d25014230e464d81ed007a00cc05c80e5008a004c0948ce30446067413085ed1c5504a670a810b07aa3f3439c873f1f123df409482b9077a09941338d9d05f601341ac82a881433ca40098045006601ec0508d250172326c1208ce71b3a010c1e1820504ce3c3c7e28ce3067a071487f40a185ba02846ce42419c2a0f3c64d824103ce0c746ce8267021e0ae47cc872e863b0bec78584a284833c3c8018fc519c6367419e8fcd04ce010c1e181c5850e1da439f40a1840a400a03dc033016e0394022801300f603b407380a11a3230440e28185190d0716172808f038a0df4112884f1a6e129469f8d331a761abc27185ed0a2d071669681c5198a08141118259033e34ea0e2c3d502123d047c8815e814300cc03d80e701da02ec05b80b901ca011400980a1183e07141208c4d06fa0b9411290d502223e4c0cb81790796096413085471e82408c2ee85eb0ee21b9463487fb0b61090613583f1063e1dec7d58fdd1f9a300c7c983cb05ca3d020e2c18f189a0df40e282d9092631aa0e2cbf30216063c626822506fa09ac81c872f21aa07140f38b2d091e0fbc612842d07963d043b68fc906320cf41d582fd18d507161128259033e319a0c7c2e511ed0286019807b01da03940228013011e028402882e5031e0df40c290d1045e03144278d8708ba35da0c7c0a1006601ec076804504d602e40c785d51acd063e1358ff1067a0c643bd8fab1fba3d041e58f93211e0c72050c03300f6011400980a105ca0df404780ed04d602d405c80e500c6063c649810b006e434411780c5109e361c6bb86171f8e20f43b6833d0dfa11146b8805520cd063e1be826b016e02e40728225031e042c0e2824103ce2cb42ce83ef06b70f6c2164241a00642d412c41c586fa089405c9039006e042c397806f038a079c24741c5844a0df404780b901ca096412f85ed03621cac284835b0161063e112837d011e213c85b8caf18f6031465d84a50c2e32ac41e80551f650286019807b01da011413580b5016e02e403180130142359c64983f1021600dc18f8b2d0ef6079c7ee87012006110c6a482df1f8e121c30980c31aed028603d804505ca00cc03d80b50172039402280a111ee08141118259033e39f20c1c26b0baa328a050c0a1021600dc0c190b719dd060e135806307e20c7c3bd8fab1fba1c047e68fc70886121c3098cfd018713dc24e40a19946030c63d407b806602dc05c8045002601ec5c780a11a5a0df40c18c1101d234640e2818f1e52321a0e2c2d9092634fa0c7c98b031e347c1e982fb009a3fbc6624183838e028469680490172321c0e2844d1a3202846968ce71a3e321c021808f06fa02e4072807d067a3f142cc81e70e5633141e98182838b339c68f804305ba1cea050c1c5014230440748d190346411479b8d1f068637420e2c0b70172321c0508c1101d234641e7818f05ba3e820c7c98b1e82347c3b882fb009a3c9c7f78cc50212057a050c7451f4e071203dc033008a004c03d837d0142113c0c783f30142113c0c780e516f203a45c9822506fa09ac85b8b891f26065c1e582591e82408c7ee86e50895063e0c782d9208a09020c7c04b01ca15f47e9818e8afb039411281a30405113e050837d01ca071c2278051011e0df407290b7171208bc062884f17aa2f1c22ec61721c620f2226c0e51ca5071e1ae87f481430df413580b70172071c0508b8121862de408580e9165a2e4c1f78225085a10cc1e586e508963f747a083f385b2124c5e940a186fa09ac05a80b70172039403180a1213a21d40858b2d0dc20fcc120818f045e21f418880e9161e3094021810f0e5e422c7cc86f903863f1c29785f91db50c4660f898b1a91090612080e905ba1c4a120c2dd1fed063e86a80e921a102861be826b017602e40728225014206747878f3720461b94208840b1df20eac21686a105b20f2c7a0876d0eea3f243d483190cee063c63683431b89063e33f868910ee1caa050c37d04d602d405c80e500c6090416c83ab067a0c643bd90270e663eac390900102160c440f6803d031e04ac38080a108ba10c467b4311a1fe300a120c2250172039486a8d05031e) (q (ReplayFast.packedGroup 6 0x321e40488670dd50f3618a83cc98f73b142cb8c6d8fda200c2f04c6984da0bcc1684c679056104405647b589d2112424a87b5096d317e2f485d88a3b041428e4c5989da112430b8494989b04345964c439ac607ac6954c2586e6087c7e14c1f8202304611280e29807040411380e297ab14142504bd18d5e13dc28d4bcf86f20d3c5e3c26f06652ed65e38bb505ca376a5e3c2e105da2e8a5ddc4651e392e3e0348b8e975717cc3024b978fb620925c9cfff0b092e3e036856497130d0404d9007202118c631882d697030df42164b79a036026a5a6c80710ad2d2e049838301c52cee32d8f32967304240868be0965b01847d44b2386ca09a419f8318964303840678b0f85a22bde00d807e95eb08a408a817e8a07140c250448389fa120a4c6c22b08060e0c216498b88063b6222ec09909b611740fa43b58fe621b433386e8875b0ed406683ac92830c543338e1a92733b3437449038be2180a47dc5230a6d23de30d88f19032203242fc52310bd21f62cf88778dda21d62f08865900e21b242fc6ed0a6e1f6c4344155822607720a7c1550032053a42ac6670dd51d3e3a78802909f0e14763484d8d8e2122241c455093911e623c801d090520c6424870b0d4d20ae07c80ae8feb114c23d47b38b3617823d3c7d9101e180435f85348f1310641fc477f8d5219623bec4710a851dee3e788028ca7212c41086528ed30a7c1e4475b8b2a1ba21a5ced106951d2642488270ca91d1e26085908e8b11c4307473d8b2a163239dc5370e6f1f7c42b47338cce194a395c7db0f351c96260858a8e431d5442b47198b3e1c4e40185de8e03116429f46ff83a6163233bc75703e919ce1c184328cd7116430045d5828a150a1d3c39f074d171e34580e28b3b209c42445998f2e1d322bec3290cb514be31e860c8947212c1dc879707f512461378334891f09140f941c7838e423c1e98de2891713e428a80e2890f14942c3445f8706100c7fa445d8fa61d4a227c0630f761edc7be8fc300160aea226c08d09da1ec2225c0190551108630d83f3903e1eca1cdc05501590d6e1f8842086230d6c10a831086b70d6c661821d1a610d6e10d8217043e331a18ec10310990c4610c821719e50b7e113810320dd0a1e030854910a21ee40b2424183de026a102cc6d0c2e317a101c049015908061bf86ad09f61a620e3d08f19dd063e2e3858a830b08a408a81dc83070bf4817412987a2057a08dc09b0eb6092a05ec0fd009e046a050c60908f901c62da858a808b044c11081f903b9010e2c581e080670cfc134839a8027004c0198043008a2eac03881951aa501ee070851a80e301145d58181031a38ac671822302021e22022c18101fa01146a981911e86326a022cf29030203f464d81871c5601146714043806601ec038804280fb0db413583f107aa122a022c5ed04460982021c07b01ca00cc0c08043008a2e3c68c80e9217a3042022c04300f6011401981810026028405e8b9300fa062c5c48111201902f603d80e5006606047a140a186da06041028f3701ca06040418f9b05b2012443a818501d20c42021c04301423ca45c740a18252010e022836d0066060400980a1171e321c79b8042814301ec07280450066060400981c7017a088c0c781c706da060403e8f37030624e40508e7c830702f41b6826b03023c0c78782d903ce060a0e3c1810bda071c1128260838f0db40c0807d1e6e3c14024808305b224e2094c07b01ca0114019818104063ca403e40bd996a061c681407b806602f403d8129032a3462094c07b017a011401981290066011405e807b032a071c6b3412986da0b940ca90ea80f70114019818100260404094807b04c217b469d407b8202037406f82250446089c6968cc51a7a01ec69d8719212901ee1b6826b00c6022c10d83d51ff63df4813807b1e8104a60098101017a011401981810252080411282610bda063447d8d028403004c0198045017a090411181c704010906080818104c217b40e38e7c840708941014201831a33ba0e3c2e5038d063e1be825908160d6a094c10106da0604094837d044a096413081e72046063c481906308220eac0c98c9705fa32e20c7c18f06fa023c39584e70b86080410c8193196d08061be84910401063e0c6819318f504a61b6818f0326328a05ec04506da09ac031808b006606040098129017a2e3c5c9820d040a041403e818b06fa2f3c5c48111045e40940bb817917a20f2c2ad8bc709de407c7fd8fc91efa0c647a08853067a0b645ea86ad075d08165c98191170102f600980fd008a00cc0c08f430179071e1b688f6817b02f468c8191190d02f60c08f3701fa0db405e909d030a418c64b81911a9106165f98191183d04a602280330302004c08081291e522e3c0c28202837b0df41d8418586da09ac031808b04160894111822717762e245e883f1021a0f543a487a682530404135818102522e3c0c281e70e7a089413085ed179d06160808181030a01f2094c36d03023cdc0948c871a3e06f40f39063182201247828d3a837b061c6628d3b0bda3c1a094c1811e6e06f40f3812906fa0894811840b038b1b44216412986da09ac0c0812900923c0c78282d90307060c085885f1cf906f679b810104b2089485e812880fb0db41f686728087347c02182dd00fa262c19e90c71821061611282588253) (ReplayFast.packedGroup 6 0x43361f08a4aa1970f8452950c9904e431e43586ea854b11d4152860ea1871b244fd50c18cd21baa85fc22101c506b60d68b8312551d2636e8748a17b09145a650bb8f2e200285ac465175542ce3639098a15f09140f850ab870a1ac23a7c2450bca1d3c0f850a984e20e0419d50a7824a091464a50a18226054a84ec3df0db1426e110825ea1331b742f9874889471b8425146778d92049433b4fdb86061902329c6dd0ca5286636d86dd143139ae0768fda81370da404d40a180b6028208dc0e9023502e610b80b89a5b0b947354c239a5a308a6e1c4631b8530960318c24850f0874143435b86de0d6a820c36720813d0e07f8f429fc300fc7f04fb99f723a9a729c2191ca52f460828bd0983f0df460f4c5f844e317a0c1c1050305090601e82408253086c094431786de0c5a42ec4ed10b9216e274885a90b3087c42c485386e2214a428c06510a1406e0d4901aa01b08b48064e4184463902318c3890c61424620e8f50a11f08cc8654c6781f2319a18ec22706393fce1c18ff2a1170124850477387021dca844c63b09394206265907788a6150a796c19f1e5941a635f8586a0cf141c1c280e2a0cb1b2c3708848a0c73b441a4505b84fa240a82bc37b05a9414e07a90cc85a709b41694f7185de3dc2828c17d168606d2825c0f90161411e13382dd057138c61358e30a07b17242c6503980ae054a665c4691755328e6658d2e9827304c6518d1a970731dc5c58187170540ce5538469151d2de601a8b78a063181c6c186a4a05f099c1b982b8840703cc1014947809604440cc814c928b25144a48469128d40b613782aca05708b40aa502988a21de2813c6230e4d3b961388ee4a0470dcc1e78f8496f3039c5bc8074a03703ec0415017832a03b403a41c5838a10ca806c4ff0b12175a803c4bf0cb11a5e13682d68d2b1a54070869691ef17c4481866911ed31f65c1818d18f9397e0278f9a8ecf0edc76d471d8c2e397a144c71d0ece0a22802c5250a6940063ec8fff900617927d0c2671f413ff63b682b8969b2d342f24ff78cfa18d27fac4ef16593fce1fe8ec69fe3083c0788b2c8f731ee424a4c1383de07a46094fef843a3fa62a48160813b00f4074809c9fcb0364064835107613f8e1ea88449fb706247ed80749fc30d1404f4fd38b561ffc3a04fcb862a3b227e3c6690c313f0620e86ea9f7b09142f24fbb81de0b8c1b387b1165a1c3c00180749f73129474e4fb384d63e727d4c36d1f8d3e9e1878ec89f430b6c7394c97992e18627c6c24511053e2e30786469f131f1c3b64f838be2180268bc37320a531365f1820f17bd303e01a8f74813b07bc04e4b8d971a345c0f68c1c971b07bc0f48c0e96ff1b0c2a54b7d898219625bac21518992dce5b98b7f16e207ac5be4b7396e62dd40f68b8c96e707bc0f48b729ee70a04303409d813a3fcc0954f378be23c0a131c5231ec104ee0d981b10276098a791c2451af12dee0c58b7a970b2e140c38b7e98ef06540c9818d18ed3c5e15f8f9102c93aae7028eab0c2e3afa786cf511e173f2c4364f078f5e21ba157c2af1e0b10341564f03a1523d8276acf610bbe1f8c4004e7f80360b3a739c3671f3939ae0c690989cc70cec20483349cc3099c72fc37505752e2602780808e973c7c24e471f81be033c0cf82608383114c264409b87e20d0404d81c10006003c5c4409b8e963e7c813871f062e001404d4e538afe07225c4c3651711393610a810d02c939060cb81789c630db415f4e2f80b211f2716c4b9031d38961f683eb1311387e23b80570c1d38560fe81549c1b2124413864e8f3f1e7c3f985848fe3209c3f84dff80d60b4401380e29bf711946f8c5f30c01378e23186009bbb17ac2f6858d008a15026e8c22516951e9e23287a68a671afc2998604909f197c42786589b8b13042724dc38be2180426a8dc18faa20523fac60d0c16016c3fa4db98646196a6dbc0991b5f21243e984da9b4f00c42a08135026609626d1c59b0b0536763328d938bee193a6c8c0192111361e2b685409b0b01540594d83902220e26bbc64d1bb935c61e88d909acf11642724d538d920eec20f8cd8919b17c43638eda918f0254048858e917f233445f859f118d23362cb85a31199353e76686ea9a930254049865e9a83210469fc7df0a6934f62568ec49a77198c3754d378cfa1ac2699c5670a8119de33b86e29a5b0d0c19f8c3e9847308c1a08da29a4f17cc3014d25812a02442dc858e9a4712b43274d1f895a160a68cc5250a6d344e2f98315095a1952683c7950fc1338e2b48540998700d403a4b1d9a0e330c455802501a205fc069842d114a22141dd809501222c743d083f7037616444624b1d90de338c46281bb1639338e04a809119c6164c46f8d098b2a3d4258ec091163a1b843714d079156105c4524d0590921c2c3514cfd904e1e7267bc84919e7204c3004cef8b3a1942673c83b1091338e04a80910b92164a66ec0950126425a66cc6e1079932ae0478091181732ac6054ccb994a07b46274cab995632340f68c189817302c6894cc78b361612662c09501221642661c40f197722941f0889c99731c2c4244cb78a4a1cea65ac7370a6932be36f88089903203c40486b90c05302e64081ef181532ae0f481eb17d9328e0f68c2099370e0413882d099333e340af4c978d7e152a649c6db0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x11948ba49bd88121e4c52489bd024a1b743648793231e1b743648cb7158d281e36e86c915a63b745634a038dba463a4dec6dd0d92463c36e86c90f2612ac4de840910961fac5248a03142243a42878a069493460427a84d0937b1b7436484ab099e10248c089bc947745c440a4a398dba332a519c59f0dd11e4e3c986d113e2198c5248cb50d9e28ec36686d107c212ac51c8a330bee12343278825103a186284cc1d90b1932d64fd8a498f2632d45248a16996b32d420586d122ae27c433184ab024a1b74364884710921f6c413864f0d7e14da65ac6cd13e2198c25586dd0d922124413864f0bee2852524c6d121951c1e1db8706945f0a046934a2d9c1a43324f8c6f707fe16323e8c6dd0fa125162fb866f21b51e4e3c989f1128a02548b384bd095628bc3658ab50db62ab44588849104e468c553863722d2182c23a8031052628b2517c94513f528b61f4899e93e310244a289fb13e22ab250cc6cb2355284e4038a18937f167c7bb49459426251420589bf13021b6c36484ab12fa215c42487df104e468c4bd86370c1611641f08f3f12ba1b5c4b34a198b3e177a509c9bf081625524dfc7930a1e28643c989450d9228b44df86db09562b5c42488272346284c56a49bf824a0f8412289bf1ebe294c36b8abe945b2b74122812515e226fe36486dd137d286650e8a09048a285c50c86c9095621242f188270b3e468c4ff86d31429284e31b84dd0c15283636b856e93e7037412c49518d9232d24a2c94512a22716205897c92a325142048951081625544a582810dba1b244248813216925462058978928b1e4c4a289510a1e04943648af115ae1b6c12289bf8dc61d5c8b581f092b71b6c3714957a22a0f124a8c6dd128a1b248c790cd12a21b748c8495388ca14e24a8c6dd0d9212ac424882715ce468c36a8ade928b251450b494d87520e84071494594321f468c88a0e8f2710244a291a50f261f44368915a8fa310248d289fb0f27251420586d10f261f444a683e112b52536368840b12f246541f089568fa31b24205894d12a6469c4a84793928a1b4420487d1137e1e4a4e1c4d91b8218123c9c1250956270c4f983e1138a02643c949f387c228ba4e1c3e1149126fe20489450fa21b4425586dd0d92215c3ea89bf232a45ba4dfc9bf138602648cb49c387c2270a4dfc3e114591f4636684ab213227cc4df8a0d142611a404c85f109b2464c3e8509993ea46545074945928a2ab420491a5128a102484c518d80a602ca84cc9fb13e31b2c4ea91ab154125268c68846928b102c4f8897d08124694204840b13e2251436e84ab12c6332c4bc49458d9225244a291a0999711a43648857108e42643ea881109b20d0c66549f18812469420489f12336049436484ab13ca2a4404c879315c61b6c8cc47938d920a04234879309b20f143e986bd1091466e36484ab143227cc8cd89be93e310248d289f0a35b212441391a2a35309d48b449f193e210248d486dd235a02648b58676a35b1b2454591ab850245228d4c9cf232a27828d3c469234127c620489f1234b45948c0c02f003a46028d1c5f70cde193a8d0c5f30dba33da4f8c4090dba27c42f986dd0d92211c40889f5233f11a4300519d820a0eaa4f8c6c9095626f64f889bd233702648ccc8570faa465e23084d8a32b11a42f986dd0d9233da8c9c8110c014646364918f908e20446fd518d9022378a8c5c8111995462628080e2a30f1b8c04c875703ed461604c885723071f5426c518188a6183c305863d055145fe23d860ea2fb456c4fd5175a2ea0f128bdd15712a945e61f08a46a2ef453c4aa51758d8614e28b9c0f9015945c63ef853aa2df0f84518516d87d2266a8b5c1b70b1945a631b860ca2cf076c2c6516589ea132a3c9c7930f2a1f7c37186bb0a713d7e2cf8f5ea2c71cdc29d516188d23cfa8afc59f0bc5457650790b3142d456e1f08a3ca2b30fa44d5515787c225728aac3e11485454e4c483e513d945462958edaa29f0fa44a1514d92aa28148a5c2450b36178a8a4c6dd0be6451e78d86029c1b1b742f98e0ca28b137429f514383420c0a493c245047a249a8a0c63f060944fe04a853f0a82114c09a8030a27b168c2c1513b8b2e178a89cc811175544de2d18f76a26b08fc5a65077812a00c40a59076a2670fac4975131826641fa842c0950a7e150422990848bab11cc2ea512f8226052a896c6c7141d44ae02285eea253438444c4f4b9e960fea893c22b08651c4e3f68712a24b0fa44dc512387d624da88dc023223544861f58932a23f14ec29a83c30a654476305860f05361912126c24d01c5446e06d84d0a0d30b7430d47498fbe205232ac7490d661ad432a87f10b0d1d2642587490fd641a288cc4530c15445e114811503bd44563618536a227116430751118be21d9a887c24503ed443639081f6a21717c467b51098e6e14e276ecedd21d1440641190f9906e1a8a87ac5f70e913ab62d18eaca1d719a43744aaba1d62aaa876c10507653ab62468eaca1d719a45514aa58cce19bc55250e98a4a368a7a4c525090e3d2429a50e780b611fa872d0e515ad28ee1f08a3aa1cb166c56550e387d226da828d051036543861f088a0930f261c2204aa98cca2aa286dc48d0c31435641788250ca9434e20c8a6e90ef167c20c824510ed43462328f3ea0030494122900111f5) (q (ReplayFast.packedGroup 6 0x48ce2f98650a4631e1c40b522f88ca279a87cc7a721f148b62fb86650c370adc30d4487890e48ae3f8864ea317462c42352298fc6212a913c6c72291489606785d8a4471b7442b47ad8e161eb2910c0df0a31487e2468ea68a3b147408280e1076148762e986f6a42348442ef47138e26160a266c4ff0999486e2f1921988763dda673c39719cd485e3f585849eb711847ad9004a42b1f6c80252138b3e43aa908c807107d483e2308950a41b199c7e0520b895a3672904c3970d49481e40c8834a40b1b6c36e8af0a40713fc265520188c23cfa8ffc6dd101147f62ca85dea3f710ec2f151f984de44f28fbc525095a47d6230853509aa47ce3e987dca3e311844f351ef895a3d228f6c01b005e11ea8f5c04f060d2a1e36e8a86998f149466351e98c7a0a8430851e78526183a8f2cf931de1452e1f0914aa3c70fa447951e189fe17628efc0c701aa147a8eec52312a1476e01082730656038a8ecc49b0c69475e0bc83dea3ab3bec2cb8712a3a717dc3328650a3a323f41f389eca34f14fc8d38542a39f15dc29f51cd95ea06aa8e5c0cf0ba546d61f083eb1209456e36f86dd1595452e1f4898ea27b0de419a511181c2174a83bc453099514863348520960312b44a74ad98b461ba2566c52b22792a1e36d86df1599279e36f8a0693bb026458049c5891a3f1a4b8c6db1b6d24e622984ce8fdf19a42cf89388e9f152c3f387ee8cd7014405544d989b2279c3358a170e9e19ac26c86cb12e21b3436886cf157e2b2c5708ae914a614ac36f911092e319ac26c840b15e21b2c36d8acb12fa452c56b4793848a17823a7d15b09b31e4c26c858d22ce1bfc287907689b319ac50b87930dfe19ac3a784d90da2271420486cd0b1a06dc5708a9112fa2b5c4f28ae914a60a048d785f1076e27c43a844d988121e4c33586ff0b1a06dc3a786cb095613645488af112fa279436d91b489b32b64543897113ba1b6c26c51c985023c723a7c7930b1a19ac37f84dd0a8604640db8ad70e9e25f28e2c3a10605438e8718a1693870dec358466b9386279c335511b8bee2b7a524c3eb124519ae4e189bd13861b74255866b140a282488d8409149244b442587eb1d8a453636789fea23710243358a0913861b742058a1d149244b48a6466b938619ac2048a4909561b4486686cb1c1a198c27a911a8cd7102c33551a7827a15da335c7931386471436586dd10961fac42388111012200c2f991a70cd612ac29f854322aa45e476284f509a200b400e814b0ad2177c2cd8ac2a34f1b2c36e884b0fd6212441384ab0daa1b5c8d390bd12d63b144b351c5881247128e3c5a30b362ae28e2c6cb13861b745248ac715ce2b4c8a58978a3871b4c2bb51c1883a3dda8dfc2450bc546f631e860a93e31e4440883c5236218124e1c9c313e227128d7c099091d27c64e187930b1a06dc37f84ab08e2150c8ae8119235e255450a85f70a1e28248578753104e468c32789f1143946be3c989c30d9611c48ae86ff0dba12ac8d7897b0bee212c41091a30c9e27c44c051af88e2150c28786cb023216340db86dd095646bc8ddc721215d46be365915d0dba16748d751b98c7a18428d7cad50bee193c8d389f18cc627c28b8c2930c19457631b860a9b270f0c1a649c38f261bfc20491670b1a45743658d93138645c428791af1432277a4e1cd930f261bfc20491670b1a457436586dd1386258c4a58281108e20442318baa93871e4c37f91670b1a41dc6c985f30812457425591af13be2a24140809908c6270a8dbc3e1138d364e3c986ff0812459c2c6915d0d961b7425589e1236e143c37f89790d9616340db86dd15a6215c42582450eaa20848578119023e15048d585e30b3e2b9c36689f115be198c6c951b792f206dc83b8a8b236a2b4a8aec1b70dba12ac89689c1236e143c4aa8a0f225a1b74504884710ae457412288110eaa07c40f981190686150c22c8baaa36f25540db907713ea28248dac09910ae1d5424751b38a7e1504717c4531c5d136642b80990eaa1f5426c507789ea132c0178023003a41dc2b6908489b313640fa91b188b204642a151af8dba1b2c85e51ab925e15a455d51a795ba468c56a519b904a207430d519980b61f4602b85428f271f443c98aaca32f10746494a2f8cde43248d147938f26456c5174f7b88124602517d1971ef61b2c36e87d1109210244098a2f13a9465e3e88aa09ef71f444fd494fa3463dec76e47d18f26456c3c9894f0d9a1b443e88a170d922b845748a53159617c436f85250ecd46562328dfb1a7f34fc40a51938a4a28b62918ab68fa31f443c9915a938b10248d247d18fa21e4c4a789c50a161b4436484ab2236198c516511ba236025437b84290856144c07149c58f2626f627a84cc929f253c4de89c4a32311a44a8518f88ca14d24a7c793129e279e27a89e6a2eb11944a85171929646ac4bc494f8f26253c8adc40914913b7633786e8940f14944a8494f881226f43c984ab22b6253c76e8a06a1d30f0476d4edd8dba1b2442587eb21d2102c4b94a0789561b244ed91ab140d253e50286dd1dba102c4a7515b8816260276ec6c91db944561f489a6937b1e4c2048a49137932d64238791102228461e286c10c05279e28784cc937b26f43c98409142e04944f386db0d9232dc56549e78d922b3457189e70dbe0a0442387910fb6) (ReplayFast.packedGroup 6 0x215c7b4c8070bbe167c36b8a6308324b0a6d4d28122964a3402a92fd25d6102c95184ab0dae15bc6d48f6907d20e4c4fa84611c9d3da64d1899b0a4647d26d4c6db08b23da497d8f5b184e106476c8da88f130c543c4413984aa102c09c4d9783fa164209ccd9725be1fd499a86a902724caa6cbc40b1b2e4cd493c4347862a0d1a99bc5b50b194cd62f7858904114cce3bf9152a66312b4517532f827a361a996c48d15854cae810865a94f31b8436e8a7894d71b7c3708a6aa65311bc2a153278cfa196a992d181099d4bee4f78a590d96402a954c77326454a8e96f92789c130f944e34d9f93aa276c29292a89b2f49e461ac60f00b2367a611cc231c1230d41a28d969c1f025497d4da99b62390c1a28c4e9b3f4a8c8bf4c3ba34a162a613cc271c1e31141a18da8984f309c19f83451875309e61383411b3d0eae06380d307554c8e31a86d30edd4c860e8858ca63f0de419b51d98da6476298ed18109954c1e0709306a6370de41bf865aa63345a433e8bcf0cb54c5e3fa8658a5fb102c20792fd24f218348c086ab22fe196c00d931586f20cca984c31507e94bd698192f4a5134a24984522181964882989d29d254a1ac297ad30125ea49e2988c22902f1454e3069153261f016c3054d378c6e34da80ec0dd20393da602d8f6908f54c3695c930b86fa0eaa797d2a51e5d4c2655a89e715a14c1e06783aaa60b09bc19c5303a5be4bd4980c68109ea196263ecc7d0326061c5c552ff845204540bb52fd979e4b7c32d86ab0fe9112e015844aa5f7114c01852f988a64abe27a84c8a547114c3075279a4f2196293dd2a3156949e69578f5b803600bc8bf43cd8db6430c7ad92792542281453483cd159549e697c859b24f6107c93c52f994d2107c52152f781c20cca97ad18109914a269448a94a5472bc454a91f715a14a862cd8f7684a7094c52f4f5b939e276c4ea92a11eb50c6695989c0840f193418c4055a54601541038542a5e704f42a152f1835615da1e6c3b9079947c65448a9b23e22b12951c0550c1e4a8c208805325d149660659258a5df198c32d52ed936a0fa450a52eb930a0fa44e04a2394463dda861c6cb2185288e95d8419145a288c4a852e98a1e20aa951c40f00aa422c8a5860f040e1e8c95151e1a3c21642961ca6313b24b0c4ff52e78d9214dc3ef9222a5cb0e2c34f4e27891a389a958d2b113d54b8e2a48b74a5c329f420b8a56a5bf196432f826f255d4b762638658a5b73624742843d1cc94b5e0e892d725b3480c2c84a2da4aa28b296bc58b0b1a132c0e88f1ea5ab49545168a98a5a707342c652d18cfa196294ed29d0d614b3e52b8af1152a2b4425681c6a59b29b42cf8a62a5971b2495b52a3941a4a8a964c8210ca126464c88417133140fe20e903ea58f0ce4962d2af0cb14b0e1dc8cd8a5831f0443452bf93fe4af61f489a29403280455a52bb8832297a95cc0cd019610ca95bc4191925280690291dd158527f64fe8f3f14014ad63649162a3af1b5c8eb52b393de0c5450b52b195e20c5453e405588220152957c65f0d060cca8a9c65f20421832836c06b01b2454a02ac05520d94ab611881b2a55716442ed52a993ca278c4e589c113aa17dc1dc86cb1a814a9e0b581aaa54b0334067869ea54706d471252a193be166c4ed529f9d7a3a1c3738eb8a53b13ec28c529b89f2146294cc38905a14a5e2e88591039a4a5627c85d89f77018c7dd529394ee19bc5395159a2b22822948c59f156d4a3e0b483dea51b28741f489baa51714ac2d18f6094431bac51086e8826b00c409a854094474a2c52f4a219f821064511859b14414a2e2308a58a513118455a528787c228aa942c17107bd128e36584a2a4fb3b2452f526994d23b2452151e39f8249f43754e459f360c0a492ca050b4627fa48fc4390876357248cc41907e9243620b890c922f245c48f85a31231247649285971239357e6af8439087e35aa6afce450876357a712d2691c4a478a941d28307ca0f9c4795283920a0fb44c7523fa47e28f2940c99f07d227ea93fc41d24fb1064515527b94be29a452c8f5b14d929965328f3f14c149e65218a31147a3d6c5234253a00a29a2126c253049949de1128432a4eb0794104527384c20822389c59b0e2502e613580b8a4e31064860515380d2035c21983dea297452c8a9526f94360e644c4526b947a2ad420e926aa4db014c057526b95322ad45c98a96a4d3389447e52678c7e0c1a932c9e305022852891d1231439498e140827f13094986228849ea4bf17cc327525d8616402418250db8cca436a92dc3eb13f5485e90b884aa46348c41a65259819e176a92bcf8712054956292852b152d452633291489d9f144428480e28fe31fc47675253897a00c2928c3eb1255493e2358542a49b016c23e802f05593fe67fc854ca4971b0c2c251d18232492a8dad1b523a1492e22c854494932924502524985220a740185247943a49161f08a56a48745e450450cba196285a920d16f13e945568aa8a04a2931b1c404884b229220dc41086a5067e48ca8c5c6c70dba462a91fc3e7122921061db88409a9f353c41a4ccb8dba332a91ec7290ff616aa5c9c52b0b462e4c7a8523b8d923dda417c3b7105d48e62ca8f76a46f1f1440a487590ea3d4291ac5970a95332e2568cca9e0f3c1c22049178b36167c48b50c9a192))) (q (ReplayFast.packedGroup 6 0x544048808f018e0344939412f81e6015431e882b0816299402a863d025e182a0e5c091012a034485288c6825f102c02a863d049e04bc04880950b22035406885d70396283436b8eb9117e4a4445e41cb91be236445588a51166354c449412f80aa18f430680f308da102c8b8824f06721c7c0188d97025e11640e58b3d0ade28020e5ca87025e06dc0e5811503f630ec0d5856f0a16144c36b86d30aaa0bc417d80e3085e491c1c6866304a5280683f85d1085e2804948927f1d0928862cd921a84a7367c6af8a2121ca219c3cc87d90f12094a6cbc1d109ba164261dc12f022a07ec0d74b3d825e05ac08b492587121ac2415c4710c151c7e23a91e8849f0154079840b0c7a182c30684dd25bd03ce20880550c7a45c4127934d13fa03cc2058a650e3e331401881350bce4c8238fc05501e6093c99791b5224620ac36a840b0c7a1c7c59e8925140a285450b8b0113e92cf636583eb121624c495b8932905703cc20580550c7a45c4127934d13fa29947aa8567144604d238fd3030c1903ce02a863d049e27f49a691711056102c53280f3198a49e2079c0550c7a093c41591710e3e03cc36a91b4944721ec1f5889c81e7102c19c8f550daa1744923929124fe288c7bb40af81e602ba532d06d22511c7e02a863d049e20ac8b8840b06721c7c98983a90c163c7c28c4a238d960c6459e49fd88de182a38fc24f00aa18f48da8f550ba204f4994882b264a102c2179129269a45c4511931307520bec17780af0a32473406a80df1b4e1c7c4fe4a238a5e01524fed2cf25224d02415c055049e4d3431e91710c16183441589fd08164b7c836913f1c1e131436b853d264207442ec8173022d27f612780551056331431e860b08de18349a69171225246d409a840b006204f47aa92df264207442628c5f0bb2082406580ae905718f4306840b2605093e02a863d22e2093c8ae91690daa116415087f508f64b44228882b081646d43698a6514461ac431792e9061646d412a842f123e2a1c0d38209036e28b4935482b88f6114479e840b1b521b4c41592970b1520ae20581e7144617442b7842f244220ac0bf81e5062227f4948927a94470bbc1e6c6ad0c69093e02a863d079a102c511906d25464d3c1278c3b1b2e1ac4952850d25f649726cbc63d22e2365c30581fb1e7a383c2c84c3b879a093c02a863d0816288c83692a3269e09546cb86b1187614342f392e5123f247c6f4ce43087e35a26cbc63d22e20ea41d080af0c164bf479e8e0f1b2d093e51180550c7a0f3420592a3269e093c41586b1254a143434f92e501ba0b1c1ef830b24ba05a40ce819924e9093e02a863d269e0f342058a2320da0ea4057860b1e7a1b5c12780550c7a0f3420592a314464d3c30683a90742182c23d80291e7a116405782fb20da430c99c93350232066c9a48415150e4a24404916310ce37a4375424f82a215d41274a2380aa18f41e691b51446299620592a3234a095461d80710b22179c57a81fd035d288e51180550c7a1ac420592a30cc6430c54392891012219c8f14a2380aa18f41e691b52252102c30683a105f6288c2b586d8944709549958b1d03650f3602a863d26a20f3498949fd98de38cc7328d431d0a026e075809a879b0f345119122879b015431e91f126a2102c1e6906d0c163cf48b8934f1c1e1b5c22c860d05f609d48618a2314f21b8c42387950fb629944fe83b915ba0f1408c81b5046e178c2ca858b24f5288e02a863d079a0e849a8840b20da182c79e9171269e383c36b8a230b22421c2c54a23950e430c9488a22879b015431e934f07420ea49a8840b22e244a41e6860b1e7a11ec707802925861b628f8c0550c7a182c02a9351081615bc9a7863d22e23cf49998e0f141a15542c583cda5120f348f8535180aa18f420592a2a69f015431e82a10c194d3623b91e8a39b4734104534ba24e0f7a78fc055074218f406f8433268e036c237847701aa3c7c09a934b0dae15da9a5c16926930f7c177860ca68f0a4c9a2c2c304e54d0e7cd8308a68349fc5a98f76a67f1d0c184533d8a4a14e299dc1a706154cce00a802308f5093e99c83a10c7a4ccc12784330c1a093c79e82ef23ad4ce61d083a91e7a18f4836933908f600a499582fb0c194bf6104809125fa082299ac25526694ce612a8017009e016499ac1ab041205b497e81e4a66717bc8438208a65709540d985ef0462122a47fc41911fd4bf60e6850d01c528b65168950a5f70b1c34f52a38fea4a8a97ac23308654b0e2c58591031e08b4071405588220152960c2950c19054602c8150a523471c9488ac4a4f34b5c0184de9954e19bc5564da986761f160668de880ab36a420780551c4a4cbc02a928d1c4a3d5409e915908161f14911c4590a851f1636d92230d960fa442b89b513461f147605223942a27fc4f7859f1d8210649608f509ed3167c81b4da9881e1b548a54055881e015209cccd9157d01566d4850f1b524a3436d90c300aa04e48d2928121c645b4911807123ea12b47b4413988161b6c86192f51c4a4a0409c856b22da488e42b87df24460fa490089fea44748044d1516da2da27d27b4c6db2186215c3ea846109a936a6861914b251a45649408da924f2102c8718f69244549e699984ab098247d4389c5250e2547d688a8a049b53456494686db2186452c6d4840b21c6) (q (ReplayFast.packedGroup 6 0x29d420b8a50949b293420b8a70944b107420c8a24944f107420c8a26921b243447f4907a77e0b5247fc8ff120d33565ca818d1999300693f92e097fb2ff41a1833f18012ff65fe834119a94efe34b830c94cf1b7c3708a66a77b40cc56f53bb8e723f2418b53b982e215ba9dbc05102a54ed602c81529b2b08ac08b4ba3809e01fa430c4f310c129866ca82eb174524f612885ee91c32384123823d12792386477824511c1175e2eb81cb01c528fe51f841714c14ece295854aa7634c6c63bc6830d612e161ff92b896f731dc5bd8b84a75f39c421d8d74a75b1fd423c53ab848a3d929d4c3bb082e33629d3c29f21c14e9606880c704bd229e37086dd114d322604c812503ed30e629281210a6d302618a8095011e024c04880991872302425681bb114d304e6098c88a45711c45004583895a48ac2c141cb81aa072a914d2290a9538363638e0ca01f0c549b3900f1f814b261a3831525921e029d1c09909b54e7e3cb8ec8982b07b460a4c85a73e22325c6cb8d1909308e047809318454e8606980d108594e7e1f4889c974b031c846442781260244213840497372e6c3268ba4a73b07ac125539b8a7a11fa929c53f0aee150c0a0813d26ee04cc9295399805a4c4e2c893130b154e5e23584bd09c94e5625c85b70b154e4e14a8744a72312ec32c538f8b123c229c6c4db1b82181a9c5c41912153e1e7c38600a7131c3c03a439b89c60e6a9c3d0cd141d4e1612885c10bdd2a1e26c858a824725940918954925b1a2c358491d8d0e2a1a48bc917123a24b29c1c6db083e321a82bd28920ae1ac29c0c68d0cb54dfe2a9876ea6fb09d4761537b8d8e46829bcc54126ef1644815858aa1e3006c878537580a202ca9b9c29b0c194dc6238853ea6df141c27f8658a00b129c0959004a6db017c07783650e5144c60ed91309ff3148c376859f1ff14dae2b68544815f0124057536980b214fa7a2cf3f0a463d129b3c41f07760fd268fc52b1a3d4d963338650a6c7044c2c6536181260e145434c0783de07a4603535f9f5a24da863c3850675218e36e90c7104e193c42a86b310c54d7627b84a09bb74d7416e82e71bb54d766d582e11b29195636e8654a6b716342645359820617ba75bc6c9101134566fe8ea30c2e3ada606cc0d03da07a460d4c0d981a07bc68a4c85990a2fc263fcc7f17cd32265fa8c8903d63252645cc8303d6323a642cc9103d6321263fcc7f03d6322a9abc02d02fd3d36467889305022272144c03f068a0a247a642e980720ba29aac18b032a2e2a9a9c02908f94d460868160a69f1a3c9a1c32d0cb54d0698d907085d30ba403a5339820a146a99ac0cb01be146a83bc4f520ed4cce255858aa6570774981c01926054c961dd83f6a62708b40ee5311846205f25bdc191046e31dc5bd5303805a11f2668c3cf19a137861e98de092df03fc04148e592de091c47252fd84e20e0416752fb86f60eca974c11526213cc60258f3089fb13f422a90ac92eb00340088f9c91d323a44ba823d125923a6123824511d14b962299202a59f13cc2ef52c389e619ea952c5b90b194a5e088817aa5130e2416a527b8b6e49e627a858aa4eb165c2f0527387121a5a935c05b0561486e14f860ca3e313fc2644d8388c61a8c6c1860087e70fcc30c51e98a4603ca8f1c6db190d469628f84bb09c944fe187904ca26b1a0432d5101903e21aa877ccb30b19438631c860ca0830e241824fada1823f3c481448f8776123c20b874d0f2e0fda7c6d1010c9d380602d8e0e9beb1b8489a4d7b949e0f8450a4d01844202440818fac996708840ee42a98552101c76c4bcb81fe019c119906e94cb024c1c080e29193196419b47bf843a43ba056c0f909ea137c056801d09911cbe33f86b08dff19fc32d412b8fb21efa01ac0e7006a3eda01bc899234a43842a390411c0215bc8f1904121c2036c2a380d70bb22324036806900ce00dc6bd82471f1a44fc43c40378a6201ac820806d01b643842a380d70bb2478c6fa80691a02019c5e58e0111ba0324130825f034a06040f38cb32252299401b810902560f7c37f872f082a230c7d190ff1725478e87091290daa12344684e0181b6151c06b85d911ba38044645041a082438644c88b50dae4382820c8c90a8e226482091a58da243828b1c657099544fe09e81aaa25b06ec77d50a587720fda6f0c3d11bc13806036806b00d238046858ea5214a284c43650a59ea21ba41ea861711421b54468504191ba167c45a4fe1824a14ea7dfc0d901ae01ac034840707be1b442194fb98cfe19621adc21706b53e961e99040815302a42724f4d81d63f82120c0e9048129ae36d8a6a94f31b6c53c4f1f8d9644b2720c1111c811d9e36587668b031b7c2c04da986ee3e923c5c0610f15369e30b8c591f7e0af25bac08916e9367e363880899031b1c6404d9780b23cf40a64d5f847a04ba61dc1431b0d2f6602c847a967b01e40714a8782063faa506c6e110111a261cb84408b8f1a242e3412f8a4a048429b8f4d1ec903ce4a884590c150156207841101e6143c02a80f30c7a20ac0974a01811e0254272412f8816299402a863d025e182a45ecfb917b1093e12780cd07423e6c186424f85ae4d0c1d48304825f015431e917101e61c7c097846d049e365c02a863d025e15e48da91230dae17449488eb884a71b5c8da424f8062) (ReplayFast.packedGroup 6 0xb560008bf905ee0bcc5f58be5049b03bc17440038002000c1798bf8800700045f280031621020e111822117be3cec5f0400380062dc401c83cb010603bc03a870f1f464f4c112822f04562f8c7e88bde82c70b6c9f340039cbe0006000822317c608bc9fa4001800209345fc83d700062fec5ef82d502c62fc216ac0dd27d218ac168400380065012126cbdf05b6089e0c58be28007032c00d807f00032f7c5b8800317be00045fa4003831a2f8c1128bed044e2fdc1108be101ba000c16882cf280a184c1e58bfb1e7613cc1bb873f279e1ff4077874280072f8c1128bed04422f8404180df01ba035c0688af915f609c45f4840507e223ac126910d127500065b8808301da06240008bfb280a09b45f2803900ea1c3c7d193f5041608ac8088b3902c100065b8818901da020c105886105aa18a4000800300721e2c5f2836b06e24fd45f593a117d118a60c4808305aa03b4105862900ea002464c4629a7e6017c041820b01da0b547db8f7517c20ddc1158bec87af032c06e8e7e8107032c06e82d901062f7c31483d7059e006c9e88f9687af18a404183d717bd020e44780830c51223e16c80dd059e006c065807f0c51020e58782d901962fe4312862b17f62fc40b181810105058e27883cb02c6223c5f64b0f85b2032c06e8b0e8c5303745b88bf90c5231a459146298c522fe2a02c0dd27f60b429f9c19517c6088c9f1c18d17bd36a60ca8be290c313c427984ed17e22fdc9bf8bf28e8736a45f540b585b202d41128be310c20624222c44516e102d65f68743016904a69f18be2816b2fb416c8b7127e602240008009016a2f841108be3031201d43878fa302514fce5b8818d16e22fb41bb93f517c608841138be117ee13cc9f9803917ca0bbc9e780ef17d54fce1138bf709e60ddc16c806104163dd480dc0ef16212bde17b8bf890c308ac5f08089088a2dc457b901b10c24fca80dc23317ee13cc1158be101122ce410580df01ba2dc40768af725c6406c5f84af786d62c4216ac3cb0196037416792fd05aa09b45f48be501160dc4a02886115ee2dc2a02c3d117d93f467e88be0a7f310f45f653f384da2f929f1c43d17d54f3e086808904160f443c553a19ee210945e7501b81122dd43918547007642e45f74861844a08cc5f1886117ed2bde1628af6a03301fc5b85011a7f6151c0178bcb17e215245fb8bf504664fca5e5c50521592e96117817e87af0b6c5f183d727e92c8e1758be496430f5c9e94b1197f20bdc5f547b98602124a222c2f5279d058e1c380ff05b62f8c1078ba5086201fc5e58bef00362fdc22282d10a92184c3dc816285730f4413382dd06e60ae43b88fdd1e4e3f0c004815e911f0b6c9f747bb87a22f7a3a1c2f50f750b6e5fc888f17e20b6c3a1488f81f6223c5f382f91642007403f488f96221d0e5f68bf5111e406a16dc2db17f62c8c5f384fb0e8539368238be4964703ec5918e5f00fd2c8e72f801b070e0b445fc862b0c4a2fc416d8bfa962313dc3a1488f86021eee21c8bea8e8703ec7d88be504ce0ad403382251ba22fa41b687bb05b20c045f5836116220cfc15c876d0ee23f24793901107de1d0c5f882db17f60e2c07193e30122005c9d0888f17c23e6c0b893f88e87019c07d8dd117d23ec45f287bb06022fac1b6826705b20ad41128b1105721db47e48b230c921dc43fd901917f619345f984830ede115431c94051c9a1d0c027854108fd39363b78f330af6151c241861308aa4f0c2a18bdf1c9a2f849ec8bf71e3208740d485790bba16aa80cc38b204e141401480e296230f2c07d8be707a62f7c80c819d1621501e21e8be29e2f0fc40e4400f843601841ea800b1f863f5c7ee800f057d002e004800b1e2d39ce045826b1f4239cc5f282d905c6435c5b84e4d857e3e44726540597f613c42798bf117ee154c5fa540397be0f5c5f6540187b22fb29ffc17717bd4fae2a3854927d54ff60818be2a7f718945fc53f99c9a2f7a9fbc64906752c863158b21093903f603380fd01c54fd621d8beca7e3179c5fa436f81160dbc7e1502582e24fc45f884ef204a2fda9f8c6d526b940960b493f117da4fbc8128bf4a0c30d9c1b68beb20c22fa29f9c4fb0dea179c2ec53f182e205b403484e709d213bc2788bf317ee2fec04a86f5083617642f3810301fe06d29f7c43b17c540960cf9024a7db4f445ef53eb82fe2f7a9f4caf7019e00bc24e862b17f14f9e9e78be2a7cb09b417882d09cbf0be45fc42db9cbe2fac16d81a917e93ba61f784369cbf0c043ddd01b17e90b6e77480fb1cbe2fbc9f1804d17ca0b6c5f382f901050b6e16d93c10c2e1eec7be8e60a7c7151c9f28bdf04464f8a9f2c5470a922fd45fb81a90e8617a42a18570a7c706740bc80191dd14f8613682ae9cff39fc03f4fb381163eca9e5c20b042608441078bf717da4f2c5ef47b18f623e743878005202d4e2615e8f851f3200049c453df8ed62fe29eec2db05c62fe45f2876b16e141de26e9076a7b713745f753d98b123cca9ebc62317f14f567d28bdea7a710e45f653d183422fd29e7c43f17d54f361178bf52797155c27c85e70de617629e4cefd05ba2f929e3c43f17c54f1624d93c38ab62fd29e0c617088a13c424a4f8b88623e2a7a9c5411ea605529dfc3a901fe0c32533c6dd14cd4b8648883eb13e929d61dd8cd894a3)))) (q (q (ReplayFast.packedGroup 6 0x2fec16d8be3041203c45f58009041618d2004c2db17c603c45f58be709ee2fc430b8969134a08ec17d892100122f92094d3dd17d60b949e48b70817704545f0863109ea04545f080890452139c0b18be700c61ca47cf872d0f9a02ec083802b17e6196419d83ef1ca6111205dc4e7020e00ac28285070a022fc45fb8bf30afe394c22483d68173058c5f38063022a2f840448229020e00ac10b80bb06b604a47cf80b909ce141428385010e5a2fc45fb8bf30f9a15fc729844907e2090c25b40b9817602e41b4c62117f102e6012801f0002038c0948f9f01760d6c08a8be1042e058c5f38107005a00ac316867106d22fcc05c8e631e2a2fa42bd8f1686d300b405d867106d22fc41ad811517c20224114821702c62f9c0318025003e0004071862d0e5a1f3422486fb0dde1a7a37dc0010c9212dc2bd86ef0ac2176a338c0bb06b604545f080890452085c0b18be700c600b4012801f0002038c316872d0f9a04a47cf810700562fdc3388bf30afe394c1f88be91cc6192425b84490ac519c65f080b90c67163426840b980c6192432b80b917d118b63168bf709de158e5f88563179518b6000836917e218b42748bf28c5b18b42898515240619fc2b085d886d3157c5e54129805a02ec08a8be1042e0224114816317ce018c1ad8729004a007c00084e701c60da45fb810320e204a2316c6ef0d390da62778bf10c5a1c9a1adc01f004a00040728fea817704545f0821702c62f9c1148107003e0094015800117f60d6c07280e309ee13e427a8bf117ee2fcc30b86e70afe2fd405d882d0f964b0c42d82438c92398c5f440bb89f22fdc27a8bf30afe02ec7cf87fb038616bc0f385dd04863cb45f1435b97f604545f0821702c62f9c031808904520da43198ffb1f863df43db835b0a8e4f0c5f88617092a004482e435b822a2f840448229042e058c5f380630c663fec3fe8f7d005a19c45fb835b0c2e127c5f8435b8dce058c5f3822900564b0c3248e6317d238c41e5835a8ce3058c5f38063022a2f840448229042e18cc7fd8f7d005a16845f88617079e408c82393dd05ca2f945f58efd16e118ce08a84f309e213b45fb8bf117e63ce427e436997f6058c5f38063022a00b430986d30d9a1b541ad836909e21de45f843698c92184c5fd8be1042e02241148ffb0e521ff47cf867b0dce2fdc9b78217020e00042ed857b083207221adc11517c2058c5f382290056398c5f483cf042e10540318089061e0fc4718840514521dc47ee87a51f8619c41ad42d5820604149f3416387ba00ac16b81630c662fc20b1c02b05ae18bc167811517c208a41b4816316e2406c16a86318432111627c8bf687af12dc1bbc3ef27ed0b56317816316e22fec278806505b2022416a837682c7121416d816327cd0da601582cf07ae009400f800101c6039401582d70c5e2fec2788065059e0b6408a8be1011208a416a836906ef3dd401c8bf905e62f921b4c025003e0004071820d27f90b5600081810da605f2114c36305aa2fec015822906d24fec16b436985aa2fec11493fb04520d8c01582d115ee2fac1b4940086e72bdc16842d586ee2fb411483630056000416a82d70d9a10d216ac37717da0f6411442b988123b94202422997ce007c1ba8bfb000213ec830400997ce099c5f8871d0eea3f743de822900122fdc2a493ec845313c41ba861700c64f0424a8bef001a013c114800917ed08a616d8be304263f0c07280f100fe2fac1808bf884170c043b586af1f15081e1bf8fea8307067c7ea416386020bd431a408386e2081a004c4f901fe2fd42f3851f17f21abc0b140039efa38c2000cbf900062dc416d8be300022f9c0418beb06ce03c4004408381ba1ee2004c00316e21dac5f282db17c600045f3800903162f7c117822904620ae45f68be117ee3f7404480ef184900260008be705aa2fdc0778183011200245f0822904562f7c5f6808307aa082a16ac2d504622f7a16ac22d17c208cc5f6800117ce0f547e6820b9f22082a077c4ef01de2fc2105c00117ce000c5b8876b1c99060e0018b710ed62f940008be700c6082c3948ffb1e4e3df415c818317bd0ae60008be7045e2fb41e790468307000c5b8876b17ca00045f380630416020c59c822b05722fb2041c00117ce082c37d400380022f9c0418bed045e08ac0018bdf17c2060c79390fe83072fe40418bed04662fdc001822b044a2f8c076818317e203bc5f0808900022f9c031820b0e2a40ec5f282d50e5103be27984eb17f603bc5f942d580022f9c06e836d06ce0b520c1c08317da08ac5f08089044a2f8c076823317ee08bc5ef8b3900062fe40008be70416037427785491fde3eec9718f2717d60db438a8be92076060c5f2408381062f7c11193ee81df11548134083a7e600045f383d506e6082c077808317c603b469640ef80022f9c39f8f7d05ca00045f383d517f2082c06e8d17205e3d040778be505ab2fa45f58183869e060a0b0c6ad0a3d000e112822f17c606245ef4001800600045f182db04464f8c5b84001800211140ca800385aa3e8c0018bed02c24fba314c0df0196147a0b0c2230f76020a05ac0f101de2f8c16d8b7080070b547d180030002082c117822b0c522f7c59c8bf1016a05845fd90110c6118a6105822f045608cc5ef8b391fd22fda16ac0010e1e0b541ebce5f16e1) (q (ReplayFast.packedGroup 6 0x2fca031c01107022fa4045822906f62fac05a800917be01841c38bed04361cb43e6838917f603840058bf703062f8405c8bf101ca151c5fa85e900c63c245f9857b10b50396008837b17d602d40048bdf070e2fb410d838117d2022c07080cd00162fdc0c18be10452041c0008b2d03022fd412d85e903a23c82050c5070dea317a031c4ff271d00460058bf7001a060c5f080b917e200245ef80610452041c016801f004a00ac00082df09f22f8c071820f01fe2dc40c480110a8e2fd42f385d30af616245f9808d0892407c39187c7007600e42588bef17ca134c0508bf88023002c5fb818317c202e45f8800917be08a40838b2d011a12945f98bef0b123b9a006c01f004a0004072906e801700ac0058be700220e1c00683cb059e018c05a8b1080c7060c5f08011001a0f2c015800b17ce0e1c16b806317d2022c309800917be087405c8bf10a9201841148107003e2cb439687bd10a22fcc0c58d0117c5018e366845e801b002c5f38011070e00245ef821d01722fc42a48229020e00ac3df87410f7a018c7eb800d092a184c1ec82d680c700ac05a824302ea2faa008c00b17ce00ac5f6801100c602d45f5837b048605d6309837280c72fb405c8bf1020e00245ef80110f7e1d043de8fab00162f9c10e854900c208a40158fd706de00345f484950702184c1bb82d717f61b5c36886e71175002e0ba836917d602e45f881cf17f6185c031800917be08742a48229020e090c0058fd680c702e45f8800917be041c1bc837d17d22fb41ea80630f7d073e1b48beb00122f7c10e80b917e215240c18be10452041c000837f06b60ddc5968fd707ae06041e583d517c62fb4080842d039e09621bbc18317c200b4015808b011a2fa41bb8bf287af0da45f5837f06b600245ef821d01722fc42a48229020e11121b4c00917be087405c8bf10a9208a408380b506d22dc416d8be3086a2fec1eb844583162cb21ebc02b011602345f48bf307ae10de32b90c6886b02d40048bdf043a02e45f885490452100e30b93dd050d0f5e0c18be108064fe21b4c0b506d10dde28086570676076c268436980122f7c114821d1a590a1e22789750929090e05c8bf100122f7c083801f004a000407280e309f213d45fb828717e508ee27c81c98bce174a0c1c009036e045a0bac00907a62f7a0b1cbed16962fa2078c00917be007c01280010e6a04145f6905907aa2f9a05dc3d317cd02e627b802d1e55018e7c88e3080231eec004c02d00222fec05d8563001200445fd837f17d60e245f382e107162fb41c28be9168a00240088bfb07122f9c031811517c20e2c5f6838517d20fc4135837f17d602d407880e1011208a4083802d0eda3f747e48f951f860c7c0e484e90c9202e205dc01106d22fea008c00900222fac1be837906f62fb45f48be701761db40b18613079e38c20b1c0bb0eda00240088beb06f62f9c1be8bed06f22fa40b18bf1079e214a0b1c00901c23e3a05dc11517c200240088beb06fa2fb41bc8be907e20dec5f3826b01e203841148107005a3f247ca831f0392192432680b98af613445f94011801200445f3838727a5004600480cd0032004416c82e32031004605a80f10012038408a8be1011208a401680b917ee13cc0088b7101762fc487e80b51f662fa41c1902317d902ee05a86171f424f7c5f2401181e2018c08a8be1011208a47e187b71ff63df400080bb17e2185c38e8f85002200141e584951eea151c0c0817c81770024070802d1e4a2fe205cc02d017613c405c8bf08177018c05a80f1001204545f08089045200b47fd8f7d01762fb4078811517c2022400480e1005a43ec5f88617204502ee070838317d209ac38e80bb17e103c608a8be10002083407840bb8abe02ea05cc55f0ef1002600480b917e200b49e240bb97f2189c85640b982ea2fcc0c18bfb0176009400f80010012038c07280b917da058c5f38063022a2f840448229020e00b430b84f102062f8c10687291ff64f347c2844f1f3a3e7c3fe8bf70c660f2c0088649092a19ec2d186e51dd207220bac18317f602ec012801f0002002407180e501722fb40b18be700c604545f080890452041c01584ed02ea1b9411d8bf10c2e040c5f1820d0e523fec9e68fb31f3e1ff45fb8be91ca60ddc33d423b801200b424d81750dca060c5fd84ed004a007c000800901c603940b18be700c604545f080890452151c79c8bf7043215fc39487fb0b6505d60c18bfb09da009400f80010012038c07280b917da058c5f38063022a2f840448229020e090c5f8823b02ea3ce421b8bf707de08643ac8e528477090c5f8818317f613b425580bb004a007c000800901c6039405c8bed02c62f9c08a8be10452041c01690ad0c2608ec9558bf68487060c5fd816317ce185c1214183800202e40c18bec848702ec012801f0002002407180e501722fb40b18be7022a2f84114810709d208ec9e68bf68477018c04482191f0a1ca41e58f9f086e0fbc72940bb804a0004004816317ce4f745f580fd0175060e37883db086900260b18be70252002205dc2e516e1002600480bb17d2139c06780b917da058c5f3811517c208a401284f7018a13e45f88bfb17ee185c10c8fb28013058c5f3811500020d6c27c84f50b2604a40048b7101da03c65f1818317e900265f084f517e613e45fb857f09ee) (ReplayFast.packedGroup 6 0x155c0cf80b717ed02ee0038033017501ce1e58003000206040ac93fe800f03b405c8b71002200cc5f3836705c605d400f8bfb094a2fbc15e87750f52001c0398da717e613d483b81290c9221ca039c181000600042a3815b00e5001e0198be702ea02e45b8801105c60d9c15e8f990e1e1dd43d487bd01da02d400f8bfb17ea000c0008075000e4f2c24a8be30a8e03bc5ef821d17ee13e43bb8c5f0d421b9433c40ef833e05e2076c03317ce05d4008836701722dc417180b50006000403180830a8e05fc0bc83cb03024e22041c0ed09d213bc5f9808317ed03b6008803317ce0d9c05a840302c9020e27c80b916e212949f893db0a31018e008803317ce02e4031407382f22f7a019c033070e2fb421c8010806701ac00880b916e200047d78bf300e62fc4176803280e701ac00084f701c600a45fc862b018500ce0358011000212ac0398bf709f229940718be9003e2fec326803309f24fc428f4033803e2fe45f480b50d4200cc32e8be505e6221a039c011000600045fc801f17ea2fec0418073042608745f18bdf033e05da041c36b089213a404680b501722dc402f800300023f0c3db808310a212545ef8b2127d5020e1b580b501722dc402f844d0e1e00043098c6917ca0ba40c08fd51b5100465f5801100da03bc5fc80b916e2000400f86af09ee2fec82f851f17d20dc40768be704d6020c16c82fd05762f947cc80390e1e405c0c18be2810700045fc801109ee03b45f3806d20be2fa413586af003e2fec07783b3075a0df419e8bed01fa1db43b88fc90ff6020c18b8bf317c21dbc2a38bfb0cb62cec9ec857b10b22fda07ec0b901fa2dc2076c2f706f618ac6ff401197f21abc0088be705ee4bea008cbf90d5e00445f880b916e203b45f98129094a2fba094c4dd0a3503b65fc86af002202e45b8812901da2f8c28f81838bda2fd2094c08d003e2fec1ba8bf109e22fe4357801101de000c00081290a3e2fd49f885ed17ee2f8c1098f85050e0f2c9f540fd85ca3ea2008cbf101de0044070849317f1004607080db01aa2fe405c8b7100020b6417e82f717ca2f9c01c801f17f639843ba8f990f7a1c3c80b8be320e213d45fb8bf310a231640088bde81df03bc5f380fd17e205d630b8165803e2fea07ecbf90c262f44777848309c903c603680e300521272077cbf905ee0dec24940e5830205da05ccbf905b62f8c21f820b17d502de1098be280e7087410f9402803f007c0398bf881430f4c422407380e6040c9f3407397ea1aa427d851f17d617b49e34063a7aa2dc200fcbf90d5213ec0008105003e184c10586250c462dc45f38bf100be146c28f82e517ea179c2f68bf717c603bc10980ed094a2fbc26e8bf300c602345ef87b100d2418200fc00117f213ec082837f01422f9c10086a917ea147c2f385ed17ee2f8c109807316e2018c5ef8069003d028617b8dfe80e703f4180908c80c700040768d2d20c20db47f28be8803f35240054011800600042a38179033e2fd2006c1e517c1002e082820680130e241c58be71fc62fb2001c0b917e2060c5f0800309e213bc2748bfb17ee2fcc37793f12019000e0c18be100122f7c1148107003e0094000800b17ee018c001800d17f60ddc28380e30206421c07f8be317d62dc40c48ff0801b002c5fb800303062f8400f81cf01722fc40088be70c2e002c5fb8003001a018c0048bdf0452007c01293dd050e083c16f8be28007018c0088be701722fc40048bdf045201cc00180a117f6185c0078bed06fa0e0c5f58be927ba3ea43ba87bd18b24f045f98ee717dd000e070806300222f9c0058bf701722fc40048bdf020e02dc05a8beb01e20dfc1bc816517f62fa439f861700050286031801117ce00245ef8229020e0e2c1c28bed17d2086c1ea906a80e7018c0088be700162fdc0c18be100122f7c11481070b122fcc046807301422fec1c58bed0436413a050c07303062f840058bf70b122fcc2bd806300222f9c05c8bf100122f7c1148617001e1ed45f6864d07062fa2039c0e100c6002c5fb800917be041c05b80b517d603c41bf837902ca2fec5f487390f8e0392031c01117ce002c5fb80b917e200042a38bf500c602d40068beb01c2179c078837f06f2174c5fd8be90c2e38c47c480e480c700245ef8bf50a8e002c5fb818317c2007c0128063041e2f8c16f85e9019a038478481d12135018e0048bdf00222f9c1e9807317da00245ef8bf50a8e002c5fb8229020e018c0ba8bfb06ee0284113878a80e702e45f8800917be151c0088be707aa018c0ba8bfb06ee12340048bdf0452041c3c5818100c23f0c7ee801117ce3e1415f826717f22f940398f3516e105d6031801117ce002c5fb818317c202e45f88229003e185c0ba8f8527ba073e8438bea82eb02e45f8801117ce185c0058bf703062f8400f8025000202344698bf309fe162407186cd24b1018e0088be700162fdc0c18be101722fc400080e100c6022c0468be917e60e142c48bfb0bb6185c36688d280c7018c5f580cd00222f9c0048bdf00c208a408380191f861e2c7ee818102ea2fec1c28be91e820b641718f9716e105d605c8bf10452185c9ee82bc80c700445f380b917e200245ef806104520dfc1bc8bfb17d2185c0458f791c610046008837b17d60e1c5f68063280d03960c18be101722fc42bd858910b6))) (q (q (ReplayFast.packedGroup 6 0x491c36d90c322ae2112430c40d0812217693f924690b7103436b924290b327bc1f5890a90a7494450448519bca20f470c484593da28744f78833a1e620ca41dc41726491ef6206917d236a1ef48a5482fa24a286a416c95507d6239a3fec9b107d2283a3e6cad515ae3b7456e46318c6242423dfd28713dd1eee03885b50f751ef6716841108121cdc662840d0ad2338c3de853f0f161eec010828f09c217242e587bf06c209c41908b3d06051f2e17b90a906c11f2698193128f7f0e741d185d68f7b33142b48ce30f1600dc3ac47bb8b1a061478c47b98e620b5c1c4865a8a7714ec68383788f6f0fa44cb47b58f2e1dd23d8cd0707891eb630687f5109d1ea62f28f591fc11e9e0c2858c8f4b2894526478f81fe0c0a2ccd0af0b321dd23c5d3370b6a44aa39ec1b70e791dd620c90a48ee324bc1f58a0e8a9714ac2d1854a8edb4a44568475982660504018471d841a1c72293c1030a4d1cde25e93988117022c9b6421780561cda04dc217013505860828160850f019c1434005820a00123a4c1991e610e6e07c839a8e871b246a0473780324b5a396c6dd22911ca6365882e8e47173c84c471d81d24e72381c37b18051bee10a9350825313d409446f584562d2a373c5891e291b161ff90148cf71b844c3466d8286338a1c8c3910cda1a9233cd2371d8119d62f891610e92467a338c59f1e1918c643287928ac7167c2b1462d8b363c32315c66907ad189e2b7891e8c471b2439d461f8d9232da2d9cb430a81158e20f8f768ab706ec90b4557887220ea0acc6c902b114162b685048aa714fc83b858a8a5308ac0f0452789f60032282c6d71a660e061c0853e89e31b1c2f8894889cf1d2430044d18e6e480225bc47122b912d69ac851a89670e5c3348f6d21d5126e09281f0892b286c249c3e114a9117e22f8aeb0cde2bba22fc6670cd22ba2227caed15e61994578444d810e017c0738c0e82c313ec0b044498b9e162a222c0991da20d32221c68d0cb110d631e9372880717c487591011f8d0fde32f8659070a1a721ebcd4f0d450f562f69034876701649cd4097812e2ff45ff4381a3ca17ba1bec33104e50de61dc83c486ef06ec11e84171eca16649924375895a1fc432743738502203c3c78a1086e3119488f436f9a76196a1b6c46525690dae20c86ec86d317c4362435b8b2e40da1aac4c126ee150a1a5c4c126ed0cfe031860f1b8a014c1aa90dc86531894944431f8fc6206464b42e99ea2219c3cc87ed24960fda171c1dd03c608b42c54097812e2ff4669834519c10b6e00d802b02990b5606689f2857f083c73542bd868a0d046cc40f581ea02c215dcfcf1be10a1e07d8dd0850b0c548e9426b89ee1592124c65119fa0fd211cc6cb08ca1e9c87c8f1d12a22d344188803259e09e414285270a52092411c83910e05099e3908f6484b7044c0ef424380a245ca114d27f14ad089e2cd8c6d0b09086e9488adc8423298417282dd1731082e017833306720e148034207834e3d0a0e7c02b00320ab20dfc04d01010626918860283070e8449641798cfa15f20bbc683176105d6239854282cb04fc1e44163880e10ca0adc3970d121eb4352415982421cea07ec02d003a052a077c09500d60e248c44007800e311c614833f187903b6246861e81cb468c2fb919a81832bf457f910c81774d5466a40b9836e0fc42c884ab145d02de31e921a816b02641a5408d8cca1a8a041c5770a8101d611985d880e70ca432f40638982197a01dd24f006100ce86e84e4803f4a4437440118cca17dc964400f85364382006c38b1821002647f841d1219001e0038e11068636aa003c34506823682002c37f1ab5000e34a869d0a02197a000c2d5003e001c5f884f700da02e45b8801100662f9c17180b5000200140318b4b17d200343098eef17de00ec00187c91fb23f7403a80731e81000e0038bf109ee0034309849d08864d740078bf317f60004036800500c62d2c5f4864d0012000c42e84b30af6134c87b808317ee084c10c8be317c207ec0ef40838abe17ac626400d801e2fcc5fd800717e213dc000806d000a018c5a58be90c9a00cc5f3826b001200441b380b916e20b8c0018fa90eda1dd47e487c70f520c7c33a83ef0d42146c26984b50af606fc0064005801e2fcc046800717e213dc004806d002200cc5f3836701722dc417180b50002020c7d9800502c5020e008803317ce0d9c05a800f17e6023405c8b7100be00240038bf105c600043098eef26ba2fbc5fa803b0ab63dd45ef818103123f545f14005801200440198be706ce02e45b882e3016a017c00180011f3a3e1400283cb07aa3dd40728bde80c72fb427b80010436087c1088bdf17ee2f8c595855f0bd61b342ec400f800e2fc4241861300c62fb40038bf10ede002400880b500662f9c1b38547001e4f0c5ef4063800e2fc422a84f7001201b4008803317ce02d40008b4b17d21de424186131ce62fd42ad937f17be08745fb400997ea018c5ef84e7000e2fc4036801101722dc4000886117f6020c5fb84eb17e63ebc24180090d0e42545f1408390c22fec0038bf10aa64f5c5ea4063800e2fc400180010106018c0bc4083800e2fc40018001204a05fc031c55f17ee13cc0b240078006000400380c100c6020c2a38179204a05fa003c00300022fd40768007079602ec5ef817f02ee) (ReplayFast.packedGroup 6 0x4c204823884a710444b9840912be1b84206895512c613c44bc829b0c1e094c2c585910b2a06dc2ef90bb2149094e25584090822257c370840d12aa1b2c42d423988e24e4c929401388220c6c00983e10dae2572044c6450c19004e009831b01121b5c8bc40898f160c6c1cf91150f1610241cf8a690636094c092808904ea0a6c29d8465158d0226129878b08120e7c53486e11182111c04482450636115456782390bca2b1c401860f0fb211647f0445584a60e7c18d82450f1614bc56384650f510e7e223831b081206ec1cf444788121e2c18d824504a6049424d87510fb61b3c68c8a690b322b42129c78b0636103422386d704a606ec8aa425384a604642cc83e10d9e295a223c31b08120e7e1f086d714550d7e2f8835d88ca1d0a1abc1bb10750c8e3638a0c86371e2c20684110812255450289ef03760c6c191840d0822004c18d8955062e2822191c7ed0b0a1ad4506431b881a1e2c50280131412166c3678a1c862f200c3c943118a4a1b8439d42e98536183a07dc0fb21ad09a600b93528093166c0244253a36a338c8be421f837620ca10ccab5024a260210ac7f310da3d42106c4170115080e0478360838732ac442417188323d94386874c821b199c68240ad805a00740a9409b8d1e1962045c1bb0a4a01963cf9324809306ec174404787c22552009c4090f161044129803d03c21034009856b0dae4364367885d1a5d00f62b593848027094c2b581810f161044206803d26b217bc5c7893d0026022c367804702e2067408680491cca390c72e8bb3043e02b47d7914b22aa491c622836305b2026a024c2530ad600f40238171127a2e3c9ac835100923ebc032410d84a615ac01e804702e2004c3c5840d095604341a88064821b0834732406584a615ac01e85ef008e06740b88409163a022c367893d171e4d64282840d06ba0d64005865d0092291428690ed00ca1f2c94f924680cb1e2c20686d3061218fc307845922aa279c8be4049881a221a023c08b0026094c2b5803d127a2e3c9ac81810bba1e2c2a3833d0aca13dc032804906a20d741ac810d06c60e741cf81c3008e10c427284b48387169c73e4047836e0c44275857f04d2070c37d8d0b180a2e2c073804683871ce43a08fc90ffe0c5c2af8e84821b15ac2b28b8f09ee038c0148025002e009c369874a8117102436b90d88093399472e845519d1004e129856b007a24f45c785ef26b206dc28281810bba1e2c2a3840906ae022c2b2804909ee01947588d031ba2086437d8e2b0e7e1d047be87ff21b20f2c3678433070e0e2c6fc801322063ad4718866f0b61022e0b890d880931e2c20680490dae0c8a024c54703022e3c2b284f71ba213ac1b284ab0cbe1e2c208840d067a085437d87390e823c9c7e487650ffe157c08681c316ea022c0758bd718de068c024807f06be32f416c8f810afd070e27684af1d760c6c29381bb1101043637d87391f2a085408681c3040613b475d8527002e0094457889502a6049465e42038df61ce43e38f27042a0d945ba808b01d62f5c63782030736134c74d8447096113ae7198ce508ab0864275435784a615ac01e85ef030217743c58547082211540568357087215822bfcdc719b613ae2bf84eb1fa61bea2d3ce2b1b7e340c13493bb0df515867428e7d1c2e08642bf84eb0b561fe43fd8fab01161bec5de8f0f19e11156129856b007a24f45c785ef26b206dc0c085dd0f16151c19e84391d0a086422a8cf10aca1bec03287411cfa1ffc2afc57f09d616aa22acc4f030205c47c9819d19462ef41768b788647342c106c57f22a9042e14782990061026e2d3844c80cb3ebc22a8f330646196c34780c280bf07b404d4047811215fc275923d16ea017c5c5403d8a0a094c2b585c10b7e17ac01e804700ca042c21f8c4482171024809887280cb094c2b585eb0b7e10241ae86d7085e247a023c08903021e2c2a38411081a0cf461080ad06ae0d7c1ae839b1b0235546a58d5d1ae609a41738047088e083403293b70e92041c66680610e0a1bea032c089035e32542af810b1efe35e43b180650df108360d981b502d64eda01ec5eb0b7a16fc2e0850504a615ac2ee803c82373cf49da403d8822103401e81af0366019c02580ff02a6009407186d7081210bc206811b229500f620690c30f1610245358181067a05c42178b1d22fa452c8aa8525007a08340f6873a841b0b64034833d16f22e5407f80e302370e7448f403d8a4a07ac106811b007a1cea282c2530822103420485050ac21d72443c39d22951d762b585050bd634cc81586cf0eba346c36b842f087634ba3aec56b0a7e141436785eb07361d7461086d7085e21ce21d8c4e8ebb15ac28285eb0d9e06042ee85470dae10bc43986fb1f561d7438e885d1ad121ce2178cf108763332430c0e71985094e20682528f7b4d6412c85ee8f171ef4206878b024715ac129411f90c2048c090811f13f5218648a88e7024a23f23c5c4090f7a104499b81850b6a01c43c585ef171e15943698d0108aa0b5477581b0908b159c3c58d328f7b2114298840908221b3c36b840d248e46d48a586db0ad2338c29f937709561ef44308f1f086a145a430c40d2482216e22c900a908b1b5c20486cf081a430c92386db10b645f44308f770b2a16340db887310ae1d544228245093521ce20684090822)) (q (ReplayFast.packedGroup 6 0x25a62f892568b1f010c2c749499a7e180249dc1190791243613786fe91bb06ec61c872b8e564c923fdc7fb1a4d235e3c288d19d86230e187865a916b416c13e83930ff71fec40b48b18be24542454c4c10cbe10043a348a18802164223bc4771c3e150a44cc0b31b0a01442a1489181663614029860e91130ff437f4883802a16e42b69359254a49ec29f858b210a154c26e851b06621bfa43ccf5d0f251f8612f90508b530c3c977455f8d9e15d2273c5b90bdd0f4e360865087671b7c76f417188d614fa09dc14b0a81036e2fb90da81b3157c6688cd681af148c31140c98a4a0562036c4650be2139c868406b8cca4822034c57b0991019e3328a16806f198c90440238dbe211a010c5f119e5005609d806d006e008406d80d901ae0324011801511420f944448407085a22a420b896912921294486806b00ce123445a85690ad611fc31e851e80cf01a4033802311a218ec31c83b3127606aa035c06b00d20f4c675413b9f7e008201bc0211f7e01a4033806d006e06ca036c8a107ce21e201bc237006e008403480670362095408c814300da2e3c2ca85b50b7e101c44188c311ba05c4454406d8232008445a88831162148c29b840d0fae1f8444887970eae07dc1e388a101b2035c203842d1152105c76483431b6100de010806900ce04ec06b80c900d2019c13080bb10f1008644c91290da2019c010806907d621e40d9806b22520f7c01b86d50dae234445a848d00da16a42f58ea48b5301a40368cff00d637cc0338bc911ba16542d485a31f4a230c72a86c50b190086034806b22520f7c20a80210da241b436a86d7006e22641f5887911ba234445a856d091a22c44ba88fb0fae3b343f18f510dd6152c2ca86630cde230c46b857d0b1a262c32d497580d2019c08c812503560954441496980da01ac034896887a70f4c6ef49699bc233b24a4c06b00d2019c5ce83d3170d24ee06d80c921290f3e1e883cf19bd24b6356830a924317dc124490d80d601a4276c4ed1bc923fe23288fd8a461d0a3cdc79b19e123ae363910a91a706ec8ea48c188c602649c648bb8132118c26d48af86363a3a44acdd305ca2eb2447c48d1d5d221e0ed841290e748b490386a490c73a3c740864d1c312176136860c90b7024485f47fb8f0e0d1a282c60d08fd0bc6026826d05e201fc06693e50daa14123fcc1bb1725058e06881628f97199c43147c79ac2311c0f58d288f530e4c1cc89e88f3f1b1c3648aa08f373a142a48e748f1b29041f289a28f1707ac4a142cf87120b3a3b1c1e1022d1d7652583e513611d4652a841714f51d364a183e512b91d2e4dc839713091d0617590168e7f363c6be86171aa11cee04d83f68e1b17dc33285828e0b40e49da860e8df7037c264468f819603342dc81c50ded1a3649a83eb143516c636d86e114f916ae2bb91b28b4f0c9c32d45858a02458a2bfc1db022d1596049906680f7033403d4561a3fa1c922afc3d31ae1151e7508e230c9a3a6229dc213043a333a282c07f019a0b3a276c3d319e9129e0eb85cb0b19113e2db858e86eb041428f431b88be113a129d02b0a8108e629580b983760dd2037c3a50c761ac2023c411063625ec1298979047201bc4b1804712ca119425385f312fa4b4433e84c1017225ac90a879a894f10441298979008e2594232801312ce148c20689550812257c1dc86e10e850c6e208825312f2004c18d896684a71034208895504a608e224dc6ab0cb504ae79f812b094d111e18f88010bbd08e6208804712ca004c4b385230812257c370844712a210440238965081a2554232823912f1111e208804712ca004c4b38523081a2554204895f07721b844bd88cd12f2477422c911c8637011c4b28523081a2554204895f07721b84466406f8822011c4b2801312ce10244af86e1081a255436584d0808f1044023806f081a14fc2b6882c81731024208895f081a25542f9844712fa260432d8419227d011e208840d12aa453c208840912be1b8420689550d96212c3cb8411093615ec773804712ba02e420689550812257c1dc865f061e0c6c1fa404788221034023449b881a1044037849b1b0e20b2275c5f11bc5126e208896b017201bc441840912be10344aa811900b20f844ae831b09361e341bc882d04ea04cc9898e0f09630c9c9a2431b88320c6a24dc7971d9a42940db92a50b1a34244c040b9882210344aa9157082225f4208849b12c610344aa840912be1b544bd86d10bee0ee44c084190cde28bc12486eb095a219c4b5879901721dd2257c0790605126e037840d082220b42b6895507c2257424d801312ce143c36a897b0a7e11ac31f849f243d12a62b693708937126c14d874489371044206917688ab14ac2cb8f02888f1044204895f0be625f4368868d0cb63e9c4ae439f8dc213c2037c41100de25cc20689550812257c37086cb1699094e21a914e80df094c0374355883219c2129c41112e610244af86e1081a2554365801312ce212c766843b0dda1b344c04239801e453a037c41112e610344aa801312ce25ec1f083e9087625744a1806f12d614ac2cb8ed480df10440098967091a25cc12388e7046e10344aa86cb11062214204895f04a608e44bc835508b246844be84c10e8e4ddc0db818503564294037879b0f8212a21aac54306aa4ddc4be84ab145e0c6e36889808473) (ReplayFast.packedGroup 6 0x3242135c77704d6146a787c38d01c52cbe59789e49e130cdc13940a38146147a60ac63504e60e1460a4df5949625745238df51455189631283029dbf1dbc76f4f038ede2f5432c4effa26a1322194d2fd0652196a774ca6715e22b844be8a771dd22b2a776cfed13d53ba6363821e9dc7183c588865e8cc3146c27d8b390cc13b7e5ea86609da3196c049902d1b8e4c5a767d02d0cb53766001865a97670e141994ba780b211fa5cfc2e105ca2e9a5cdcb9b05da2e7a5d0cba105c20b945d94ba197420bb46ec4bad975a2e8275dcbd508ad381e5568461152137f63cf8857157e2b5c5098af0811725f45568a7701162b2a6f5caad240a4ad26e7d35d117919363268ebc9aef00b400e814c975b37ac2528df28a8f2eb42a384a51d612f763648b4c97a70d3c8fc4bb78bee19941f94b2f93aa2cbc4f04895975a0b9444a8e070c9a37f25d3d093176e19345d34b9f9b9e35dc6eb4b9b97362e7a5d6cbd3175a19345ee4eb5934612344da4eb19d5e3a8c3268e289d332b0456785a315e537ee49b866707ad37d63638df482bb2a5c0ae8a3c94bb266c25689a693a3297418a89d0965f119451d8dfa847f259448a8a9b047e2cbc5a64e8192362ae411f89669cff0c544ea4e7d92f229bc525808b158d39ce90886a69cd70dfc34c4e6588c236da730d0e515e1397e36488491026119430086bf12a13976230812a9ca71184726c48d025538c601681dc9c5b36fc22985909c571b844184e1f88721a925bad31d0b15220e2b6888316e9383e28880aa9c0310e41a34df982861df26f8c5690a7d186e2fb866f0c3537860dd8f488e7b1e4c39e90ae9ba7199c3514dd193fa31ba6e3ccbd145218326dfd2d90b1936a622c937a9b4f09d43a24aa39e2a136253fcaa309d629fa6d0c37b05ad366614f91b89b1f17dc3834d818b2a1bda6bec48d1c510e0636b83808e8300e43a04d718dba285a10bc02d042d156e370855a99df1b7467742678dc2099a1adc6df06b5039633780e4855309bc1544b2b804e476a1b4c6c706d11c1e365870692db352459549278c7220aa2fac45b0bea1802471c92711c6091c4b64bbf9cf22efc2528e7098534ddc26580df02aa30a26aec39d0609243e2328463121d356e06f8c1082c7034c0b14d558cce28ca6a8c3b1120d352e29585a30ab5344601684ca98ff03742e94c1589f61a6a528c1d90b21289e5138a50920f241c18541d5885607542024c0798fe301c60a8d10932b1b8436e8994924b0c3418589250d2d350621886109a7711a43a14d2f837647ba696c2450cf5346e78d8baa97970eec5e54d1783060b5a1c0c5c10701342e2b481711a131d646714d078d623dc46834be387762f8a683d0290c69340e0eb85909a030c544a886bf19dd33fe066929a89331a1424c863499ef09b41684cf381ba4442676c0cf076133a61bf830a99cb196c32f8691099133866708edc85430a84149803099c3468c2ca933298df1d646c34bd784a206aa01ac0bb122e31bc5eb8d0b006a350a66fcc6f1a8607ac6c44cdb99364a6432d4beba5d22faa66bc6810381270e16892991385335616892991b71334e0b6842507bd24a693b83de91cb239411e8245125133460d781b100f2426a667d20309b133369108f62998700c465ec46d0c1532de0d880fb035d32662b49370992f144c28580e298f7148c8c84c6d883244da634c4ad235931663708950989b04943114c458a26038a2f0c43b0bc130f62cf824510e930e6017801d055930a62c684ff26ed3096464865c983f06bc0d9804b1dd92e8e0d58ba30a8530462a1932b0b19303e0659224980b2fe40184c0382da0f7a211c423084a038a57ccbf915f12fc60a48bf097ff150429f846b0eb12ff62ec822d0b212fee12881b297f34da42a04bf780b647aa2eac13d0ba92fd608981e297e71b6c8af4bf1826e00c20acc52302b12fbe0e8811697db2d0c77c4ae38db61b745714beb8222304a3d8c523024a1ec429b4be985860a441844be7853a0592024c41f0091159e2b3853e870334cc2b3838097cb0c54864436f861e0dba5f1c31517912f861228bdf813203025e8c6c719ed2f2e18a90d48fe306ec29587f0979312b429581bb1e96161a5d8c5c512792e7617881aa971f12b463d47f18fe2344a5c5c80d104248ca441cd870282220a5bcc4591e392dd62a08b71a54a16e48954b4b82860f220bac11702ea00c25a2c39d0746038a5a1c0cd1dfd2cf637b82250389096606780df04b117562ea803a967746cc2c540bf861202fc182404f86120c1402780be81ef03dc05845658132308200ac0150ac9216e00a885a8e070054381410b802a042a3acc0150eb1149e00a85268deb005437a494d802a25320bbc01502ed2ce600a8fae965b0054700400b802a002a006c015001900ee00a803a8baf00542eb4b2b802a4d0248ec01512392c8e00a93609643005468045c7802a171a588c0151c1d04d600a8134961f00547674afb802a492257cc01521092bde00a8dd094cb005482f4a61802a300a526c0151695291600a8c1e874f00541d3448b802a122a16fc01505bd106e00a841a8e6b005439a4a29802a3b8a071c01501c500c600a8030862f165418b4a259046206a508c245100649d24f9c5b90e49269633f8b7c930f428c368858d131a1bfa4bac5b921461b4437f898d2549)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc45d38fe522e115c628b8103080e103c206828916a20dd4098891706063ce498d817f1df215bc0d9437584ba4a5c2b882db06960dd405d804b1f3611b60668f1886eb10bc79d428996a2040c203842f081a0a2453c8695063636546008b571096202476688370dd61a941cb89ea8513145c8ef8b51080e103408184970fc2183c23a846d081e18346008cf1026200c448b85fd09a610bc6ad826505b236c41ba8fc50602313c1448e429ab7145c0818b51080e103424b87e10c1e11d42078cf10262245c8ef846d0062069c1bac27106ea0c0a48bc731122d33c6217825d0af20b6c78c931b123d1f860818517080e10bc206840f0c7e300467887e115660c345df8659020a04a2678c5791d0d2d460818517080e10bc0a18745029218fc05f8731122e1a54501cc01115d245e32d83891bb1040e28b8407085e103420790e10da6356c2b7879f18022d440818e391bfa280c7db8fa8820715bc8708c01122e040c3f0cfc500f246941058ba6820715bc31487e10206414248bc42f04ba4a5c1a58d6919e2062c48b4d5b880e10bc206840f028609742bb9297180235a4678818b122e4ddc260815a96a7097472f823e85c74c4c1718b52927324e49728d5b21013fae98d83029fd33e9473644978906127424b83f69fcb0c0448f427181c2033c6ec83b104e20c0a7f1c40718013f864998911125e462c48a4fd59faa29627eecaad156a324c5534fd99c2636b41a18c489faf4c541814941980229e46988c871c1a2bc234dc69b1281218e04a8093085e236460088629283024c21788d9112622ac46f88db180225027eaca31139e3f2c5484d539aa629ca70bc56f1cda39fc70b4d5393c62ba45768d53149d39fe2328aa895574a4c53e48f1a6f62ba2301c5f10c3223c43014aa9955a39fc52f4aa595522a945554fd388ca2ab27cfc29f0c1d38e65378ae7149627847cf8aa08a67212495a8951102614ca105c20b1c713f461fb80e11e311a7606680cf0d393f362d888091e3a219c7d34ced86fe0ec2674d2b514792ace559838919d12ace34e8ced120d2abe28c903500f206d24e8c6c713a1195e32b833895532acc5548aae9f9301e412b81b29f8f1b6c8244631953618c454c859b15693f0e31a800506153efe08283b088af131c22b46319536259455a863114791f862b787e09f7706ec2474fb79562199c55a4e499ade10fc7244fb394d62e7a312c62506193ebe31f831b0d2a3a82457c63f115d3eae2b785d104363a127d2cfa31f4a2a827d4cc87156934c66008d3098f7211c89c8c7a9f4f29bc5728ae724e22b7a53fc6c7108e489c78e881108ca29fa703d2051f464dec63d4a3f947e106420e8a1e953f06ec4b249d18d922cdc4e88a9e9b430c346d0830898f72ab45488c7b157d34c65378a4b15c20eec698408b8b621e7c0458847173e204485a8a9b156a28f454c8a5f00922592584ce6d1c0e385a52dcfa3139b240c5d58ae892c31b6c3708b0912c2296c04c89cc9c0f381c7d18fa513a12ece32f8bb30cb13e96230846515153e8e231846515013e86449831511553e7e6a98ae08273298c09c89d89a6329bc66c89e096a7086c2e88b531a62329c62881ed12ce260489b896a83874e940e14f9d85fe01e494e4f99926a24c49af892e9f2b2b0c55a815913013e46499890b126a23e44a08936964f09745934f8f847a3cd27c5c3e714a9302e6058f34964f1b1c4718b269653097436d88e91651386670c8e470682314a7c4c5f10e4d3e16217825d001230045c34f819a923dfe0bb865a9efb2bb456a859f15793de61f38a309eeb037479c863f120d2136409884c9edb3d744b14f65885e1fc46008bbd99e206345de4661a66a146c07083330cc13d8e8d99376969f10bc12e8b4f177a06546b44b4f87ce08a253ac8f9121624144998b4f14e9002648589050776002447c890b125e24cc3638cd89ebb296451883771509056e004893311f2239c49a89371256199c122815a9723033416b4b87972206540c58b86972333240c68b908e4f1b1c8a3449d893a1c9c24180e118493d2e31d932725a219f49544f4996224b127a0c02d1e293cee00489169e73037406583b09e6b0f9c4ae4e75977a129473a49178ba2245c7424edf89424bdc76f4f339a4e240c57447f19266239c48d8923121624bc48887f111f13cc68c98622951b181c481846915193cb626393769cfb39f45504f278dbe1b845344f2595ae167c55f4f218e6e072c0184f198666376278bc9651532297c5408239152d3c562639312825f2ac449a897f159e04bc53d4ee994d64ad454b8ab512ca2a646a58a5e8c9f497c88d864e9c7312fc32f4e05920624ba6fdd1e10b19351e6fd8934831f13140c740c992f624c455380c91591343e54780b512f501f67458d0f1c0a351c03e8e389d672b2468c8aa694e31b845384b9f973e2b9a3b6cebf04374a4410d876d1c07165c5614d9593d22bbc53d8a551562354c5794cbf9c060b847334b9f92f22b1c537821f1495022e578808b14a52e6e5cf8b9a811743940454b739dd2294a172cb7305ca301a648c4f90a351936759864d1c69039615b80e4990729744db40c58d62144c285838b018a3654071405f9cce351471a8e87197e017c63840e5895a03923bbcb8d16e6129460680010eee07ac6414c8f83820fda3bbcc8f094a) (q (ReplayFast.packedGroup 6 0xe601f840700720a7c145821300720a7414f8291078e00fc0818407081a103c24b8109010d083e73a8e6c810f10bc600863f010e32a2084cc4f08f1021e73c8bbf21ba03fc17882fb18a640247438de51c8e021c0758181035206842f383671ada33d474581090a92083c7fa428b8d2a1892109c10300720f1c699803f0db1059e9569050807300fc0818407085e059c15f8c0107921a5418d8db5081a103c20383bd05b204641a280391e523a3c1808e4880731a5445785fd063611645e0803920ee3a0c1cd8eef18aa39ec2748deb1d12179c2f68e8d1ade084c0ca8741089a1c441b18765066e0a2c14683131c350d1629e8e88857f0f2401f82bf0cb20b2627d83f6857f016415f845309ba11ea15fc03f0206103420382bf0c7e3524238846f0792328c5f882710db2211464742bf807e10341e481490286328c05f8ab304d71cc432d4167807e101c2178167007e10342038f9f0c7e0f24135849d005e125a135c42f18022efc1038e8682cf1a54600860f115d00fe01f840d081e101c1358275053e0a74309879f057e059c22c847f0e6e11b45b94167880e103c206803f04d609d414f8613057e0a740b38032857f1e7c7d28cf11a61059e135829f0c261e7c203803f081a12ac0b3876b05e21b4c3b786350cc625020b3c26b080e1034081803f068a103c13a829f0c2612ac227842f09ea4c141e386610da60afc3b787370a222bec1648fc305fa18841c68167161d113e3cf8b731f66113c73f90b28cc3101c2178103180209ac309829f078e103c36982bf0ede1444330461384d60f1c0818c3b0a8641ec203840f020600fc13583c7187615042a18c01085e0e6c2f68613107a1a6e97f8c0a889f30046788ae115ca1f2c573434581a6035434d426b807e43845eb826b079211e422c879f081e101c5d3873716e64dec7d9426b879221440818bd7080e00fc600840d085e103c1358fc51e52139410380ff192217ba135d0e10f3e10342038a790bba103c16c8953030204fc86e84e51f4a4cd46d68bb918921b8c0aa88610f5e34ac38a875f0e3a358c2208257032e17b484f831d068a09ac2278eed1cdd254e08c90e105b60ce4597805109ca3e944a94b2f85b60ce40a68111107a056c7c849539fb22cba428c3c9081a103c428809509562f5c8708407007e3004217811900963ca41038f4309ea03fc098851b0da61dbc4a9873700620b1460a83011bd121461e4809509562f5c8708103080e00fc206840f02322144098813f0da6310c4a9873700620b14139931f0605254e3cf8a7916e63ecc859885715521f7c8c9895298871e7c7038d3090a3300421786d310a12f5e01f8bd718860f24651c1431e85310e1e48407180210bc3698143252e14f45de861297af00fc08183c902863d0c2b38407180210bc0a18851a52e184c41ecbbd0bda2e1a309cd47126510de4de93351ec60a260aa85e70b1900fe0818407085e10342078d49274e0a2401f83c7053a3654369876f18020afc10584bb15f611fc2888661086e0b2616482f101c6059e0b38bd6886f101c217803f05220a742068d95081e300486e86490c260b6441e82ff05f64c8c21b8e1910a120f62038103274e0a2401f829d0da610346ca876f081e0f1c15f820b08fe43747e18d95098229ac600842f0c42196c76380dd03c220f44bc8e5f12c920f63bb85ed194519862ba8d5b201239d215fcc01266a13d428d909f01fe0afc0d581b5030a05fc2f3802d26b50afe23c842f1f4a356a01fc3c9080e3524217840d180200fc10582bf026204fc018934f058a3efc1818f29034e37a21bacd65087e38fa15fcf43057e0b243b98fbf06e90afe7a18feb1a1500fe207840702064e9c1448c010bba10bc20684791b6204fc0598df5189219841628e6d1b5a00fc16c81a50336069c6b18ceb17720c0c15f8f3902aa310a330c0b30cc21dcc317865a8cc3192430982d91bbe20f419980cd0cc120f67ec883d1c2537d69d38fa49b634e9c1448479080e30042178fa50da6356e2ba8e6c8513101c20682890a86356c1488d95165a13749814d9581362f1c32f4d5b87920a260818c3b078e0524203840d05120b149a78d0a9a37292c1f3892e9a173efc4e8cf4306050a260ad865b0ee60ccc98a80cd1c89056e3178621017d040e2068103053e0a242038291067229e413a842f1802056c4e88e39109233c44098d271fa5056e2068103053e0a2420382910a2e477c1e38275081e150c22c815b0a811e264be895f12961e244c0415b9802056c2bb818119e22b9c5698671235533c653c8f1c82b7342c0ad83e71be9280e537831513c111b653c8d1b1a610a2628b8103053a0a7c148840d081e101c1448a0308da313e105847e88db437423691a496af205435d87df231d280e20381030a2e0a248ef829f078e09d4207924f15f630042a0842f0c7e32a4501856916a2174410d8e8a96a313043928d032529280e12e8f99032235b2144c29f0522101c217840d0da62ecc2608a6b14060a247d54a03878e245e26e8542892f125c76f47e1a6062c447e8410382060f22312c42f140515c6272862901fe2ce21bac6250cb50a263d28e5f147d040e203842f02060a245a883750d2a15bc18d8c011d110dd65a882890206145c8ef8407085e10342078375026204fc2b88fc500f23ca40d391a50416) (ReplayFast.packedGroup 6 0x18ec2878fa508f239c2027c07d0072103420380b70f3e30040558a791c72211c408804f1fba354c2328f82809f101c20680ab00fa103c01c809d016e10bc60081c31c72013c31d83c904ea0a4414e930501161cdc790847f1c2e129c14686b10d0e325a055c407081e103401c807d013a02dc600804f001210bc7a5818707920a4414e8109140243742728dc5097e00c405582ff085e18c4081897914de292c5738ac700922b4a081c4651ce102ae107856f02d64a9c08b8b43164102762038009013a069c7948c01085e3f94743409d878e00e404e80ab0c7a45c46d040ab813a101c206803900fa0f1c6008009027e10bc3cf80ab14f2040a055c1870212083c055856e813b101c207803900fa0f1c6008009027e04c4027842f0c760c241628f210da63eaa027c09d00720024083804f0791041e207809d0012041c66681b4820f103c03e809d001215bc666855d03550276207807d001200e4203842f081a0f1c09f80b30a5e1e7c04e81a700f2041c60089610372146407084f50d023092083c479085e18ec7a5929d263e3004584409d813a103c2068009027e02cc03e8039080e10bc23c879f18022584083820f030e06e66988fa50041061e241849d02b700bc9624107880e103c206807d013a300423c8009027e02cc1e38039085e15bc055842f12c21e7c081cd311cbe3f72055c55906ce2efa04ec07d0072101c217863b274e11e4600819080fb002461d8009028600e46718407085e103c16c815b07920bfc77e82f10d6213ec04e80ab0122024c06880d3163a33149d285d30d3e1924600807d195622fc43f40ab8012050c0ad8407081e040c1e482ff081a3f1492784d30a6206042178afb0a82041c0d48c010155027600481430206150c01c815b080e103c1e482ff1dfa1374358840d1f8a493c2698ce30a62060421786871802070c57d8c970a82041c68181a90ba2086c6538d6b013a31420adc0090286338c36c80090286040c2a1924f19c600e4206863b0ef20f241898d06820700e40048143016e338c206840f080e040c61d815b1e961b620add3031b0a10bc49c8c0105c5040e0a18542809f3bf47ce400980720024287804e815732a4629809d1ad9013e2038039009e02dc08184591802103c12e842f079209d4055839b02b502ae2178c0116523c744974009820602ac0c3907b001211e48f6829f1b41002601c80ab0426013c0dc800884270a7c9a681928013040c0c3907b21e24c0c0278fe3081e097420681031b0a02ac01c8407085e36840ad8b2d258a00220c3c103009e02ac01c863d08f2061c0dccd330db1061e0278103080e1034600840f1b0a10bc12e815b0072013c081863d080e103498190f100120f2414e8f4882b71a6c0c34103807236640ad804f0072101c20781b90206143c600842f1fd106467d28e708207101c206815b081e00e402781b90a1e30042178fa5209617b46248ca11ac6064408141b9885e09742bc8c01194a39b46b4819111c6239c23281e903de244c484848f1201056e2a1804f881e056c01c80ab078e01640c98161194600e405583c702b601640c9804f081a101c0dc850f21e106e629e813700b2116458886d9180210bc1c08bc3177a4b14499937b125d064e31e9171049d013e0ad840f009e05866bb8ba6809f056c83d815b080e0f1c055842f081a103c0c98da1061a013c878838f0e62058426e865b26ee29e46008b271d1e2aac37187a104263ddc730866f11ca19ea0c9c40f080e10bc20680ab02b611646008b2716520f1c01c819321e21aa435784dd06064ddc398865b173e0086424802111e1064e29e813700b22c449628b4f0011056e7a18407078e00e48dc815b081e064c16d8d77023202ac217844d037215d424f820e8373101c1e391b9081a103c13583390372143c28a883d01620afa0dcc1111f2606e42ae85ee84d7368435486af04d60c0a226ca27147e1e942f88465147618020adc40f032602ac203840d1aee10bc2bc8c0102b612747a1820e832702ac0c985670db1064e01c83c703264efc0a484071f3610bc6008e870aee15645df41939e86101c01c844d078e46e4206840f085e300412e81490156437422784e5095611b48a28193170d11b64998931145e24da227d22117863e12226cf430072101c1e3840d06cf1aa432d877305171abc18141938aba15da055c0390c76101c206840f1e9602ac0ad819305160f2414f850f08f10a2e20783c700b235dc2824193880e103c20680391e9602ac0ad8c01085e0a2c0c983c9068b145480441938c763bcc20684071e960f2413a850f1f4a3f845dc819319410a2e31d8ef3081a101c7a5840f05b60ce408c8a790a1e3e9470992b51551056e600842f0af2097453a8f8f1ad102ae01c828b0156056c83d8d33081a18ec1e48d070d0a34cc31d90b9062718bc7e140ab8516101c01c8c01085e150c203863b1de6159c206840f078e052494b93bf017e3e6c05587730a1e20f415fc8f9125e24442318fd885170a2c0ad91c30a810a3631d82ef093225320adc40d0072101c7a5863b081e0f1c02c81370a7a4e9c9df804f02b63e6c162886300622c44369846b26ee4a5c7b2428ba38614fa0c5cb2d1fa1061e0c38191031631e20c3cc8d030e3322109c9eb15e229f47e58a56820707bc473408784464d5a01fcef90605))) (q (ReplayFast.packedGroup 6 0xf2414f840d121d25869118a3e921f25844874aa59c0a24c2000cc0d191600020aec6c902ba245253cd15b1e62212c54c8aad15022a9c410920a947728ec4824a759456292c4e38a431a26294a51dc90b077628ea1b4cf27147a2a645538aa114be042492a83bb0f420da20aec6c915322ab40ae8a81095a2c6a530cf1b139928fe78e8d1a94772444498891b122a17c42918d3a8e1b24d448889311236248c49589330a56165c3864a358aea11e4513cfa51d39287e123896712e644ec4b54a0193b2276c89d89de851b0a344e349d79eda097479a89d3848e2f7a083cf791e6a091c6108c950132041a4e4c57509cd09662dc8259254a162c6888cb285c73ee417186fe82430484000891301323d7216ac94b12fa25ec3968978808b170c16a8a610089262e47c891111ce2f8449549098a8616e4484430795de2a4c52a8ac113d225fc5678be314f502c68c680f71f8a02c40598307019a006c16b490f921e150c32f847d098607024b0c90f0a864c0c878887e866f2a2c5638abb15c22e3c5694045a6ea04640228337254a244a19bc2d5167a0cdc2f48c268be71b1c37188490f42204c7ea8de309d617cc57449598dc21b7453b495393ca4dec4f04939926a23e448888e7072e02645818830921324e42c5417b82f624224a0cbd91f3d24962378f9e90f73e2c49a407d8ea201f21bbc88510f622ac45283771189244e4e588f9138e252c1bb89da921f0074457890f0cb2196c37d86f6921f007400d86930d220ccc264865e921315cc5c146fb9db20e0c216802f0df5240626186910cb123c62ca8fc691c722fc92c8c9084e30a7c1e48f9f00b2103c2038271028604c48f684a51dc509c614f83c91f3e1b4402c852f1a92103c6cb871508de2fc464780cf1f3609c201fc6910d2614bc6a4865f0e62238c065807902fe00fa471c0e31762147a01fc03f036523262378bf0917f12d406f87bc915f1bbc8f8865890ff2c4419986930cb1218e36686d5001121460188afb05860a2c5f44845802e1a123e5d1c51e111f260a183c9249e103c57d816920fe144c84d81ab05e20bec17f80c507bd1e9e1638f6705dd1e969898169035617b40d8478f999a06aa294c1170a520f7a3bccd490cc11dce0b4934b022d1d96342866102d2045c1ef8b850456262c7bf475f8a1e1a142b78c9702da06c23a0d3031e9106be6a481af001a0f7a38ec40f1a920d9494784e88e2f364459692c485df0bbc17986b0806b174401a469ba58a2c4429f82071fae1a6a31ac2c30ee64b14588865b0a7e081c31a4715879204dc20784071e822fc41618273065a1c22388c6590992037c0e291d68e130d948eb83df04621e9a34dc30309360c22342c02908fe2802330c20b006118d635480050619106e92c85db0836300a252c7731db24c5425283de898f35249bb84c7098a00c41618273065a0d941ef894702da253418146318062131c32f46258cb6024c96e80308b9b0f1c00489a512ea1b3c33f8cdd081e261c2749311022e162484b8cff119115763b9867f13a20e8498a802f0ab9168633f8cdd0cb2196c2038f2d130e13145f885cf065a25343c780e281434a5c6bb82db12ea26944c3825d0ae617342d08519172202822b3cee70cb107260048291081e07242b38621258a1bfc5e38ed905c6037485182ff063a4142310c50f0a161bfc309cbc71db203742c3c5d32145159e14889a50ace131c962456792ea337457d8131130e173455741c98cfe159c2c38579258a1bfc2618bc701ba072476c86f68b0f143c2b74579a55e4b122b3c9750add15768f884c90dee037c0e244af99ba261c26285cf129a12bc07140e7881e101c004867f0cb63b6498a80e721451566203867f0cb60f243b9812d834e04b4181453185864504282d31f04e513de163931b228113a678a8afa894f0e2c1c1865a894b251c181418b881e050c2a1818b20fe078406e8f18893b33147a080310cda30ec5a8930289333d0c24bcfbf0619123e1e481430292082c5f882c3090718fc05f444f869613041e4829117651136334920886cf2a9490489c913a649c44eb4365a5ea449c2c641b993e606e21a0c4e7079201149524313946a287c4ac81bb0b0d09ae1358ec88603051c9bb42e38e5e4c5401792ae837316e47a0858d0d9a18fc0dc82c5a66a05520dcc543182243c423e80dd1e720b5c5fb40a188f23d0c05d8bad117a24bc357890f0372393c5e280a119f107c611e81f0857f16542c5428d87ce23e2135c30f00c5093e8d99378848f08f4123897284272b845458adf15ce4cc456341c38db61b7c56840ab8f3e2e0c5ad80ab122906e65ca8d79094a35ca0c8c53f17f241ca0b0cf95126d042655689d514be3f2c51e410782422752081c09920c503c68c986db12a102ae299892e813b14f40b0408b81c20b5a03eca7b12fe295449a8ab111ba2b3a027c92f15422b1c5378d5f12f100e649c87c8801300e405b808b0db2101c01c807d009e3004217850f08f206442078407085e103401c8009009e00f4287807d18020604045856b013a0bfc18080ab0791039e18e891e815715ac2178f29123d027623c809d177e249427b8515074203c204ec6a105b211e4825820f030e13dc8448fa5005e00a46248bb90672253443080e71c2638f438b836506821c22045c407085e00e403e804f1802) (q (ReplayFast.packedGroup 6 0xc6c34a863f0906238c6e68c751dca14f471d8ea1068617fc4f289cf13b2272c4a5823913b5130e0048143081a133c307853d1192238c16182730436174412e850505664b6a109c001008a0f2414f84c304251c461b58abe842709d47d282128987011400083c9053e09d42a18459042729ac0ae81af8ab2084a0bdc63f16de3f32000c04500121034138817b035e00021eac21b1d7106be3cf81191f4a3ba2078ceff258900060228009081a0f241488711258a09c40bd82750e820004016907f0992037c0f04001808a002420683c905221c449628d4904e205ec13a874115f6130c00082f107ba06c41ea81aa8003078c96284ab04ea46343a087170eee4ec4199865b1f4a24b403c8f81000205b40d74001835200044c080f112c91dde13a918d0e82061c53582ff0eee06c41ed8fa5041e3c742ac47778e8215bc3bb85ed03551dde3cf8a6b10ae1f540f18741030e067c7d2877709aa258a3a0ca6b009e3e9478e471182f60114004840d04e20f2413a8a6b0d371e7c40488491f9a219c40993bd12063e9a31ac6c721890b1678c80e1191d05ee02280b1078e05ea123c2471b1105ee0228009081a0b140588149028604dc0bd86350d3517ce2d18fc68ab3434c573417b805e0b0c139832d02f61c42162c045016205240048143081a09c416282910c7e12be0738f19019a4c6c92e42c58012103424180e785860b1c78c40b18012103413883c905220a742a187410fc10116367840d008a02c40a180e7058a02dc368879f04b225642f942c5858a145a252c60f26ee47b458842c58da2039c02280b10286046416284a5060d072636491932211039e20686d101ce01140588131028604fc2ac867f0392196c3128731065a12bc32c46fb94e6298c52c8a6f0cea297a2e6cabb11f62a822acc0e70162145c162c5b9058a1632073c6d101cd06e6539897b15920d5c52740e7808a02c409f8143026206e45fa937508f23e942e6867f0392196432d85590df61bdc457802f01cd21fe42b910b0faa1354547470d94de105c52545cd8c7e316c2b28d3503d635d40d281a31b9d06e67cf81b923da21fa058c6d101610b565708ae515be1adc8e9425995c229bc52593a913c102c605882590ed20b543cf8959081a11e47d285cd0ade0f2413a93051c422aa429986b794062b822e6c0b104b21da416a8fa508f210342dc83c904ea4c142c584ab09fa170c52d880d102a1e5c3ea84d51fa9170e5708a6f13c22aec56f8315091a3872234c5c314950b5601c854284b302c420682d5016e096423483692326299c8ba446995162b84537897914962b1c4f08be315750b56058840d04b21da4533879f060e0da416a884b0f2e20847ea8a750b8611a48858a7306ae2b222e1cae114de3f2c4f04337954e17dc78b42598162299c206804518761da42f9833681631b440588259008a168428b40b18ed2096420680450b4202c42dc83c908f218fc8c68fa50aca162c6568c5b03de131484f8d748163011412c85a10ed2103405845a1881a07241e440b19f4a11e431f80b1195a316c2b281ef03da35d469a825103c115964bd896712ca01b44bc42598ed2096219bca8b14de25e45258ad3158e278404c8fba84b310341e48291053a150c9818b11020f197c32c8693178d02860d48b431df2241a022c6d1020e09640228573081a097408c9375066e0a3479a8f79048e1592022c107008a09640508c29026e05249bb802f1622473a19bc25d1315096608380450142096427385750b7230a40a4858d005e0b140aa80dd04560b5c37b83c702f71aa405f4107881a02844ac833704ba020c2b987691a3628ec0838fc5016600640bd4337808a028412c83c909ce0a7c484857481831fc412e8a67048e0cdc363884b143e280441080c101322a4c5478a59050a2a42267c8d9110a22ac44988ad18122312022c6d1099e011405085a1081a04649ba891313ae1fc22d0c119053e14bc386840d26ea275c48944cf808a0284206825d051a1da43f88f35048e3de404c83c9231a4c1460b83e714a60c54515415d8d8e2982022c40d0da201140508a670be6346a022c40d016e028402287690da20572252ca6714f23cc435b8aad15322a5c5408a5f12ca2aa45e4415d9aee133c08c8307252e057453c4045881a02dc0224377891a3ac2022c6d101421da494b9375053e299c307853d194622fc2e186ef008a02ec99c8938808b04641bb804483733e7c67284530cbd04869cf884a814317341e381b9024211f42e685a105b6103405084a50dfd173609083c9081a249436885cc924b06e423e85a18c7e28d223ec29f1f3e365c1e441b9824210347a08cc5124a11f408c9375026e2bec36881b90dfe1cc42d041b983720974146898b1e6a274c7bc447d924a04847a083c90a860a7423e492582420a7c2978f9f079214f41a085168abb3a0424688e48243048408c855d1aee2504793879f009e215c42387df10223acc7d18f828abb1b4409083c702421034492867f0dfe157432c4925824204642068913124a4dd40a4863f147e368405f82f50e62001a51fc02f19ca1cc405f4925824210349ba8119053e14bc4928f9f04e2244c29e88af117e09744eb898a921f3c9c3cf88471022013c48180c882431b4420683c9121e463414f82751e4e1e7c4238811154a3cd4090923e921f) (ReplayFast.packedGroup 6 0x204c41387a105aa042423289cc806f013c1e4811900022d2c04e803f051a01ac3708959139629ec0ba84c10fba1964385803680d71e7c42488470dc61c2c3ed87af0f420a240ba830100d623ec560406b80d6091447d89d91482105c344406b95aa277c523806b04d62b5a180ca3d04d60422146c001009e1cdc1a085b913e6069c7ba850902aa18cc2c742858fb61fcc0ba82850513259447d8966850b06e418888fb156d06e654b8a99225a2a6a0baca5f11f6298a04ec09d007e1e7c79386e30f4206e4793856502ea23ac2328a5f147a0d5c54c423f837208fc481897884cf1c3473e42478aca1e7c79388490dc6204c3d0823f8372240c0baca6f14960d5c563409d807e013c0a18b4b04ea30ec31f8001249e127c793854308b23c744bc809d15a61c340f0822b16aa42f201fc04f00020a7c6fc8769023204c40ba803f12b2183c22c92b519d2297c5538ab1155a2aa420b83bb0cca248201fc9f309822df42b7803e82eb013c0008df9053e1da43078bf502321164930817d02ea3c9c42386e30fb61e84084818da32614e20bac459025e05cc9308bf502fa04640ba417d8d92297c5538a971532123454f8b1e82eb3c9c42388570dc6339c3ed87f30f42198c32c865b09560c3c93492550a7249f4189412f92fe2b0453d8751156229540978ace82e7271c4e5894b13aa27644ed8417025f3cfc0dd872a813b29bc4bc8adf158e2aec0dd848d1a7101f64bf8935047a04ba027c6d10d9e01f40278d1b013a15cc133409d809e01f4000817304ea0a4404e8737198a2fc4041409d9a361b1c793872712c217c408c88e5013905ce027807d079205cc18084fd04ba18fc2bb82890aba3a9a0b9c07d1a360a347938d9f106e3b2c43d404f80fa05cc31f857516d206340278e5f247d05ce03e800102e60a4431f8175047e1cdc2dc8bf1122e162a0bac1730522000403e863f02fa08fc1e38174847f031c06990091aa105f606590091ee905d6927817d03c205d20b9c07d07920524241863f1e8612641608da080fb1b3c000829f0e8a01f443d8173051a000414f874504ba15d412389590792046411f89590d92212c41080d7157a298c1428abe848f0a7c1a583c882e715d414f893b048d01f6000829f0e8a15d41a08f2702e601f419b8271247e032436484378cca339a19bc001053e1d147cf83c905b613745d942898c7e15dc6c5427192fa29dc5658aad1abe24ca133c63f16d22d4a123c25d1e4e3cc411f418d8b72139c3de82210b1905ce4e389cb1296275447c89db082e2372000c40f000102c618d869517b606340ca8d0d1c823632055d2bb1fb90006203800080eb129c1b24045830a05cc6fd4001808a000401cc6d7001100060228001081a02ac5f380b3007202c47d2879f00ea04c4138824704ea4c141339312848f09c405580750072011400080b1081a2f9c1448ee5016616c49bb84ab09fa091c7d2879f10fd0a260228009000202ac01c80b11f4a11e41388faf00ea1e7c2068be701664ddc66284ab09fa0a241ef8185128e05b42c6830309fe2532144c5b106ca0e0c43f824684e302ac03a8131008a1034000803901622f9c2d8827104ea0a4434d86250cc61a0c5e3863111722354467848d0c0509c60558075026201140048001007202c45f3840d098e18fc27b80e706ca0c240f8c94707bd01d60228009081a0004055803901621e7c7d28be7016616c41e482750d3607c498287a704ce16442c59313030a1dcc1ef80e107420e2c03a86b105fe1e92133c5b109fa298412341f1801235241e484e9052241fc0eb8169081a4b1426281f1058e0bc407185150f1d07c6004871d07be1a0c7f9865a81632f9c14f87690262129201cc001008a050c01c40ab808a16c4058857503e211e47d280ab023235dc24f8e91256a084e54b848d154d02ae0588045081a07c43cf8fa508f215d42d88001079209d434d88570faa084c055930518f61adc71040ab84ea15d46a484e909aa12ac2c8858b030a075c94a85eb068a02aa109c79f151614cc54041f1816211f20d7cd970c1d02c6000804500121034058813726ee06bc7b185ab0426099c16383dd07b23d8c9bb84ab0232377421b851503e22ce2133c70901ba0a22123ca8b12f2278455d8adf0d6e02642468c3683e3179c11a81b703e21b1c5708adf15ce156451741f18b62215c42587550f2e1e2412384cf03e24e2c236424795c22b7c35b90f48427331400484e90e2906be00080450012103414f8271185211bc30740b18002011401cc3c90162150c14f803881831b245548b3e813b29cc4bd82671591000602280090dae0004022809d053e030204ec001008a0274060c5c3098606ba04ec52f008a027400082130232444c18d8a6b1e620cdc6f5409d813a0f1c109409d8002011410980c10a5e050c04e85c3048e086c2e885771d35091e022840d0002030429785c3013a1c5c9ae82468e2f084c0a181490a2a3e6c14545c3835e29ac36384cf1012206c2318a8f1522251454142479dca130c2e1409d8426050c022840d0002030429787f1013a1c5c10d85d104ba091a38bc04500120004206821302920304297814308b21fc4651828b07ba0f6441e84c30ab1133e54a84f115d9130e53580218d8e0082145c28b017d030602282130292050c000840d098606bc08c93750182)))) (q (q (ReplayFast.packedGroup 6 0x143c000864305c504864d389ab1346165c09040c98726032409b8347062a1e043f587971faa3b249348a471a7a290209cc9a7136e250c4d1898f132e2f8c4cd413787ca294a090c9a7133e250c4c7820d132d045e4d3899f128637844cb40519e4e25ac4b1895f12f625744be9255095a0142073c0c5072602c406483e51462290c52984611a5d03265398a2b14d2296453b82b7095a02646eb80f7186103167048984818326dc4cf898f132e0c543648120817f26dc4da8985132e1d2c00840b7856e026461540b1947a0f944cf40ab8c8a1fd203ed24d0a8501ae260884e80a317dc5e5403f800219fc01b81cf187200fc310801b0c863b4201bc67f052e196c01b89010c250116609874c807f24342bc40378c4215e201ad2830003218c203840f0001008620c8be4803f29ec4f4875119b22bba004c46919fa0b52000c03700121b5c00f83c7003e046401a802100a200dc004840d0b620004022879f047e211c42587db0fd605d4144806b026204fc01f8f21058609cc05887ca80d716c43cf88470fb605d40b080ab0832188c06b86c3027101162978050803f00d4010800100a200dc004840d0b620f2405b8291053a1e7c287801f00d63c8402281170ade3342035c84b1d9a086c01cd0370f99007e2d8879f0a1e212c3cb8ecd0d0a1e9c12e857302c2007c7908045022e0f7c0db86c5018a1e2417f90bd0359007e13880c90cde007a01ac035078e00d4010800100a200dc004840d0a5e1e7c01c8131027e131c3428bf50cc200bc1618273065a143c86e8851192e15bc2e8821b128e3ca411a8cdf082a3ddc4c0403980420144297879f006e00d4000834b0a1e09742b985d10436362490c88e8806b00840008051006e002420683c9016e0a4414e8685030e198401a8765058e0bc43af40358a1e2d4412e85750ba2086c752855d1b11008601080370071008601a83c700fa150c22c806b187600dc004800101ce01442d887c90042233a01ac07d006e0024206805100020f2c1e481490286328c05f828b07ba00d439b8cc517e100d616c8bf50a1e437412e8577006902fe16187ca80fb00dc004840d00a2000403e81370292050c3bc8291058602fc35789d080fb0004028840d07920a4403e84c1258901f601b800907920a4414e80010a86116413a80e7081a16c4035807d0cc23c74467407da0fe05a40f08221173a14a2035c54100020144287857680a300dc00486d700fa0f1c0ae8051006e0024035840d0a620ce42d8879f10963b347d3831b0d2a18fc0108e7f1c75014601b800902ba01f4035831b0d2a10342d8800102f61cdc0288131027e053419c80310182224c67388da829b0b0c2828273060602c615981f080a30c6c34a85b105b615d419c816116d6372471b814d00a2012c63980b1068623e20a6c14d11e24d8a0bdc03702ba01f408c806b081a16c45fa860f08b249840be8847109621243ed8ecd0e1606341b38ab082bb01f41e3807d006e002400080e70292050c206863f09060b1c24c40e7853e1d1203ec06b006e0f2413a829f00fa1e7c2d88847109620447668f331f4d01f6035803707920a7c13a831b0d2a150c22c817a80d700dc00486d7000200dc004840d00d605740c5807d02623524073820b15f613dc31f8fbf060901f63cf81190b620d2c03e8847109605843ed8ecd1d6643ac3348ce71dd9062e01b806b02ba00047cf8f0308b20d2c08c8bf502fa3ba20aec0010012103409b81491a921de41488745091d01ae2068001089e01ac01b83c9053e09d44878009079200042068d4901ce082c57d809d82d214a2035c03700120f2414e829f052210342a1863f00d61274257406b806e00241e48291081a0a7c31f818b095d00de20686d10d9e027408c8037000201ac4d2895902ba02dc3cf819306da096204ec26702ba00dc000806b134a02dc0c9879f04b21cdc2b783c908ca09d414e930508fe02720c9c79f12b2297c51e8aa9024102764ac8e210a662aa2035c06b0232099c0ae8037016e1e7c0dc406b82ba099c0358037016e16841b49193013a3c9c8ba415d80d6000401b81430a8605744d28cc507924c14289850b09ba11242c58c970b8e253437982ef07190576000803700d6050c2a184591bf2099c0c98f27079209d40ae8a6f12f22b1c55d88d315a5064e00083c905221882035c001050a00dc4d2806b0326346c91f846512b20082142c06b006e064c7938d1b247e464c8ba406b806e064c1338d1b000215dc03589a50a7e256422c802080d70a1494b8267006e15dc0c98d1b0d8e0974793806b0dc61e847a180bb11ce24141ab8922850b020c133c037047f143c000419380020a7c38f8192806f103401b41b99e4e211c1428856813b2b1c55d82670b2e2b4a035ca2b07ce242a01bc6cf006d013e79388490dc6204c3d0823e806f1b4401b403f9e6206e201bc037078e00dc13a8001013a00fc035804f01421b844ac895f14de29b42608c81062e162a050c79f1092204c05086e30f420a34180890315d50c06481897b149e278c56a8417072e34b2146ca4b04d60962050ca73120629ba027c06b006e09d4000809d0e6e00fc02785410a8618fc24f80a108b204243708b3112be091453641099e3a25e456f8abb15a612345b090bc80d700dc13a809d007e013c0008c3b13e61e7c4ac88490dc6) (q (ReplayFast.packedGroup 6 0xf2227bc6db09c113a68e48a1689c30a0425744c78502130e78e91d1095d0ebe08280e30a1a0eba25fc4bb184912be3638cb486e7203c1b991b11ee5129e3318ce6894b294464b412d8a7e04b42a1449d8a82126e18283090e9201e40de83de815f102c09e863b05964efc36683090a824a742a180af267e06841d0934b04111266161828f06090a6685b8d3480bb0a6402e4077858e357202ec07700b9123e669816d07be49dc0d940a781ba037c34f405d814e0504239805c890711ac80384bf1d75080e049820288ff038425d84fb184911f6716853e88db01f49c84469882a3eb222ac1bb198d0b8617088f6889f30cc30b8c6487ef39e430b8de484d709ac5be87a10cc60fda09dc57702751126878926a882f0eac61143f790de3f021f3c6db14e10df600984128523168c148436d848a1b7c2f143698ada08d21b3c07901c50d5e20c836e86970c3c48c43478db6211a1a0c5f1102220748348902866f02642568c6a862f17c414086e10e4d0c4e14089dc862314ac2ad43078be22712180c6c91a010b9636e8c68843f1b8410f42e38dbe485a16dc6c71f0d0b56363896885931b7c22a42a98dc223aa14fc0e10e750a767189164852314ac2c1428d898a1362145c70b05131a8c0b084d4850b123463042718a7e150c3ac857684cf076c716425985860df2123c65f19ae196a11fc32f1efd08d69bc85410a7e114c614422388de14fa106c1b5277206aa0d6c1ad0a8507c67a98dfa83734cd40ee41b188b23b020d6c0fd1851064e3708998831713045be807307ee141c06f858e82ff2df4377872482fb08b4071417b84a2095c0bb4175836a06c4111817e82e713041648b7c82c312ac3318658829b1aa42b3414986de0fd209cd315093504de540809913a904be1f28a5680cb107c0dd806482431ea43a5411788c23d12084c315010d039e6a4807c8193190c35840c58196472a060c25d11c2362a004c6d1001102fe06188bc817313ec27c86f6816f250c4cd80991309002620380088157190c51340a1826204fc01840879716349a03ec6930d22038a028c3e5149d00262078008809f01345da40098d9e0022022c6c9109100fe85e8a4680131b3400440378bee02e2004c40d001100d60dd89a6803f0b94473401193b2026454140098022002400081190f1a00d41f28a3d003e28aa01ac997133e007e37080d6802300240a180348013000401a83c90012004400f879f006e00fc060825907ca271c5278a2b116a294a01fc001039e19fc01f89871d9e173c026817f063a06aa01bc79f04ea000401b804f01421b844cb83e5145500de3cf82d304ea463437d86e11092204c01b80ab15622a345724037933e266c4da89b10cea268a00fc001039e09d400f8037008a150c26e9312808b190c0a689590eba05849138136803f000461c81cf04ea190401b849f003e150c989845909822564084401f9872127c32083ad05a609d400f8bb521ae03341d68641003e2ed47e2857108b23c9c0844037800201f200fc1731361004600483c9006a00041538011003e00dc2b78cb7030a01442c6806b063a0112035d08b20a606d2028c001017e05ea01bc3c90012004400f803700020b4c13a803500a21d348c6856f196e06140c58c13010e4592028c0c1137a014201bc67f006e2df40be401f80220f2414b800900020b4c13a80351bf24ca48c6849f003e4c148b2817500a2150c2c5818b0c120c7437786b1020a2e8a028c0c501921d3200fc6ff0a860ccc30493b0802300241e48275006a00040288df9016e02fc035801114f6295455883bb0d92007a008c39907ca271c5278a2b0022294a05fc74d0f1a3c9c05883e51d6e291c5088a42816f09d405f806b024102ae1d683990e9a0f9405b8a2b147a09143708bdc80a3145c004c3c9006a02ac004850f006a0f240558009000230e40e7805112ea45949894051806a0f24055800900020b4c0a489bd018a04e46c3879f01ce0142004c00105a609d41d686410012045c4f9812f017d002613a81171b0e064c004895914fd064e0e78107098a4a940ee80cb0a3505ce363804e822f09d46c3824681570f2401a80ab0a1e361c08b85b912ea16342c58af50fea45940168cb303ba06ac0658fb0822f05cc0008d8705a6045c4de80c501ce2594364805082e7143c0b9417b852e00043108959136e26d44c78985132e267c2fb83bb1f961b248c990de82e700048c681730b7225d42c5930509fa05d60ba894282e7000408b81391309045e0008d87054e0a5c33f85790cb600b4154817b2146033406e90d702fe17ac0d540ab80020f241698035075a045c0558645025f2ed428890d6815704bc0008d8702e616e4055858a82e709d418380c507320f9409b8a4f002228aa097c0011b0e213c0c9884f075a361c16981ad0c8a182c5da845909c203ec86b812f02e6032c1ca81e10f8e1d320d6cd870156213a08bc3c904ea000408b80bf817e26e208bc001006a361c1e4884f022e064e4f980aa822f0f2442784ab000200d46c386450c16116408b418b830a16420bec67f0cb619640bd84c502f903064ca80c1130905f6066851882f72f1c7ad8332816f277c5238ad5016e2a220bac9b7130a265c4cd8eb5062a026461b4161934e26ac4d8894313461b1c0aec245227505363979307203a041498585868293) (ReplayFast.packedGroup 6 0x3e0a165c6c7256a0f0c29942c78dc23c4212cd20701b5089e70f90c0825b102c80940af8d3a33b201dc03b025a143c01d812d265e1b442b685fd0dae089c20483a5049e143405782c705960bd449e83050b2a0be435886630b621b1c7e384ce815f0e942fe80af04b20c2a057c5fd015e096603c8d86815f18ec20486d10b620e946c38119015d089e01d812d04b20b2c16185fd00024cbc368856d1b0e0504099853f16220c84113430582da2fea17ac5db26b2038a12cc5fd1b0e01e436a86d10ada096429f40798dae1b44997856d000201e40d187490bde0f7c119850d0626176a12cc5fd0002112418191c50752123c071927b044d04b601d812d04b21b442b68bff056617f436a8695063618fc75e42598da200ec09686d50ada1b1c2fe84110c7e361c0a0813305ea096429f845916220c1419081c310ae2024885937b0faa20dc5478aeb05122ba2190c2c70ada093c59d8a510b6e038c1ee8fc8860b15b400085fd060a0c2c13a80790e920f7c18981c31e390c4e1278b3b0b6e108a17ad0f10a7d09661c785fd0d8e14fc22c8b1104b2070c885883115d509661278b3b14a216dc5a2412d807604b436885fd265e1b542b68bff0586361c08c80010c7e127413a8259061601e43a4853f07be116417a81c30b0d0bd69ca8173084613a212cc56d17fe000499782c30bfa1b5431f849d04ea1b5c1c78f3904b204141d88ced01c24c6c29f85db0636116475f90311d3109662fe863f0ada4e540b98ef506363af2096c6d100761b546c3932f000217f42b6863f044e093c29f91b3167604b42248a510b6e126c18682c706cd089e0e18530825b15b4000853f167611242db849b07ba0bd438181b2815f00042eb830280771b440968313015e1b5412c83110dae04cc0a0803b0642102410d92050d8e089c2b3884b1d9a1f3476e849686430e9420480011e420a3c16183030e9209cc1ef832106c90c4e368812d015e1b5412c83110dae04cc0a0803b0bfa1a5431f831b08120c4c790828f058612641a8827286231b5c24184b084b304b401d8517015e1b5418886d10dae10243638001240a215c403884b1d9a211c3c883a5026604642bc846b262612ac12c8e0d21662aac187837904ea090c1b0431189621b5c36384091e8215941888f2709e112c60998759021612c2057c6d1015d0c465418a8912c6296454285970621089e56b8af112fa2afc565822714ed159e4bd8aed15aa2af45398ac9044f091429581bb044d125e8df898088d71b1c2b281c30d8e212c3f584f10b1d0c4e2e8876c85670a3c25840af825a1b5436b92230d8e10242d888572216201c0578ad484b30acc2ef8ad6825b1b44189803b00021b5436b8497025a17440e185830232050412c846b09b21684019446b83861b1c4258ecd108e1e4410d846b0af20de453e8aab1f8d09662c1811906261b5436b812d0386159c12c85c389061d6212cc0010bae09622d0c4590a51160e36a812d0a8611640e180010a51159e01d85a088d7070c363884b0b063b341408578825b0c4c24b803b0daa1b5c00085c3028200540968a870ace303c23584bd03e319ac272412d8d8e00049028849102604cc0a081190dae3c8416181f1025a175e13a858683e3116429e89cd03e209d406e8f088b870c4c36a86d70002150c22c8015240a14a22b3c00122622a1c01882c319a64a5200ac72516fa018c3a38c0f045a005224bc31300761b5436b8001092e170c08c86c70386161c42582751d9a159c4ef89eb13d2276490989e28b8700ec18984970daa1b5c00085d10d8e17f40e1821b0c7e212466088130b86240c4bd91bf15a9170e13a83c30ace270224bc6d50b8605cc08c80010bfa18fc90285290b0e116413a853f0936069c16384968b871b5c00085fd249e150c24f84590c7e14a436d8b630b574cb457645a18002104a189c6d10625163e5418a8914b2258c8968a8489d34dec2fe84e912a5161e36388491026240c2578a14862700ec000858f26ea1b5429886db062626044f58a9504ea2302298c5290b0e14c22c7c03b00021b542c745878d8e212440985291206161c23189ce8acb159456a458f8bfa150c22c84491b0a14a4189c6db130228744f58313152914a636385292216278a2c3c2810bfe378c4fa4579943a28244ff836b13dd00ee208803a8acb2b241ad8abc815f3df42ef403b8da202bc2b2803b04ea15e22c1c9d913d6276c63689ca8af304f47aa8543081611644e589df13b227ac3038fcf06d500ee7aa86c713be27644f586db0b3e00ec4ed91fb226d00ee7aa89d913be27ac2cf840b00761b544f4852113c515c65bc85428acf17442fe821b0c7e372c1408a1d1436148450a4565827a00042a1840b08b216c436a85288abb2bc43888a7685673c94578403b827a150c239856500760b0c7aa85410aba0acc7ab827307be4c7c8a1456582d22fba159c13d0a8611cc2a093210b164b4c01d84b9058625341398303056606841ef455d96fa1d1c39286810d06073460785d6815f1b4405745298d8e47248858a1489d3256427440af8d8e14a40578f550816277c4ec89eb0b623da2294c0010bfa04f42248542815f02bc294453188c62a3a057c001027a1b1c2a18459081616c488591c9015e2852294c001027a1b1c2a18459081616c48e48a1b0a0b0e5c418410f821e))) (q (ReplayFast.packedGroup 6 0x11949bd8a170dc62f442bc87a10d8205e4993834b13dd09fe183819305ce09fc1658a1d0d8e17f42b6840913de143c20c86d7049e27fc89b8a04832700ec1658a1d1312286c0c983578daa2852183c03b0596262450e86db04fe0b9c4e0827d06ae4cbc183435780760b2c4c489c104fa17f41558a1d0db609fc3638955072611144fa850f075a100a183cbbb13f50b2e165841107810b2e01d928d060e4a0436d82ca860f0d5c183827f0076453c94686db05ce1b1c2fe856d0812143c36b824f257a44546a587b6860f00ec946830722490b2e23282ca860f0fa401d86d50dae26d418392bc86af00ec267914f251a1b6c1ab803b099e4a3436d827f05ce15b4263435789864a021a0c3150dc23b4c21c8cd884ff1b441a0840904fd085620c859b042a115213fc03b22b209fc946835700260d021abc9ef08321b1c4df89fe84ff1b441a084110682102401d9159251a1b6c363835721c6489c404827f10ce13dc1b8435780760dbc94686db0d8e20243718357095d0dbe8ac914f251a09fc1e189970b3210640db81bb06de269a1b8c37d25790dbe36392390b190d0601d83710a8a1b444c489c104fa4a341a0840b06dd15c636d86c71da616a47e3436f8db609f41c986c713de10643fd8a1719023b4c433836e8a8b1b441e0c545081600ec26783c11432438a27bc36b132d0f0601d928d0db600ec26792630d8e320427b86e306af219c1e087a107d20d5a2a2c03b099e498c2a286d12519151636d84f7239246c42a244cf87d226121a0c6db138228243638955244e215c3938a170fe61afc2f88a1525a24c9c33e84ab061e368c05a834089870494270437186e2133c2618567881227ba261c371007649bc50d86c71c550d5e4cb835712310dc62678411099e130c204803b0ace00ec36385451092211c13f88130fb60dc2261c03b22b2133c204803b229e130c2b3c6e10f6d130e17383e90d8e1b8c3ab8809100600ec4cb84c3134e1cf408c83c30ae1130e36388570fe61b8c3ab81bb27563bec1e192bd0ad2130a1b8c371133d133e267803b1312270413e8a1b072a17f415586c7244e320450b88370d4a198c1d68b3311ae2122267c5fd00760aac93184ce8a8b12bc94083e9024a250a298c6db0d7a2b0c1ee8ab489e32754092894a899f0eb409084038c8e36aa1a0c9f516fa2812173c03b1c490b8642f843b1ebd064e334834110721a9417382e0823f1b6c0c9403b800200ec511811e87ab06ec85242699e3a1c9c2f89032826b17441ea411f8dae1b44201803b023e1b54134813488e721a440e894484d31024287800122461b6c29841358076000436a84e9026a000401d868d04d20512201c11f00761b543688001028a2164370840309e2143c9704403a2460514363846b0d1904d6000803b099e051489184e90d1a1a5409a800100761a340a2866f09d2047c2fe840325c24e5431f84a1111d100e33785f11b0509a601d8001224609a409aca490b4604d2134c03b0002448c33485f104d2360c9704269a2461c942ca8135891a100a08fc13504d21b5c01d8573000213a4189840b029e047c58c80d684d3000401d8269026b1b5c01d80010daa11cc09a801b0056102c09d44738dae1b44239413589d2051409a92e10a53118c33c84ea826b13a40a2848d0aee214c09a817104ba20b424f8f2288e7000401d86d5028a15dc23944e993fe0fac48d44738b621b1c380910a828b24c41f58a14826b05c409a8473028a1512267d121142d11a647c83eb13810c4e92d891484d3216413486e11cbe27ea134c3eb10b224543708e5e807700ec23486d506261b5c28788ad11aa035401486c70bfa42b445c8269091a118c5ac910a862711a401d86d511aa000444e88db062622ac1dc86d711aa22e401480d5215a236c2f8809501221b1c2fe863f060e123446f8d391d4634942c088c48937118c9bd44698daa1b5c01d88d501aa00a400090ad1172232c44e80d501a2005c01385fd091a11a420484271e9a0ac42ec88df0b3e36ea234c5f10d8e22ac1dc82c905e90c4e04980910bfa102421384051e9a11a446f42f5998a231201dc6d105ea102436a803b00020c4c55a8aa713f6275436d847e8627119429484cf0d8e0b2c36d831313d50bd6368803b05ea1b5424d84e9000211942d8857889d316c455384f109d1126e36886d50936159a2bcc6c722160b2c50a456780762ad45538ab1060e1b5c54b42bb857621522b2c523119911fe2f8847e8aaf47744ff45338a464652274c50f150112c620c8669092d126e2d88e5e892f353c90443218a463132189c28106250bd636b82f508ca126a17ac6d100760c8425886d505ea2b5455e8aed14263cfc43687d91006125a258c4b10da22ad2258ca9b152e167c2088965048a21d420492ba8643126c36886d500020c8417ac00109620bd4267c6db143912c636382cb10ae28244ff8a131439126e01d86d115362a5c3638367156911fe1408726860f0c1c40f881d10d620e4113425984b20232051cdc508fe028a24cc05321b9125e55e838f15d9123e29190e901ad120e4248557190d11ae36d84498cd234121eec7b113010ea62918857109631344038ecd13020e3e2cf85e10dd9089e334822686cf167c36d921922bd0c863639265062714cc35c86bb1a7e1812182c6b90d76252217ac2cb16ae) (q (ReplayFast.packedGroup 6 0x28543c988050fce3d8435a8366819311cc76e40b5a18646fa053c3e90422001406480a7141e262450d86d10c7a01544aa86d7143a1b6c4ff859f016a430c7b440b5a2e227044fe826904e227d422c85df0ef64e8a053c6d10d96029c36b89bb06ce268a053c0c9039e1b5c36a82cb04220cb402a83550ade0c4c3658357016a4814053885702361d5454b896715060914644411b8d9620241d487191569029e31e91710e3e32f4018816903b637ec21280a726921ac205ac63d02f201542b786cb0a5e005430582750fea046c298865f061e343c10c8967016a2a0a10cc6cb091a32c47b4821886af18f40bc917106ae0ce41b7837b95862af453192b7157d0dbe2b783672562389c57643578c7a0054951435589e2131a1a1c657258d073e36b80c9059609a43658211065a18f402a934d13fa45c4018827108b20d0c89885b1039e16542c584ab06aa27645418db712cd0d562d883550b3e26048c28a94839f1b540e7435593d60d544e5434388d2448c970897110590cb63658af306ce2b02134d37108e215dc8f3854325e609c40a0826885971b2c36b800515ce0d9c55d40c985961b4450286d7143a27fc064835685971b44165431386260974416814f214d0bb69078a9285d70a8430742cd8b2e149476a42cb8d96084416581c30d960b3402a82eb217a2602175c6cb05d60d9c36b8ab685d71b2c0e18a20859b1b2c57983670dae2b0214cc92705310b2e0e18005158e00145108ae681934a2c3f480c88533326414c42af96922d1c41842ad8cb6285a14cc47123ce170c2a14211842228243688add02f61b5456a4269897a00ca132ca97155a096455342118da21b5410886cb143a2854290859f0dae27fa108c211047b278c0848aec842311ac4f58ecb072e20fc41888070b62102c7de8980839f177c81b88050db61aec3f38aed1ec22b0a0cdcda505d60b745d78dd52116326c62083431c1505662cf815883271b24224417b8d9611aa0bcd2610c1505662ef886521d5042636d8504819321b43f38805071d01d61dc8419049100ee158926b0fa1008636486cb13f100162fe803b02f2001401380171e0a101c455800911be058c2068419082e224a002c6d70daa05e4206802102f20f1c01d817900120b2c0028021080e01d42d88d870bfa042413a80c880eb05e40108005059601d400484070b6209d46c380c98a1e09a203ac03b02f200242078021080e00d432485fd039e09d43208121075a0f0464f8bb51f8a013462382af205a3b3c1328dd91c220e2c06e8e4703ba410c694403584da336a010c00502f2002401d85fd080e05942068035021201d406680c90042190c03f8210804300844c240c9859a056203ad19d1ece032201ac00502f20f24098840d02ca2d2c203840f0596002401d85fd032608f401a8f1500ea4c4c26284c101420f7c240832d1c8205b40cd80e30bde190c7d2810509160484728403597ea0a64017832d006a143c9ba8481055a05ec3218fa518b635d469a919d1bb61e2a156cc2501924c1c26440358c8204841d68ddb1a52250c01a89968533198498a8333070a032403d423d8bfa00ec0bc82cb000a064c0b283c9026210345a58407081e002432d865f04e613f458885010062198422b8bf5083608f406686830a3508f60c08f1902f617bc3218fa5233a066c6ed8e231bde0a6467d419382f200141e48b4b0596002401d85fd19360f6466d865b005e0b34001817b0c862e9c2878fa5275d013e479804f1285001636a86d702f2103c00240ab87da2452002c00502f2103401d817900120d2c203802104fa02aa0acd29905a20dec0644021937626d44db89970cde0082084c641010304841d68306800b05e420685fd0d8e00ec0bc80090596001408c834b080e0f1c04081091fce064c0ac803b02f2002420383c701023f9c1a585fd0d8e0464084827d059a190c5cc82ed1b563d1c9868d4d087636ca0c9ccdb02b3190c10841098b6223cc4a1823d0a1e461c4cd4081869617f41b78121075a064c13e89bb136a12c44cb400582f2002401d84070792103413a834b000a0204055d227098502064dd89b5136e265c3378108809f268c0ac899e800b00ec0bc840d079217f413a8407059600241e08081009e02ac00d826d1d9e15d43548005197d02ae156805b0a1e15d4055404f8c820eb426782ad19b6013a040c179079200ec2fe840d039e101c0048455003609b40408643176a407498691d6899f006c1368ecf176a1a747cb4455855a016c2a143c18b621152165c179081a0b2a1b8c3ed12210d2e1b8898485971b5c36a8179081e00ec16582750012101c91385b108aa0f046cf872710ce17c41a58aed1efa0e4c2b843c19296277c4f589d910ee272a165c6d702f20f045a583c90232002420385b10076100c263827d0daa0b2a263c9df13d6276417089d487831b5c1e044c387da24ca22acf8913690f060bc840f0781100e4d589bb133e0b844d143c182f2002401d83c106e2100c13e8c8110ce0fb449b892b12360dac4854403880e05e21e0c8e10d8e26ac4dd8bf313450dc61f688f886df26e41f68934860f1a54183434b8aba2b5a183c31b1cd10b9e5368a6306ce29f2165c6c70e4e211c35f85f10fb614dc553427fa6ea06d20c9c6411b5505e6368830708220c1c1658a1d0db61b1c0c9827f13f6) (ReplayFast.packedGroup 6 0x8419e80ed15b619c420c8f1281db1b9436d802100ba003c0ac8ad5142a3df4076415982b205ec50440ed8d9640da02ec00506de03b402e86db000a2aec5508523241e2a2a076c00506de03b40a2856d000a1b5455d8ae50c7e2b7c24686691d4e2f5475e40ed800a2b94569836f000a1b5411c405d831600140a28abb03020b6402e80ed0d9a2b9c36d8a0f12f20c8455040ed8da200145738ae515be2aec0108409000a0f2c5078aa114de01de29180ec80bb1b54010814500ba15b45ff828f05660b0c0028f1f0c7e1b4403b830915ce2b8c6c3819907be09cc192836503c1062e208802081db123433492710832219c43487990fce20743ba904d0a9e42c4076405d804210440028ad315762b9402e856f0daa18fc111848d26ba3a9a02ec00506de1b543728005028a00840c584090c520172111ca9d12ee400450541e1957625e45378d4b158d062e55d8adf04b22b8202ec2b300ba0c44927803120fe062c0f0414584461a34010800f028a102436888592246106431542399576056456f4223800a1dc2102c48d022d049e2b6822318dd00863688020814f148c90740218dae081401080a704724a3495f86db024e4cbc8b690c309a24a02093c021024e081402a86d5105e4a3436d81210c8a20ac86188308473008471242058da21b5436b8021014e049c71292bf22ee4bac11c82050a1e45b411e928108c248048f993a2847b143428a850f0ada307c2f7816d0916176c6c3853f0232104c22c846f08ba08fc0db8dbe847300840538e25251a1b6c8bb92eb040a143c8b6823921863994940423984ae094428680e30bd617b42098423047e154c11c82b907be065c6c3423984b6361a102c3ad024220bc32282ae832b268c4dd899b134e0a444db4193930a250c4da89b702be29741028c06831b3d6c8bf860f005a3d220afc9430132266a096c8f3128626d44cd848d01320652093c021000a1ff2084c60f05fe182a010c6d70da21b5401081270212029c861850f025a057c4ff89f5143a05e629186db241d057e861812d00aa057c4ec8ac31506259c36d84610132049442b91850cee1f7c25581b70b2206320afd0c3025a015431e852f04ea47a436d86bd07b904b602a863d209605e44ea8a970426259455a8a81026e2c343718757025a307421f844504ea14ba096c965046e0c740f98c63036e168c2c68a98824f1b54368812d021227ec50e86db1436064c50a411d891a188c2478847024e04742fd85f90fce1bf4131854f0e7216940af412d8da208e408480a7015f430c057823d04aa2bcc36d8ac11562148c575848d063e0bb49ae81730d2a0c6c6bf843f0876396c73d8f3902590c7e57986db15822ac42918e99245108f657986db15822ac42918c4d12fd02be861823d015e05ec56140af815e070a189c50309fa162a13fc43b1911070e246817b156a397454a40af84fe430c18f825526ba0e5c24680af038605cc20583128387070c41840af872e19a424b843b1afe02bc6ac431f863e05cc902831b19cd0c7e96a81c308d626046268ab484ff05ec4f542398da2042489184e908d21a340a286690aea12349ae8ea9015e0e5c72a41098042029c08486d50c7a4d34415917102f227f4637803109d211a40a292e1091a1b4402a9123105a412c36d809908262c2c42387e718c2152c52485e722cd042636a80a70212270450d839713fe008450a82390ada4dc44fa932f12aa3b2c04c883710721e0c3e7881d0692135c06d830f0956197c50b4239821227fc50a8a1b138208e43688a1c8473123433484972412105420c8839106a21643f3881d063e152c076859514920ad42c681d922ce475a084c6d50da204220fbc6650bee08e2084c0a7004204242b69371265e09fc36581f715e626044f585ab152a0e5c04c883126ba2c320fbc6cb0db60d540fb817b15810d564f1850515d507de36586db06aa09fc36586db1092207c0bd89e915260264246894515de3c0c6304109a2461a340bd814480431b5c00280a703ee00840028abb02120dbc36d83579542148c4a8850f1f490426002810883ef029c0fb8005141e4cbc89941f7800a0d5c5078abb12f207dc550836f0a461b6c62641f7800a283c899897913c23c7c053856d0da2143c5738a8b0db602643718757071e07dc08c8540871f08dc21d92390bdd0d5e0028357004204264f08ae502120dbe3688ae686af1b540538005141e44cc2b68ae513c20e5c1f5897915763c7c56f863f091a0d5c545827f01322c5c418435785b20f2c0b88bff093e0b0c72c8df7093a0bec801826f179a319471490cf10c10d564bd897f08922602196cfc501ee463418643138636430c2d88a1d15862bb455a8a7d15e216ac29183b90bee0fca0cacc1d032a2dda083c60f0982041a0aec6df02b909fe7e280f504fd09a657892b102362bb2108c63d22e21c7c66141cf89824c4a053c6d10dae029c1088adb0daa073c134915885972894328426995ba2ae436d8a09000a2b4c31e885304d247a454d42698c7a45c456e86db0d964d344fe8759006241fc89881b714da08663da884a839f029c55c821115b62b5424691590ba2086c0028ad300aa18f40bc81cf0ade3a920e7c63d12e6277c9a6882b01662a2404c8c62823717dc67740a78da2029c1088a1b0dae0014507805512aa28744ff859f0daa))))) (q (q (q (ReplayFast.packedGroup 6 0x4c34625405d936a268c05b8284809f00840038407003e046400480010e8a013c0988dc70c1e191428784590b624ad455a8a9b152e259495d8c3c809f1d1408c8009081a00043078b8908ea15d402f810f0222143c201825d015602ec495893705c2246a00fc021000e002402e801f009e143c1e4829700021034203918d024e09d42d88081010609d42d8809d01822b0c0538a9481831b242d888570fbe0e4c06089672402258a060c6c910921e141a686e30f5e11145418a5901ae10640f78440813b276405389ce81072ad42d8896515024aec4ea813707261114583930d160502064cd899f014e268a027c05d003e001c01083c9052e049c206840700120004322804f0f5a0202027c0070042007c000864500120f2420684071b8e013c040c6450101013e0b980350139007e02e8021081a007c2a080830a1e008400083c904ea101c004834b0b62013c05583710d920fb447383930889020e206800100bf19141d681211ccd007e2ba805d0042001c1e48297080e002420680010a864ca4304847124c2017c4e1801f25d20f7c986912700d70e2c358401f80020f242038009138646340df834b018201ac2c685e901060fb400f406b93864634035930522ca3cbc2f68193112a130a060cbb50bda020e09689a280d74ec476380f080bf46340df8275075a017c5da8cdb02420c1a02fc11f069604844cd894302be2c54222405d81820084003800900ba020c1e482a7052e1034203800100d632dc0b68169030a28a41ed8dfb00be0334076810b260a174410d8b671c66350c74283f105cd042e3058139260240d448f40ed9f6a325c5a1820c819b0024304813480bf0eb4322860b197a0b14982805e81830084003800900ba15bc041c3c9052e101c00093290a8205640b48a2880bb008400380830ae609741e48297080e00242068001037e017406689c301822e8480e9003261a475c1ef815717d6042c4c0841912bd03362b9805d037e033463e81bf0ae6097435780ed07be2e8420a88e111ea23bc43e88ec81db3dbc48f40cd8ae601741ed857304ba1abc48f405d837e0eb432280c11742033467b40078042103400280ed154200840048ae71576001c36d811901ad001e00280210002278407680070012101c1e4805d136209d41f3879f12f20e4c222850f151503b6010800901da0004203840d1876017600289e100ba25e45738abb0ab22b4c1c986ed048a3c1a02ec9a1135224fc4d988771325001e010840d0042046c000800700ba00141d6864113623ed45da405d800a00242038001000e27841d68641193641f47b780530ab23862003c005000227841d6864101da059402e89b11bb6326c0038e0f016501761e48119000a002402e411b804203b40a18d87004203b40a18b4b080e00041d68641001200142a0854300b64f8408d8bb5035206840a2411b9342260c4d489b3135a26bc2cf84b281db000400289b107da24ba02ecad315be2b9c2e68abb15ca1fbc3eb40218042104436a86d7033203b402e92bf02364a04976848d0a1e39748b6419980ba046c94092ed257e00143fe86450c16062e22c8e4c82370014076811b00ba1ff4010856d26e20664368818b0812067c2f7850d0d52307c12982310916176c6dc847c833f0664976935d04a24a3495f848d1bba47d40cf84330ce60e2c18e865b1d5a19bc871419fa51a4afc8fa85a30a1a0e9c2ed8e57087239da0ccc64503174b046e840ed8042004c36a86d100ba03b4976915900424a340cc82950315066602e9159257e4a342cf92ed091a00842ef8f0d100a200420a87e71d9a154476e815721c633541ef415982b205120c5d2bf0b3e177c40287c10362183a066c0cd01c2147a0bdc48d200905665a1819f05a224a20a2c1ab17460bc495c83de82370174712410b92e625944c08ff912cd03b600287fd00bb0084009805c80f31ecc7ac8d1880eb042c1b0405d80ba008421a86d100ba00143b8802100ea2aec57386db06ae0e9400280ed05860a3c1818d870a1e01e2076c56d265e10245ff897921a629bc12787f9158d01d6010805d086a00141b7800500422aec0028ad30b3e1b940028ad3082225e412288750812156202ec145004203b402e811b143601d4174845915822ac429182c712a101d60078aeb02f62bbc2fb8127268e0c3c368832515e60c6c03a8a7a8237046c010805d001e0a6c0ac818b00ba066417480208333008408d819908b2017414d800f02b21b4455a920523b905660ac860f08b21b6c0e191dd154d070e861846a833306640c581990042017417484590236003c0f081c3154e10242918c5914e5070e36881c3143907861748459001e10243688ab503c216c44a841998042017400781590042017417484590236430c007819883c305cc96a41998db6211c42588490fb63b343858f3f044e2a9a08dc145004203b402e800f02f6049c9a3830f0da2046c0f081990d9627fa08dcaed143a2bc418d86cb02350786010805d001e03b40a2856d0a7e49840bd86e508be1a540cc86cb16ca123450a4199804205ec007845f0db6120a0bdc2b3024d04ae3078459091a04ac13240ed81da05ec0c5c6d1158505ee076802100ba003c0bd86d115d905ee010805d01da0ba422c84090da2287453e8ec10f864192076c02100ba003c0768ac102b327fc0bd8abc81db) (q (ReplayFast.packedGroup 6 0x4b44b68589252a1ac42c28405078e0df2096c4f50c1607042dd9220821f043c851867f09fe047c30586b10382173c4b641238c7a1dac218860e821f043c229860b023f18f408ec005023700248a5410f8996480c28086f6821700149414107828e04f406640f5936e26d452e894e8183001436c40a9a55e3ee2029c053020e09bc20580578f8a0cca029c107018202a413780f50146006402d804d00ae014c354840f05560bcc7f984e50956144c2858dc50126102c19980dd03ca0824130810b021e150c942917d22aa490c3899246821f07941048261021e17542b7410f800a05d2085c6cf243903d608380c1015209bc02a8609081619fc07a8ff326020ccc3678c7f0ded041e28780a904de041c02a863d081e102c7f98f6b258e4c141a186f712ea47c2083c0a3009a015c02980f9081e466408381230aea00148e64107836a033207cc255081e033600291b48183102c98240a9881609bc1998bcf18ee4c12051c26f0562000481640459152028c0228a55015213045be865f068600ac0e740a3808a295405489a514ae25740518a470812004c1148c3d148102a60228a55134a028c523840b1456011452a805514960c8c4018560814701142878a54808b02a402286a1019a028a054c6a1008a03344ae840b14561b84060845914961b1c26084432216293a022c6a1098205fc022833f0c1e02a4205810e808b05fc02280a392ba102c051404588e228f4364817f14ae1b6c022803e81eb102c26080a9020d033652a80cd02fe295a066ca4b008a1b6c372884d018211647c18a4f002b1b4c00a40c18e8e1c941168595036e130445284f91b8a03e4071809b149e148452b80090d2627b432e830f065e128c515404581821304968804514a903064f9850f02e501160608045019a292c36386cd14ae102411486e314561e8407a89ed0eea41340dd830f00c6290a07ac40d008b271c1cb80c1008a292c36380c71da60c3c253865a808b03344e380f5008a290c203800914ae1a8400083ad138e0e5c114842f168244dc3698a4081eb27b4060914b124e18e451e860b024a116495a40cd801e0332060c6db018102ee3608148814728ac20789ed0d96295c37080bb0b2a028c81b8a468177103c4f686cb0dc216340db8218814716542dc8a57045248ec0518a3c808b00240228a57010e101c515404580021a8419e83ad081e25744c783950012101c2178229008a28c44488099187d0116515833d14ae1a84260810f0089021e52986670db6021c51e86c91a09021e529810b0cce0c540438a4b017603d4518833d0146046c3be8057006612ac32986b31f19042e3338315010e292c07a8a3108b211c40858a3c810f031c043410b8cce1b6c18040bb862a199c52386a30cce20dc41a879910463b349b286e90d8216542cd83fb22d6290a022c04514621b6c307874508b228f436489e71a0a02ec52140458db603d40858a53023628f423080450fa60a2a08dc3ef067a046c4f686cb0e8a28c408e895d265e46d208ec6db222636da08dc6a10dca1b6c0008121075a10bc1148b411061043e32f829f178d042e35084d30a2d03d6333831501ea0c5425584ad1486162c2c8875b036e219c3cc882307a60fea07ac733104620dc6e940f1964a03d458140ed8d962122069c40d138d0336206914a818f0a0413e89ed0002263a060c6cd14ad02ee3318667015f2df452940ab85020ee418a8bab101a205c3cb87871c020fd2051d32f081e46d204ec13d26d5023e04780011412150408c937115a6027440b87950146004c4ef40a3850200141e283b7148d02760478001141214fc22c937115a6004c7b989de811f26ac04783ed1255023e3368a0907c60014523408589820cfc20580a9014501de81f8990804b17a48774017818a4a6a003c0c51e01001636a80050002001c00b80c700fe10341d58d490012035406980d11bfe1a7c010c095012622345cd88d8800b1b5c36a8007000a233c6428021086a18f46a48025084e017e06a8029215a024c46a88b9013a35f2012c007190a035400288cf0c7a3524069869f01aa00a485680950126236446a83771171008636a8007004200946a481810796017c03b84271a4a229c861808510e2227446a88b911664b5408e88c480ef017c0038c8505b206041e5889d00ee1024057407791b6227446a88b911be22ac03b88b280bf001c00288cf1a9233142b6922b265e017c21388db11b2235445c88c5115a22140fb88aa80bf001c06a80d10bb612d2012c007004a321436a8007000a233c6a484350c7a017c0478427012615bc71a809d9f422362047c00700be00144678d490c7a0354069869f1a9202540478093012215bc02a864d1a8a31c49d2888103d6362a02fc007000a233c915800701aa031c28c40258daa001c6a488d511b222e412c88da8043008436a8001000e035406980d1018e00946ff91d70012058a010ca23000f1b5c36a8021081e001a00fc9b5136e17dc0ca4007803e00841e3800680bb267c4dd8997136a4b2c4db404f9f8e09a2003c01f0042001c206804f26ea002420385b10232000402e81af027e1834322860f031a4d747ad8c3508b20ce49bb81c912ca084c5548137186d01762069375080e00240008b4b0696183c29e926100ba0dc41f68393126e246c49888e71216123420c80990336) (ReplayFast.packedGroup 6 0xa8c96f86d70d9e10bc089876b0d9e0004203806b012a0a8c36b818725be10bc0898609012600d403b820e806b1b3c0008407012a0a8c36b806b006a4b7c2178113052e04e40498ba0812b024c307860d080e103c354814d25ba1eea049c56b0199023e08a865a80d74c6469b4039880e102c09b88a90072101c204806b003a034c04784b90dce024c17e80a10b9216e404a86f3014612448cc8b430c4d0286203806b01a6023c049863b02a5024e069808f00721024203806b003a1b9c25c809504de021a047c0d3081201ac6628039080e0074098850f0a16024c050859102f606dc36b85550a82023c90281191e3e46ec8bd4131881201ac6628039080e007417e82f301264664528859101460ffc354838d192d034e2038a868127439c24c84e480d701ac4639167042101ae2048039052618f4043863d198a08440ed8591080a12e4119894d00d6311201cc0390a5e04c201cc09300c604c401c80d303061c8c6628c9681a7034c28781cb02d60e84252416b81a600e428781cb0d6229448208c9682b7031c525403981a6024c20384090a1e144c35786a9081600e4367872304be056c66286d1192e164421481db15ea0e3417c82c102d615dc0d5853d03e105ae0b88c0482b7143c78f88450ade325c0b584291b02056a01cc50f080e3c7c31d82bf0071034e0498407097213642c4809589b2165404a8405082a1bcc2898f1f08463ddc92340a18b9e060c62240938812228426084b9080202840698131080e3c7c31d85951dca12f40498153207a4a942e7851309ba2cac138856f02b605ae36e8b35142e27941408ae082b7215c81b87df03522ae48688ad282a73c7c2ca84c10a1e00e6902884b1d9a00e209dc56d019904c620381368143102445084c1010e0cac04980d30262143c05041318b9e325a050c4090816228426084bd01a61654043832b0056006c77284b90126137c26e8c9705be172c20380a123b23c7c33186ad026214fc09d8543267604da098c02b0036054c2b78fc718262602050cee5012641e405086b081a7101c26c40a18e6a08c42e5909c810f0cd489e90aa808b2b741228980807b070c002890513da263c0048a570db6034c525840d138e101c600842f14560e4c01e8a53010e0c5452a804519263b4c8d48050808b2d0498f8b36807b00144c7840d138e0e4c2038009085e30042078045007a1b245a08a3d075a37e49628139022501160028a2b12ba00242178c01131e00ac14b860d07920ca40a18f5b008a290c0f181bb1a420b7468e403d800a263c20689c70726101c00488a5007a183c05080590791028630783c9026202845888ee302b60a7c199403d8012295c2038a2b081e257460089c70db6229413a82a7078e11145188df90cc2011451e8a43042a06ec5238b93148205ac01e876281a700144f681c301a6001406386c70012295c36d898f120a103c4ae81c9147a050c2038a2b18020e4c33d8f1d048a11649b58a4683930014063800914ae1b6c5dd41c3830203320c9c045148503360c980cc837f428c26c40eb81d203ac6b041b585ca285a0d8c005092906be983901d14c90076017801d056105162fb866f028906a60028a3707c20f944fb80011339068e332839910e5051618a83bb028905ee5fe85d08097012c0d190450002052a095c7ff0ec2092a06ac85d059d033e363884a80070a6c30784e3001e0a6c0018361000a1cc4307830320f60354288800f0536000c1b080050e620c0c067860f00261d1400086d902560d84009820308b206a407183850dee16e40bd41a988b2171426e858b02f735ec8be816302f64552095c0130db2498452682870dea2ec40d38051008e2e3406fc48d02c50356002829b00060d84067800f086a1cc418180ff0a3d033e14d80030812004c3a284110002038406780df01aa0d84095833b0056077438280470352097c2b78c128353037c0708203161d04ae25d84fb0cb1035614d84e30c1d000e007829b0352000c32c8745086a00040098005092a35ec0958162817b0a6c30784590e8a003c000800500a2004c8be8e4d02c5000e002839d086a003c05e8351000502f614d860f074602f41ce8745082210d40078001035e039c73580d50d9e2c3c12f856f20a203320d7c1a9073a10d400780df0d320d4432f41a9853613743074051800a35ec0288001136906862958728833f107c9504051800a01420cdc0050eb906663658a0c832b056445241938002042a0c6c00522f905b64ae8125147905a60028cba82cb167c7858a3282c700140afc9ff07c229020a8c53d02a105661e784ec82af15ec2e841498d920d9a0a3c005085d051620f8248827f101c7b5413d8d560d3c32d4137800a452a096c4050825044e08784f5026a182c306812d0382114c0898515275a4ec42c68b3903b20e0409b9327018104de2c28115979e1ac2089c1350c16183427a81c1025a4eb481a85190b1a03fc09b826d165a2be40898115027a1ee40d591c2827b1b5c9784137800a04d4305845309ea3cac7fb810f0db2183409b8293052e452a09bc1350c16183427a81c1275a04b42c686d308a6146408280ff206a1f1404a8b2d1a12044c08a8907176a2dec4794135a0ee182a096c095025a043c09b92950aaa02540968135026f4ec4245413589ea182c0e093ad0a82114c306810f00aa))) (q (ReplayFast.packedGroup 6 0x21c30c8aa91d6e206a08fca9115022a549658a588237025405940d3816618dc028863d01a6123475a811b18760fb448d411b87d227fa069c0b30c7a034c08d840d2519046e00680b301a6143c54a863d13760134072863700a20324189904b13d6026461782b70271034e006850f009a0394059863700a20324189863d02362a444db811f2096279404c8c2f056e034a08fc0e5009a143c006840d0812285c11a856d2241046e059863700a217dc3378619103e21ac40d882319c20132064c97d1302259c4a2881b1046468c25582bf0191042e62b8c5d0c2e30b207dcded1d3e185c74940b3816601342c585b9009a02cc2c585b70b76331403880e5000a03ec01693130c1a101c2048f6b129a1ac424586870db103ee02680b30b1616dc2dd8591198a039407d8001086a2534358848b0712221c8b8860b17ee00c207dc01f009a02cc038858b000a179c28a80fb02ce033207dd0d71a8102ce88c80b281cb0154026840f001a143c20885b90a1a2dd2059c50f001a4592041c2a1026d017e026850f001a16e40048883150e162c83b81ac809b017c02686370a1e003402880b30dca0154072897d12c625944b5808308c2468c90a882481cb0134059805f0a1e18dc028800d22b618f407d800501ca2b2c5568461140d03960858a99133e039451e410b88c2047c08d810b1485046e33785f7095a046a08fc66f0bee320c4d3811ba346121c08d882903da460a08dc4ad267a2e5c8d140fb8166013431b80510c7a143c006899b152203ec1de803d021719bc30d91011f8103ee02f850f009a2a043648a850a4a18dc02880b3001a2a4433785f70c7a266c8ad89f5000a28c415b83b7084102ce026863d016603de4dd8005025d02ce08f804c810f19bc0b7405f80be007c09d85ee810725f44b584ad12c501360668005009a021c2b6850f001a15ac306860b01aa11ec96a915b08b209d407b86cd00aa04dc206813f0166020c04040f7809a021c2b5811d0db10136306804d01ee3dc417783890c5e241a07bc0870ada143c30580d508f61144026830b079a03dc00680870ad6017c36c82010ded03de000800d010e15ac2b6850f0c163cf406a847b08a247b43fa804d003e2e940d580ad00aa1b340c186f105ae014468a80f5a2aa490425690ca81e70edc47e40d5a61e1832043c05f003e17ba026c123009a183203fc56d0bdd0136091808700be007c026851500fe00042f7856b0ada4b54006915b000a03cc8be4087810e18f44b74087868a41ec308408392a2020a02fc0f50c7a003428784cd01ee021c02f84350b8a060c19680d50915017e2e2863d03061b34006840b0822017c245408780aa03d431e9171001a10d404380f7000203ec82a40f78dae03d407b850f0b7a145431e86b10216170407186870cc600342df91710002165402880cd024e430c08d92450261046e8618fc68217143c2df8055001a03d421a904b0c7a133406a40f781ea18f4006850f0b7e015421a85bd0b8213344a680f701a903ee1168233025903e628a85c681eb03d400f810b026e002482a82310bce307a07ac50f001a1b4c2df8595026e0ef407a803c80ef285c3378a1c804305b44f6401f803e18f40bb80fb0c6e003428685150d5e1aa4002810b2296046c16982510546101c0109305085e3c3a02ec00500ed007e2f685eb001a143c09a814d003e017429380f902ee1e8c00680d50536103464240d59126221446c88ad066e231202ec01f02ee14349ac86b106b22914985800102d1007e00280cd04a20954006850f029a14340bb801f0dee1ac45e98efd06b203541d58187052e0f1c203812700ba00b479e915d017d017614b8127077a05d4369803500b9061e096844b03bd03560008cbb1299007e0668255001a143c0a6825102264d640bb801f0002035465d891c81ab05dc00693590a1e044c0a680cd04aa094400f917100021ab4939830b033a0654006805104a2143c2e38127218604c409e83e114a6290c1728a30803f2c8c356866321ae03545da898f136e223452e891d0b8e071c00f9117032e004c671812d080e01720bbc073000203340048407077a00f48b4800d18760f9402e40f587ca03d44dd416f8bee0b2c30c416b817a04da0a9d0770c1d053609a858a827b045450e4139800a295a098c9f5143a06d45024115800a4912069c00514a5028e0029240801b143c00640a1881a01ae21a8136806b0f9401e400d801a179c01a405b8c7a103409b403580d61aa402d8d37006a4c0432d86590a2a028485180c081431bd47f9860f0b1a4be2006d3011a92028405180d326b22bdc006865a81a7016c69b80a3214600d406040a38bd6028603585ef0d52028c11980a08147016c69b806b0d52196401a810f01810286980865b0a2a2932035c05b1a6e00d439780c080b7016c04a806b0c1a182c0898ff30dfe196c12386c50b1a001484740958c7a04da039c52f026d016e35780010c1a0a8c98d919c806b016c01a806b8d5a196201ac05b263601ac6a48035266e07640c78409129a0eba01ac05b006a143426481c12302446409e860e80b701ac01a930100b614540398f7b099101ce6a4933703b210047bf405b9a6e001403580351a92197c32c8073065e14540bb86a90c1a182c8a9805b120e170483a907b02de3bc2035c6cf00aa0df401ac407012a) (q (ReplayFast.packedGroup 6 0x415c0588005001201444fe8407018610bc60083f716aa478c13440d386ea10e421d8d58817f1d142b740a98822014a04ac0090096285c36e80d312a101668ce86b080a7002404a804b1056014c36686d100a21b3c0068009003a058c07a810b00c1014e4fe860d0c1620ac0258009198a020c13380ea8097012c0048fb92302014c23886d101521bfc7dc810f131a0e0c2c6812b1939014e02580090dfe46f430791992041012e004804b237a04da025c6cf1a9219fc0048fb923021bfc0b2816f00b201cc029860920420a840a790a100961cbc0b081110e8e02fc4a682fb03660894089416f80123ee48c0811d0cfe3ee46a4863d0a5e46f40b0804b0e5e0a8426e84f50afe2534117811282cb00342b741619dce46f20adc00903190566000818c806b3ff401a86fc82ab00d437c41538c7a20aa0a8c3bd02c504b66738849025a198c3c2827511a1053633382ac82971b6c419413f87ca0fa416c803c8273119418241358cfe012a098c6ef0cb104be27c817c825b183c22c900b02c23412095c6ff1f720ff408741298d921b8a091c9f512aa02644e0411fa65e033208dd18100e1042e2cb8ec50a5612343a741018d8e1b8a01ac10107c2226c00080351115040600288a281f7038425f40f980120072046c5f7220e0232047c08f141d03be14d81368183250c12289aa8117127c250802f011502be05784d30bba1a8428b40af81de167c338841f000a03040b285df0cc6200c3f6912d015e290a077c671083e001451840eb842e104a074c41f0dd5039e004805481cb00144ae403587d200d2038c071199d02fe27f828c817700143c6409f800a1d3204bc00522f1023e00290cc80c300148aa404d883202ea025c08f0c1901062fb8d22805b1c2c3e98463051100961da8d1e803f3b0c2d49208803b001492140198d96215a005c1b1077a000401a89b880071b34001804b00320374005811b2669002e00c8723001603346c389750a1e4a940e6801e8033000c69280f91a4a000c01280cd0d9e002c2dc86d10de2162c9528af5003a18fc00c401d803206ac3b580ff0252183a00cc4ab0d9e198c0d580ff00fa03bc094860b025d000e06685b90b16012c69280032642102c3478019001a146c09484bd05d6047200cc5b90dee4a94115800b004a000c20581c5070e0d8c3688b8103ce361c0c0898d0d9e2bd42c584fd00121b942ee857b0032104432d8051003a143c31f8eab0e7e14ec072804d01d604aa00ed077095645947d2801d01f600b404b80410216018407482bd025a392a020cd57057a306a016c9cf1b86278200cc1ff2549000e012800b1b0e16e437b86d1254a263411586cf15ea162c27e80090dca15ec05f81c503ba2e041c38019005a000c08f804109be319a020c5dd0826196c19e916500a2134c287863f1d561cfc29d804d0fee1c6c07280eb0482027c0208cac81cb113c63a4003817e1a3c2dc858b0012012c006851b0252182c20980030c8902fe2dc800b004a1bdc36892a504561b3c57a858b08522ce407f81aa802300444b3404d8b5e16b424484f31d5d012e2dc9278801716e49b1804b017e261c4f9800b03721632005c0e7017e16e4203804b004a3494391800b0d261b444c384e7040e4d8c080815101ca052c026801b08ee0b5c9338136820315b4382812281cf16e405f86d10dee4a944c6865a817f012c2dc92a5017e1bdc11583ff02a902fe01280bf0b7214242c590770012139c025820726c6080408d83890202157c02680e6820315b481c80e7860604da05fc04b004a139c2dc858b00124594056c0fd0ada02b2025c1fd25490096073802503f24a92012c5b901ce4d8c025802516e1012e07380090b724d8c0258d250e46162c952813126b22c8421486f7020206fc03e80ef20ee154c056870520723f6c05f413181ce069406640e7800a039a097c15900a2294c52a8a4101b62894327412d843a13bc2a488b72479048e31f8907026d039e06686cf0012039c6c38051031a058c0369386823f13746c84101820216e437b837f0b16140409140e78b72162c2dc80e70dee4a944c6865b019a047c1ff8b3c823f095400480e1085232cc01684cb02d6104a073c00d0a02047c34c80e70199048e42d92a481cf095c12880e6823f14043498009254a047c2088409196600b40b584ca823f140436792a50d260144004811f210249040c68e5302c5047e004800d1a4a16e425e81fb0826459c83b860b0c1e0a84322411b93e6143c34c40e58abe139a069c52322990306333816481670de4049c0051455019e0338a1a810f056c4e3407180722a8a02fc52b05a901362c68543233244ba021c4db1b8213aa00fc5b9254a1b3c00f804304422722021c5b9254a007c49e85b9254a007c11586f70d5a1aa400684790bda3e947388e51087a35d200fc29d0085003600f804d01ca02cc00685b909ce1b4402f86a90abe048c36792a50dee2bd41ff822b1c2a06aa006c0b30c6e0304043804d016618dc31e800d00e2054c36b82d2810f013400f80870b6a024c2f74087816618dc31e80d3010e084c3648137001a02cc31b8051080e12341bd40c9891a2afa043c0b30a1e0394006804d0c6e01440648313240a18f408d840d080e412c040811f025a021c55680a7157d04b64f592b1013230dc1c9931f1881021e2fb92050cde) (ReplayFast.packedGroup 6 0xc0304029805e00a409340b781fa4ca2053c299019902562dd81d70b1902263338a1680c30184000813f134d01b62b68bff17621444236807d2686038a025ca7d14f6199c53b404187a2153201ac3910069007e00380030012012c50286df003e27d436789ff014e056a00fc04b0082056c003800921861b340288009003e283c367806d13fd007e0018009140a1b7c0068009026e32e400481b1017a270442480b70f0a09d400f404b8d9e056c3668051009600240b18e530145012e06680070096010400680030d9a002404a80890c8a182c06a80c91dce197a064c35320410256003804b008202543498d49161e094428886f1017a1b343678f03001a01441d88145091a034a04ac0070096010400186d10d9e196c32c8ee70c1e04247f986f70b8a17ac11d81668097001c064850f000e000c36786cd0082032433f865909fa1b4437f873100964b54028815b1f4a11e42468de716b23cfc74b86150fae1c1c04a86751461032602586cd00a2123477b815b000e000c367935d019211642468b63145903260048e9508ca023a04aca4b01e62aea020c6cf0d9a1b44003815b00064b54020809500a205448ad8009011e119416d83b714a614cc5204095801227fc0b08a0e80830104003800d011b00240d84041800e000c8ad86cd00a21b4400480950082023406489ed138202f40d189888193001c367800325aa1b3402886d1001203240b589c6819317dc86183b71086206c0b580db13b10236368800914a6285c4f280bd07c626da020c6d10012432c00380030d9e4b5436680510012430c368800322b601040648a43011a28c2064c5f722b61d9a020c66500060024502804113e90256003800322b61b34028800d0012430c0b280070006456c36680510012430c36883e1086e294a046c665008316740204007811a001c064857b012a002486186d1147a04d436680510bee1b7436786d11482148c095840b210628aa064c6cd00a21b44367808d147a29047298a30811b0f8404a404b8d9e00240b14007812a047436680510da21b3c96a8007011a2a5c55b8a8308c205d48fb8535157e1f7402587d30e160a24560408d800e1b3402886d1011a28f45238a431462165c102408d811a1b3c96a80c91532165c3668ed500a1032600386cd00a203247298a84819302540468597076e001c36786cd00a200248618139059217dc54880c9022d04e604686cd00a21b3c2b78f03029d023604a80070d9e4b5408e86cd00a206a45628a89011a17c42fb8ad315ae012c28b408d8dbe0edc2308742800f1b3c04a86cd00a21b44003808d02b204e40d48ad30a662b5a0acd2d502ea2a5a09cc6cd00a2001c046815102721b4451e8a4b0a66294a0a8c5f10bee2b8209cc095076e0234003915b0d9e4b5436680510012430c42087df05922a648688ac6811b001c367856f22b64b5404a811d0d9a014400490c30da2023409c863d237a4d740ac84590a6a1f5c90f8a411b1e2afa046d15b25aa023455c8a4715ae12341db8bb6811b456c96a815114822afc1db808c82a3096455682cd159504e65778adb14aa2b0456785f7076e0b22003c11d0d9a01443678007027215bc781804b15822b3c56d814f891a165c08584ab02623a92025c435009504e600386cf012a1b34028800921861b440a78adb14aa2b045728139159d053e0a786cf25aa025436680510da219fc37f856f0cb21cc425584fd02ea12340b78b5d1be63aa4523815115a505d65208ab715760edc36f835e82df12340858f4f16ba37cc5638a4302a3185423283b70e85053e04a86cd00a2002486186d10d9e06a454b8a3d15322a8409cc3b7029d001e36786cd0272001a0a7c5f10591001e0d48a971532165c350856f04263c0c0038ea482731b3c004813902c5051636781508273051400490c30d9a0144367856f1e0603e41ad89db091a0e5c09c41458d9a0144036811d028a02f456941458d9a0144036811d028a05bc56341458d9a0b3402840958d9a014400490c30d9e00744ff89fb012a06c40a78a0f0cea27d40a289c10e5a285c0bf835b1409051636680510d9e00244ff8a0f0da227b42048144829f00244fd86cf13fe04743668051029e05be14d818b0c1d053e04a800903621b3c3668051218627040a78d7102cb019c673414f872e27fc02890c30ade3c0c246813996ba20c204ac00913f604740a78139141e46f422c8094827300244fd81391cbd053e00489fb0d9e27fc08e8435141e053c0b0c533142d053e3668051001210d450785f10d9e27fc29186d113da19fc2be89ef0dc20eec1ae414593de0eec3708564826b064c529412b94820c844ae41138cfe012c2be810e8223206c30e410f8096016c09a40eb8c8a20aa073c56d1dce14fa061c009000226ec13e8ae6816f183c22c8009016e1d1436790c3108e1f6c0c68f3f02c502de1cb88310012183c22c86b30d9627d4765883710721f3c40e84d50956110c32c80510cc61864246914c80b304dc0068051000200244dd898f083a016402a805b0182261406189a7080e10bc4cb8145136e09ac05b8891199a3062061c001128600244dd89ab009202c6203899680b3103400080b127620164331800901ee039c0068005027e263c4d580c11f8221b440385e4816302c4364800500a2002407b813f136e465c4c740b1800a)))) (q (q (ReplayFast.packedGroup 6 0x262200ac1b1003a148402886e501160054030408b8a42014478f835b0da627fa03ac08b00ea024444e8f1f2186029c0754091836227bc3708504811701d49c0830f036227bc37083971d9620c441b8f1f21861e0c9be874480eb0cf418c89ef0dc201d4861884b0f2e022a03ac1b1067a0c644f786e100ea022e764805880eb1e743d0878502023b0c6d3808e80e305644f78a1d201e0162027c00d000629f436586d5259a2aac027405580060152024c05908222554204804913dd018e4f780e900b300144f640578832159a029c0030a39011e1de818c808706dc8dd403b8ada2ffa01cc001013d00c64aa802f87c20392015c063012a00c2013c4bd272e162c0528f00803709144a54017827e265a001c0050006102c00b4003827e001400b8003007200ac0178027003600244c4863d01c500be00489f4804f00240158005002e000c01c8007004e048c021402b800a006c366802b0c7a0162015c005002e000c01c8007004e023c8b784eb102a1f541f0811711760392003c6cd00a1000e001802b000a005c36780071112015a015c061004e002400286cd000600ac8518046805700ac0308005002e009c36680030012014c089867f02be1b3c20280070662014432c803b095613fc2e98231011e17c478f8071005e0364523810b148101c600e810b13fd014e0308027001200143668003008f1b3c0038053008d015e013805300c2009c00480050d9a000c023c05102b2023c78f8151244e022c017c08f010e0a041db89df05922762015c09100061b3c67980c5025d009e0028409002d006e00d8005002d006e002802702be056400486cd0e621024001800700a632ec205905703060b5c34b801b005e4374038802b000648846b3807480571b3400180070d9e325c9ae90f10056150c10385470d5a0c32013c409008e015c013842b0196037406886ad0dee04bc20281af01be124418440df804e10ac35686f701a2032c06e812f080a06bc001800700a6015c004833100760c2202bc02708561b3c06580dd01a21b340018009008e1ab437b80070b2a04bc2e7840b080a014c03081af05f6015c7dc8ee70a86081c01540578dbe3c7c04780511cc600bc77581630a56022c2468f37077e36f2023c0030e5e102c01380090d9e0564023803900c2015c0478f1f011628644ef894b02ba2762045c01d13fe05744aa4075a6f6023a02bc0dd01a204748b88211066a0752023c02700064882015c53f000d009e001802701c21a2c21486cf0dee174c01c87c4804f009c3978fb9020a2ce2013c04700560414013402b82b200ac64b80030d9a014400485c716724a6c87b8d15150e018425680a2808f000c0158c970d9a002407f85c716724a6c87b86d100a2345454380f48057109c0048cba804f0c2c08e4017823a009c0158159002e011c4d280030dfe015c33f8659098a1bfc4d286cf19ba043c001826f00ea428c00385cf129a43c404591b280eb1bcc4c34047802e00ac0ac8fb900123b9c20986cf0006469c00f401780560564013811d00060e943978047002e1b3c00386ff028a0d4c045853e802f000c91086cf0f8a10b400b90a2808f00ac0ac867f134a196425586cf021e023c3668051008e370c5414047805605644d2810f011e002436680510a52028a01fc117138100ae01f8009008e01d478f802b0772037c4e380870681037e1f0802b801201d478f8047007e00ac4f64075807e014c00f404780121efa01fc013023a10d40048f1f0dba009c001804702c61efc01f8411011e1b3402880091e3e0e942fb86dd00060eec47f83e1003a27ec29482c911d627d403080cd08b21cdc6628075051e09c2045c57700eb14fc2a181a70605009e08e80090d9a014415a817d011e3c7c0af8959004e004c00485f100ea037c2f8861d103e03b203ac9ff10121234088402782be256408e802705e60bdc17c86cd00a205f404785f100123c7c39882b500ea225c4f689ef13820c641dd86cf13fe022c246861d1b36382c5d4881b050609dc0e1824d101e210c38785f50a5a055203ac15f00ea05620afc6cd0e621bfa03ac11d02fa023c3668051022e1b7423f402ba7522702013c11d0012007c3678027023a05f404786cd00a217c415a80030012469c22c8f83101a206430e848d02bd009e20986cd03060b5c017802b004e1a5c39883a500ea0e6c29f8543040e0c320bec6cd0c7a45c468b4179827e26220bbc5c900c1000e287800302eb00244fa83e10da228c2073c00d01e5000e073800302b1039e006849b011d000e00f80030cfe196407380cc82df4bcc066416b8db604f20b3c13f133d05960e8806082b300140ac8a5282c3219c7a84159827e0f844db8001142d010e23180428113287404481b0829f4c84030414589ba1dfa054c0a900a904e639280608257127c3b792d080c70c9c0314095812a2c3a084c58b00c103f62c6806081e7033412a840b265e03f40028c01077a04f40c680f30bde165491d40f3877a16c4066856b01e604240b14117800a46da084c08f031a148c8c8850f014503ce1de80cd011e03cc0d840fd877a0334997818d011e000c917806081e7001460083bd027a15b42b5818d02c605e423280a30576279c1f0813481c7283c000819a81b71b2c42540d5a07a0182047c19b0002023a069c6c7108d032600080f6817b) (q (ReplayFast.packedGroup 6 0x57c0018009022627040d88123072e029a089c40b005e057c08b808d02ea044c047828101321ae41cb818882271b740ac86df017a102c0af80030012044a046c0030119057e004840902b727bc0a6c005250d050e36391e281db04f43ab895a805b102c01640df800a037a068c9fb011700040b3402d823a0014045802d07c200340478003077a01cc0108a57010e1b6c25740798d8218d202dc09912e500b60458003000a04741de86cb00e6034452b86db005a1c840a6402d80e604741de800501160344010895d148e09140018a57026e03b451e88a5042201e409a805b0c9200b403040ed8006295c36d8a3d0d96021c42b88470fbe1e444ab40d187c20472045c0d101160472068c005023a045c367811d077a04f4039811d077a1b2c36d83470f220f8401080d10286138404740d181da03420a1ca3d077a008436586db10921c2c1a387db0f2204bc13a8956823b101c0398955218601642ca811d0b7e05dc1b6801c823b01cc86180590b2a27ec062ca1d0db63adc433809480e703140398005023a03347aa80130d9e05ac04786c71e3a021c1f08154823b11646f880cc80e701cc2b480cc80e715040668df108de04cc0a18073000a047465d82a0823b050c09b4073823a03340a18072823b033400286cf0da6050c028813d036211ac31586cb0239055650e811d24720162076c9c704f6263a068c3c5027e0edc4c740c38012030c4f5408b877a06c2038c07113ea1b341cf805080e30fbc038807580ea2702038c6c707de27043708a1d00e2106437188090f42219c002808b009a27b407683bb1fbe0342042c9c107de01d203fc00f1382287406c88491026212c3cb8ecd09a601fc0068155011e016420589ef010a0134300408593de05649598ccb14720fe4255808482ab016420c840b13dd015e0db8057107627ba0a8c95500b216548df414d92ba291c01080f5221d044e44886cb000a06c400e802f07c2045c122811301ea0e5c57f8bed1609051600e859702c5005e0008016825f4384226805081bb03745204015802a287208ec41d13d901a628080688227271c0898a54823714940ad4113825a28c2088d2e502dd043e51881a11505037e54a80df1f8228c2085c5230a71040632c815881ff04fc4dd8001027902160db808481eb271c04c8a3081db3ddc50e40cb81963f1a075c95d07aa28aa071ca1d13fe009c4fd40e180e2270206fca930cce2a5206ed1c11585031633680cc816b1b2c4aa8123048a2bf204dd1c71c062b7203fc9f5001a118c0474071811201c202cc0911382026c02c8123016a06c41cb80d90dc6212c83187af1d9a0c3c03f8689046e001406689ed018a02dc50e40c583623f04331814c80ff02444e08059013603644fa8955018a08dc066807f1cca27ea06cc6db0dbe02f450e40c5882a02d40d8809113820e5c02c812312aa1b8c8318757061e07cc0db83f1080a27ba05ac0030122287436d809b001a023c02c812313ea118c6d74059813602d406280bd143a1b6c4258ecd00b2034650e8fc10197198c04480770cb1031604889c1016a06c436f8504816f01fc00f40b58a1e026e4aa801d048a026c05a80b7169a007205bc6df0dba04e450b40b592aa007404889c113ea46bc3a987570e161b8c36d8a1d000602be76581b0813702444e081b701361b6c36f86dd143a285c00181b1072e029409180a780a6412c58240a580ee021204dc1b701fa02444e0801d013614140d8409b9012219c0018a1d0b36025684880588123024420489ef12aa283400e82451ffd0246007840913de1b844aa80bd03761b8c3d0808b90760162030c59100c102162c9806080ef1304030406f898a0182035c4bd00c1018e2dd806080b7076c030405783a60182024cd490531008e3638022805300a405b402d8812046a013c6c90be5003e2048a1d001e3c7c4f78027003a10647bb859f0115009e4f7800f1e3e287436d802d10961e5c4048867009a009c0d8850f13ea287436d800f1e3e21244098de3011d00b601381b1005a198c03b805100de04da016c00f1e3e287420489ef005710648f14027943a1a840138089001e1b6c78f802a804f287436d800f1e3e212402b808f004e00b44fa8049081227bc9c186d513d9009e50e86db001e3c7c4048867004d015e50e800f1e3e018402b9137011500ae404840900550126350866316fa0222013c05100ae4302012c5a30049003e20489ef143a1b6c01390c3009200340d888090832219c8608051001e04da013c027009327bc208895500d6007450e81b1015e022a013c11f143a01244f78419004e00340d8889d00b6033409385a70cc60f5a02dc369019901264f78061012a2872015c86700c5009e50e802b02b201ac01381b10db60124861880910ce483402c4049913a00ee9c9803b0199009e0358a1d113a0074024806100b64e4c3be80270eb2033202dc9fb00d606c450e801d0056056436d8eb710ce3554045402b8822255450e86db0056003402d801d1056021405a402b8822255450e81b1081227bc015801d009202bc03089ff0da605ca015c411113a10244f782a512aa2874015809100c102562088955012310643fc808b802627fa015c4c102e61cdc04d802a802b007400a80858b2a166c09c40158362007400a8471010a018402489c10a4201447398927072a) (ReplayFast.packedGroup 6 0xe401b801700321b2c1de802b0c9200141f0802f027a00fc0b686db068e0e5c22287911da628c4059830f026a00b4977802702c5008601c8037003209d401e8041005a0ef409e83c30042058a020c2750d960ef42d88809106e00141f0813d026e00fc0978086807b00643658039081216c440488670dc61e8401583bd022a0f840028137180228ac82690c1061e014497790e100ad00e60158649000a001c00c83e1026a005c0b680370dbe187a01bc0470033034400b80190071008636d80d68033006400480010d9200ac01085b10dc61e8409f803d1376265c9c185a91d91008620380198d9200ac00b8013012201644e0859500860134003803713de04744ff852300a600843ec8eb7195e036400e87930a6a201440584590fce1ebc00c854d0d12023c1e88005018e3202010c0170d9202440098007006e27bc08e89ff0a46270402c85950f561f94344800500820082026ca1d0db63adc433804c80871b2400b80590b2a0314364801700b216540488013000e00dc4f7811d13fe010c43c801c8087036406b402b802e004c0ac86dd0056002400390c3008627ec048803713de04744ff80d70056056400b8009008625544fd90c30122004c003803713de04744ff8523138201642ca91ff0fca1eac002802100a6010434440538012091400e81e905c602f2021c02b0012063401580170012430c0ac86dd00a6148c29280bd00aa00bc0b180970086035202ac01700f9014e00b807d25ce056201cc03912a900ae009805500a601c40ac86c90056199c0648088805700ac0648a1c805747fc4338fc10056024a038c159022a199c04f86c923c5015e0a1808e80a7005c02b8001006201543648159002647fc433805301be015c000805502b201c400b86c9002610248ff8867005a1b7403f8fc101020164071859501950206204802d0dba049406b8005148101fe5618321143901c600081590cce04f202bc15900ae199c07b4057802601543648159081247fc41b81210d49014e029805581160632029c1590d9203fc333805300aa47fc4338fc10125015607f86c902b247fc433885502b2101c00b86c923fe219c02684090dba005c0948757022e09fc017405381fe1b240ac91ff10ce106442a4017800a005a01bc0090109005e20580170026124c01b80170d961b84404883707c2104476589c6806f4a1c00bc0370816005c4f74037881e10444f6801321861b8442587971d920c3c404886707de0c6401b80ff25de03a201bc085000d004e0018053218600dc0098a1d003a1b6c404884b10ce1e5c026840b13de00144f6819f2122015c038404d943a430c02c85950129004e002801300a6430c03f86e10dc61e5404083e100420de2009c053218601fc370884b0f2e4194409819910ce004c0468003027a00fc02680548103004c0298275026e0f84297808680ff004c01b805300060534016813d031a025c0a48162802710440098080806f014c0c6808d00a6430c0018037143a02944f7841900fe143c4fa407f8006287491c807e814b000c00780d9005a155a026c281015618140268158806f014c001813d006e1b8404680532186106407380db10ae1e5c3ef8775036e01f499e923901f900de0068053000604f407986db011a014c861885707c21f7c00280e5145600dc204802d1481027e0028c0080ab0154047408d80a604dc040845908ca46f4047408180a60632009c0532186000c20485b1108e1f6c04088fb0026058a040c0532186024403ec125005d01c62ca80fc80a700041de8003027e00f44cf89bb083a1b2436d840d130a014c09487a123c6198c0388997005a0202038cfcb26ce230c0ac4053881e000409f840d130a000c4dd86db133e1b241de803d083a027c7bb86e30b2a1e8405883bb02964c2410f81b7014a056201bc1250215007e0028a54803301dc32c865f070a183c2728bc708161262003c0070bba000c28b4007800600240d88053003e03e400480a30822056400380bd095a002400c86e10cca367441390651092255435a803680bf0e643534053803e002400e8009007e017c0ac80bd00320c540049065104e014c76b80a280bf02f400c83ef001205644fa8319095a19540dd8955019a02f40048255265e430c08d8ee10b2a02da029c665000d007e07c801f00a6006404780bd0dc2002401f86cd00a201c41dc86cf0502017c0b140718006002403840538012007c78f808f01f202f400c86e1082202441dc86cd002601444588162803f03e40048053026e352400480cd000a1b3c01f801f024e15b42d38bb10b663f2403e405381f2033419e801f00320fbc004932f082500660048019017a007404680a702ce057c205805310921e1442b8755017205d408b802f0132044a029c1670816057c00486cb00a6255200cc019001203d4078895481eb006401780f18816059a00cc005003102e6004815080a717740f3800300121b2c4e081b102460e5c122805301e10066004815f03ce059c01680a7000600644e081b113ea27fc09183970a5603d48258003160604140de80b90a3503d6004800303620e5c0f380590206165418783b31dc212ac0b5401982be029c00186cb07c228c44e380f514aa0e5c00c81030faa0c3c26b84ab095a05ae32f815882cf00240ad4113872e364c88740a78012056c36f80bd0816))) (q (q (ReplayFast.packedGroup 6 0x18427f8c5f041249b408f8c0e8037000400182f5010500660838012802b004c000807308e200548d3809d01990056000801300061df49158471019a04dc3a2813302820a840358032800b001c09e40038006001c00c86df002601cc0028051002a006c36580db10921fac3858ecb15822bcc56685a31f8e12ac331865908bd006e009807313fe28740d885a309650056009807302c6005420580030032001400d80a3002601cc0038001001a026c0ab805100462c040ac402380020034028801300e63c0c448848d16be318c1b3805a8037001c000800d143a2b744c086cb02b900160018019000e005436f8001002601cc00289ff13ea28742d1801b03620e5c01281590816048c448883116062c4c79c896c8037004c03989ff143a168c000800d0c6e02a40ab8b6d00b100160018019002601cc0b186df0d96212438580070002004c03980050b46026c0068ecb15e5001629586df0d96212438580db0fd63b344238007076612ac002920915b22bcc54a92d100a9001625586df002601cc331865902b2347c3258005021d0066003801300e627644e089cf13d614ac36585a31f8e0ecc770866309560402001c0150006006c01f40038816000400986df00e6000c00684b702a6026c02881790d96036c40487e31006006455c879312cd006e011801b0015009e13a860e80471b7c42486cb002601cc4ff8001027e26240668927009212a4028801d028a1234033844680371c2c7654015807e0054000801300e6056c00d8003001a2b0c50e809b015214ac365855b1301006e00a813d02b600f4832870b015d0056000801300e61b9400a8a6313de14ac2d186cb1f8e0ecc7bb86630956300432c804f00950056009807302c610643fc8c6d0d9625543168013019a4cbc00e4011808604f2000c01300e6005400d800101361b7c013808f0d8e001442380dd0fce4eca000c0150002023c01184090816101c051846300563c7401a801d011e118c00086c7002100ae00a801b011e004c36d86b90d7a287456e8045006a27c440285e48047006c2d880150002006c04786c70026215c01587d508c64dec26a8159095600da00ac013002a1024205803902760014000801b011e1b1c009804722de455c01185410a7e046471780ed00c206dc0fa8041813200fa011c08f000245bc231802310220f847b989c68073101c00ac01b002a00be2078042802b004c002811f008e000400980cd01e600e42b681908003010400d813d0026000404786c700e6007400a8bf302c5005600a8001009a0074122802e809b000400a80130036023c3638073003a255450e89ff048a2fca020c0150036010a000c015002601cc02084090002015c1de804d02121dbc01c40578082006c00a8043001d013600d8015008210242d8808f019e1e5c00283e1180203aa000c01b008210240a38015008210240098073009a44142878039004e006c000809f0c8e39e201cc03902b501360098171249e10340564041802a006c021808f007e033400a801b000a04f402382810db601340094015802a008608f8012802b006c205804100ae005420780270036004c0398a1d13fe27bc00e831906d6167c43388690f321f9c5bf8918802b006c02080570816004c00a802080af10340074015802601cc00d809b02ae010400a840b013e009c105812b028e39da00ac013081e0052020c40b01e601042088056804304e4010850701f5015e1de801b002601cc0028163007e0074600805680830ef40204057811e004c376837310cd0156770815880a73d442ca85a301f9009e029840b0036023c3638013000a033402a840f265e009a02ac01300a6102c00d8005180201cc2d8808f077a03cc09e8163003a1bb46cf886680a7004c002801b0086023c242803902b6102401f8047050204f436d807302c60334363804d1ed20072026c6c7108e1e442b68d870a7e046422c80790789011e00d808f0d8e055201cc01300e6006c0218163027a00141f78c01008e00e43fc802e808f001400d83ef085e300400980730086058c09e80cd011e011c2b6804d0b2a03f40c2879a809b001400d8c01008604f40b0801b008604f436d8d9f011d011e009807302c61b1c4df801c8087004c03980cd027e000420380bb1376017461d80c110fa26aa020c01b027900d600d89eb011e0a040618a1c8037023c36680410036004c03980510012000c363800b02c6104404883b9091a04fc00286e10be21b1c06982a907c221243938edb103a116c233889f0e1609e429680350c39006e00d81668083006c01e814d003600f43668051011e002418b803e807b001c001800900e9006e06684090012001c009808f0d8e01cc366805100363524036803d0dbe058c425801d091a14ac3f19234807b01dc09881388037023c0098159003636a429f401b802615b400180090816023c36381590dba20244018837003a06c42f28ecb003500e62958a1d13de25544f685a300c900de039810926de05ea008c01300e61b6c1b380111b5d00b6009807315e62b041b38ada804f004c039802713fd00ae0098073152a2a0c1b38a88803f2b6c53d8563003d009e50e801d13da158c4f7402180e601dc0bd8138803312349d9401786361baa009c0130016005c00c86cb006e00e40108027081216c437183e10f2a01f405940278042) (ReplayFast.packedGroup 4 0xc00286e5001e1b2c204800d0db6202441b800914f6012c3514009800a1b940018007001e1b2c36d884b0f2e20244338837000200340098073083203bc3ba8017036e43840298ac100be268a003c0030002028428b80030002004c039800a800b0014003800901f22b72003c001002648ac00388de80130004009800301fe00ec0034005800610442ee80010006004c03980050012002e206937101de02fa004c0071529001626980070021000e0018009005d000e00a80a3000601040024003800600c2002c03f000200640068005072e002a002c005002a000400c800d0026000c44c801b160601ec7df401b8db600046d7844508b2009a00cc015000e04f400a800300262264039801913fe00741b38ccd01690066365801300e6058c1b3801c800b005400240038026005400380010152102c2d880030042006c365801900a2007c04f8022803f001c009807315e6007c5604023800e00043158a95025a27aa00cc0010032183431c81368037001c0098073013e27fc00e86711439000e00a840b00260004054800701c2000c0db811f0d96001c00d86cb02b216c401684a3021a4ac200dc0070b62272c53d804b19cd000e0018015002603f408880608033004c000801908de05ba00cc0130006005400380730032150400d8165029e)) (q (ReplayFast.packedGroup 1 0x40018005000e05a40068029019a15b409382950b4e0c9c32f806900de150425a824300c625b41b0400980260004001800702d200ea002c0070002) (ReplayFast.packedGroup 0 0x3081a000c20880090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42809 : (runProg 6 (evenMask 217) (s42809,get4 s42809 0) p42809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h94 h96 h100 h104 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s42809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,Z5389,Z689,Z689⟩,⟨(R u94 Z1481 94),Z6906,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7627 u44 44),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R Z191 u100 100),Z4108,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z882,(R (R Z5715 u60 60) u124 124),Z882,Z882⟩,⟨Z1763,Z7059,Z1763,Z1763⟩,⟨Z2854,(R Z7785 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z368 71),Z4803,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1015,Z6047,Z1015,Z1015⟩,⟨(R u71 Z2019 71),Z7275,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321⟩,⟨⟨Z546,(R (R Z5056 u60 60) u124 124),Z546,Z546⟩,⟨(R u71 Z1167 71),Z6742,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,(R Z7475 u44 44),Z2313,Z2313⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z733 71),Z5423,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,(R Z6942 u44 44),Z1579,Z1579⟩,⟨(R u123 Z2644 123),(R Z7663 u44 44),(R u123 Z2644 123),(R u123 Z2644 123)⟩⟩,⟨⟨Z272,(R (R Z4362 u60 60) u124 124),Z272,Z272⟩,⟨Z906,(R (R Z5777 u60 60) u124 124),Z906,Z906⟩,⟨(R Z1816 u100 100),Z7137,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2878,(R Z7817 u52 52),Z2878,Z2878⟩⟩,⟨⟨Z453,Z4878,Z453,Z453⟩,⟨Z1050,Z6269,Z1050,Z1050⟩,⟨(R u104 (R Z2082 u100 100) 104),Z7323,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z3378⟩,⟨⟨Z581,Z5159,Z581,Z581⟩,⟨Z1215,(R Z6814 u44 44),Z1215,Z1215⟩,⟨Z2412,(R Z7510 u52 52),Z2412,Z2412⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z772 32),(R (R Z5479 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6985,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2714 u124 124),Z7699,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4641 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z944,(R (R Z5814 u60 60) u124 124),Z944,Z944⟩,⟨Z1905,(R Z7170 u52 52),Z1905,Z1905⟩,(R u57 Z2946 57)⟩,⟨⟨Z481,Z4917,Z481,Z481⟩,⟨Z1079,Z6497,Z1079,Z1079⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z7387,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3430⟩,⟨⟨Z620,(R (R Z5206 u60 60) u124 124),Z620,Z620⟩,⟨(R u28 Z1291 28),Z6855,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2434,Z7554,Z2434,Z2434⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z809 u96 96),Z5550,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1723 36),(R Z7018 u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7721 u52 52),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4733,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z975 28),(R (R Z5858 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1957,Z7227,Z1957,Z1957⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z515,Z4978,Z515,Z515⟩,⟨(R Z1125 u118 118),(R Z6645 u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u123 Z2234 123),(R Z7442 u52 52),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3475⟩,⟨⟨Z649,(R (R Z5301 u60 60) u124 124),Z649,Z649⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6885,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7598,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z700 u110 110),(R (R Z5401 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6920,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2602,Z7634,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4182 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z887,(R (R Z5736 u60 60) u124 124),Z887,Z887⟩,⟨(R u36 Z1770 36),(R Z7064 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2859,(R Z7793 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4816,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1020 u92 92),Z6067,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u104 Z2058 104),Z7282,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3326⟩,⟨⟨Z551,(R (R Z5086 u60 60) u124 124),Z551,Z551⟩,⟨(R u71 Z1174 71),Z6758,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,(R Z7483 u44 44),Z2336,Z2336⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z742 71),Z5427,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,(R Z6957 u52 52),Z1594,Z1594⟩,⟨(R u123 Z2648 123),(R Z7671 u52 52),(R u123 Z2648 123),(R u123 Z2648 123)⟩⟩,⟨⟨Z293,(R (R Z4414 u60 60) u124 124),Z293,Z293⟩,⟨Z911,Z5782,Z911,Z911⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7143 u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u104 Z2910 104),(R Z7829 u44 44),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z461,Z4884,Z461,Z461⟩,⟨Z1058,Z6315,Z1058,Z1058⟩,⟨(R u57 Z2093 57),(R Z7351 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3386⟩,⟨⟨Z590,Z5172,Z590,Z590⟩,⟨Z1227,Z6822,Z1227,Z1227⟩,⟨Z2420,(R Z7518 u44 44),Z2420,Z2420⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z778 32),Z5495,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u1 Z1672 1),Z7001,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,Z7704,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4666 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z950,(R (R Z5830 u60 60) u124 124),Z950,Z950⟩,⟨Z1919,Z7193,Z1919,Z1919⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z486,Z4931,Z486,Z486⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6527 u52 52),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2207,Z7405,Z2207,Z2207⟩,Z3446⟩,⟨⟨Z625,Z5225,Z625,Z625⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z6865 u44 44),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z2439,(R Z7563 u44 44),Z2439,Z2439⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),(R (R Z5564 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z7024,Z1729,Z1729⟩,⟨Z2830,(R Z7732 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),Z4750,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z982,(R (R Z5864 u60 60) u124 124),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z7244 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z522,Z5031,Z522,Z522⟩,⟨(R u7 Z1137 7),(R (R Z6695 u44 44) u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2272,(R Z7457 u44 44),Z2272,Z2272⟩,Z3495⟩,⟨⟨Z653,(R (R Z5310 u60 60) u124 124),Z653,Z653⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6889,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2487,Z7606,Z2487,Z2487⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z713 7),Z5407,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6926,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7641 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4246 u60 60) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z892,(R (R Z5748 u60 60) u124 124),Z892,Z892⟩,⟨Z1777,Z7075,Z1777,Z1777⟩,⟨Z2865,(R Z7799 u44 44),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4857 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1025,Z6079,Z1025,Z1025⟩,⟨(R u104 Z2071 104),Z7294,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3352⟩,⟨⟨(R u28 Z558 28),Z5101,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 Z1191 32),Z6784,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7492,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z749 71),(R (R Z5462 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u96 96),Z6965,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2658,Z7677,Z2658,Z2658⟩⟩,⟨⟨Z297,(R (R Z4582 u60 60) u124 124),Z297,Z297⟩,⟨Z915,(R (R Z5786 u60 60) u124 124),Z915,Z915⟩,⟨Z1893,(R Z7154 u44 44),Z1893,Z1893⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7837 u44 44),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z469,(R (R Z4896 u60 60) u124 124),Z469,Z469⟩,⟨Z1067,(R Z6343 u52 52),Z1067,Z1067⟩,⟨Z2136,Z7367,Z2136,Z2136⟩,Z3413⟩,⟨⟨(R Z596 u92 92),(R (R Z5181 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1232 u96 96),Z6833,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2426,(R Z7535 u44 44),Z2426,Z2426⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z791,Z5502,Z791,Z791⟩,⟨(R u65 Z1689 65),Z7006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2741 u54 54),(R Z7710 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4702 u60 60) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z966,(R (R Z5837 u60 60) u124 124),Z966,Z966⟩,⟨Z1923,Z7202,Z1923,Z1923⟩,(R u123 (R u121 Z3057 121) 123)⟩,⟨⟨Z490,Z4946,Z490,Z490⟩,⟨(R u94 Z1104 94),(R Z6587 u44 44),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R Z2214 u44 44) u59 59),(R Z7421 u52 52),(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,Z3454⟩,⟨⟨Z632,Z5271,Z632,Z632⟩,⟨(R u28 Z1347 28),Z6871,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2448,Z7572,Z2448,Z2448⟩,Z3674⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z3966 u60 60) u124 124),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u65 Z849 65),Z5576,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z7032 u44 44) u52 52),Z1755,Z1755⟩,⟨Z2839,(R Z7774 u52 52),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4764,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z999,(R (R Z5871 u60 60) u124 124),Z999,Z999⟩,⟨(R u7 Z1996 7),(R Z7261 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u123 Z3255 123)⟩,⟨⟨Z529,Z5038,Z529,Z529⟩,⟨(R u7 Z1145 7),Z6713,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2290 u100 100),Z7462,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3503⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5367,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,Z6894,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z7612,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z720 7),Z5414,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1557 32),Z6937,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z7658 u52 52),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩⟩,⟨⟨Z267,(R (R Z4306 u60 60) u124 124),Z267,Z267⟩,⟨Z902,(R (R Z5766 u60 60) u124 124),Z902,Z902⟩,⟨Z1808,Z7101,Z1808,Z1808⟩,⟨Z2874,(R Z7806 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z440,Z4869,Z440,Z440⟩,⟨Z1046,(R Z6155 u44 44),Z1046,Z1046⟩,⟨(R u104 (R Z2078 u100 100) 104),Z7301,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3372⟩,⟨⟨Z574,Z5114,Z574,Z574⟩,⟨(R u32 Z1200 32),(R Z6804 u52 52),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2403,Z7504,Z2403,Z2403⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z768 32),Z5468,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6976,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2696,(R Z7685 u52 52),Z2696,Z2696⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4616 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z938,(R (R Z5800 u60 60) u124 124),Z938,Z938⟩,⟨Z1899,(R Z7161 u52 52),Z1899,Z1899⟩,⟨(R u57 Z2942 57),(R (R Z7849 u44 44) u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z477,Z4906,Z477,Z477⟩,⟨Z1074,Z6469,Z1074,Z1074⟩,⟨(R Z2161 u46 46),(R Z7381 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3424⟩,⟨⟨Z602,(R (R Z5190 u60 60) u124 124),Z602,Z602⟩,⟨(R u57 Z1242 57),Z6848,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2430,Z7546,Z2430,Z2430⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z805 u96 96),(R (R Z5540 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1712,Z7010,Z1712,Z1712⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7716 u52 52),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4716 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z970,Z5849,Z970,Z970⟩,⟨(R (R Z1949 u46 46) u54 54),Z7209,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u123 Z3069 123) u124 124)⟩,⟨⟨Z499,Z4956,Z499,Z499⟩,⟨(R u94 Z1113 94),Z6603,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u123 Z2223 123),Z7437,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3469⟩,⟨⟨Z641,(R (R Z5283 u60 60) u124 124),Z641,Z641⟩,⟨(R u123 Z1385 123),(R (R Z6879 u44 44) u52 52),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2452,(R Z7584 u44 44),Z2452,Z2452⟩,Z3708⟩⟩,⟨⟨⟨Z184,(R (R Z4042 u60 60) u124 124),Z184,Z184⟩,⟨Z873,Z5583,Z873,Z873⟩,⟨(R Z1759 u100 100),Z7044,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2850,(R Z7780 u52 52),Z2850,Z2850⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4782 u60 60) u124 124),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1006,Z6029,Z1006,Z1006⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7268 u44 44),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3317⟩,⟨⟨Z541,(R (R Z5045 u60 60) u124 124),Z541,Z541⟩,⟨(R u71 Z1158 71),Z6725,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7470 u44 44),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3519⟩,⟨⟨Z679,Z5376,Z679,Z679⟩,⟨(R Z1471 u30 30),(R Z6899 u52 52),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2521 57),(R Z7619 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z690 94),Z5391,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1487,Z6911,Z1487,Z1487⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7628 u44 44) u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4114 u60 60) u124 124),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z883,(R (R Z5723 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1764 u100 100),Z7060,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2855,Z7786,Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4809,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1017 u92 92),Z6057,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2021 71),(R Z7279 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3322⟩,⟨⟨Z547,Z5067,Z547,Z547⟩,⟨(R u71 Z1169 71),(R Z6744 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2316 u46 46),Z7476,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z736 71),Z5424,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,Z6950,Z1590,Z1590⟩,⟨Z2645,(R Z7665 u52 52),Z2645,Z2645⟩⟩,⟨⟨Z288,(R (R Z4363 u60 60) u124 124),Z288,Z288⟩,⟨Z908,Z5779,Z908,Z908⟩,⟨Z1817,Z7139,Z1817,Z1817⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z7821 u52 52),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4881 u60 60) u124 124),Z456,Z456⟩,⟨Z1053,Z6271,Z1053,Z1053⟩,⟨(R u57 Z2086 57),Z7326,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨Z583,(R (R Z5163 u60 60) u124 124),Z583,Z583⟩,⟨Z1220,(R Z6816 u52 52),Z1220,Z1220⟩,⟨Z2413,Z7513,Z2413,Z2413⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z773,(R (R Z5486 u60 60) u124 124),Z773,Z773⟩,⟨Z1659,Z6986,Z1659,Z1659⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7701 u44 44),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4642 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z945,(R (R Z5816 u60 60) u124 124),Z945,Z945⟩,⟨Z1909,Z7179,Z1909,Z1909⟩,(R u57 Z2947 57)⟩,⟨⟨Z482,(R (R Z4919 u60 60) u124 124),Z482,Z482⟩,⟨Z1082,Z6509,Z1082,Z1082⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7392 u44 44),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3441⟩,⟨⟨Z621,Z5216,Z621,Z621⟩,⟨(R u28 Z1302 28),Z6857,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2435,(R Z7555 u52 52),Z2435,Z2435⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z810 u96 96),(R (R Z5557 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1724 36),Z7019,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2825,Z7722,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),Z4745,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z976,Z5859,Z976,Z976⟩,⟨(R u104 Z1963 104),Z7232,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z518,(R (R Z5010 u60 60) u124 124),Z518,Z518⟩,⟨Z1129,(R Z6647 u52 52),Z1129,Z1129⟩,⟨(R u123 Z2235 123),Z7453,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3488⟩,⟨⟨Z650,(R (R Z5305 u60 60) u124 124),Z650,Z650⟩,⟨(R u28 Z1396 28),Z6886,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7599,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z705,Z5403,Z705,Z705⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6923,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z7636,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4183 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z888,(R (R Z5741 u60 60) u124 124),Z888,Z888⟩,⟨(R u36 Z1771 36),Z7069,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2860,(R Z7794 u52 52),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4824 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1021 u92 92),Z6073,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u104 Z2059 104),(R Z7287 u44 44),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3335⟩,⟨⟨(R u28 Z552 28),Z5088,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u71 Z1175 71),(R Z6760 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z7484 u44 44) u52 52),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),(R (R Z5429 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z6960,Z1595,Z1595⟩,⟨Z2649,(R Z7674 u44 44),Z2649,Z2649⟩⟩,⟨⟨Z294,(R (R Z4416 u60 60) u124 124),Z294,Z294⟩,⟨Z912,Z5783,Z912,Z912⟩,⟨Z1871,Z7146,Z1871,Z1871⟩,⟨Z2911,(R Z7830 u52 52),Z2911,Z2911⟩⟩,⟨⟨Z462,(R (R Z4887 u60 60) u124 124),Z462,Z462⟩,⟨Z1060,Z6325,Z1060,Z1060⟩,⟨(R u57 Z2095 57),Z7362,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨(R Z593 u92 92),(R (R Z5176 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1229 u96 96),Z6823,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2423,(R Z7520 u52 52),Z2423,Z2423⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z780,(R (R Z5497 u60 60) u124 124),Z780,Z780⟩,⟨(R u1 Z1674 1),Z7002,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2731,Z7705,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4668 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z952,(R (R Z5833 u60 60) u124 124),Z952,Z952⟩,⟨Z1920,Z7196,Z1920,Z1920⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z487,(R (R Z4935 u60 60) u124 124),Z487,Z487⟩,⟨(R (R Z1101 u30 30) u54 54),Z6577,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z7407 u44 44),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3447⟩,⟨⟨Z626,(R (R Z5233 u60 60) u124 124),Z626,Z626⟩,⟨Z1341,Z6866,Z1341,Z1341⟩,⟨Z2440,(R Z7564 u52 52),Z2440,Z2440⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),Z5565,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z7025 u52 52),Z1743,Z1743⟩,⟨Z2831,Z7770,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z337 7),Z4754,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z984 28),(R (R Z5866 u60 60) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1992 7),Z7257,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z523,(R (R Z5034 u60 60) u124 124),Z523,Z523⟩,⟨(R u7 Z1139 7),(R Z6697 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2275,Z7458,Z2275,Z2275⟩,Z3498⟩,⟨⟨Z654,(R (R Z5312 u60 60) u124 124),Z654,Z654⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6890,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u104 Z2489 104),(R Z7608 u44 44),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),Z5408,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z6928 u44 44),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2613,Z7652,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4248 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z894,(R (R Z5750 u60 60) u124 124),Z894,Z894⟩,⟨Z1782,Z7076,Z1782,Z1782⟩,⟨Z2866,Z7800,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z418 65),Z4861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1030,Z6089,Z1030,Z1030⟩,⟨(R u104 Z2072 104),Z7298,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3353⟩,⟨⟨(R u28 Z560 28),Z5109,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 Z1193 32),Z6787,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7495,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R u71 Z751 71),Z5464,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u96 96),(R Z6969 u52 52),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u123 Z2659 123),(R Z7682 u44 44),(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨Z298,(R (R Z4584 u60 60) u124 124),Z298,Z298⟩,⟨Z916,Z5787,Z916,Z916⟩,⟨Z1894,Z7155,Z1894,Z1894⟩,⟨(R u57 Z2935 57),(R (R Z7838 u44 44) u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z470,(R (R Z4899 u60 60) u124 124),Z470,Z470⟩,⟨Z1070,Z6359,Z1070,Z1070⟩,⟨Z2145,Z7371,Z2145,Z2145⟩,Z3415⟩,⟨⟨(R Z597 u92 92),Z5182,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1233 u96 96),(R Z6835 u44 44),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2427,(R Z7537 u52 52),Z2427,Z2427⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,(R (R Z5504 u60 60) u124 124),Z795,Z795⟩,⟨(R u65 Z1692 65),(R Z7007 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2743 u54 54),Z7712,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4703 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z967,(R (R Z5841 u60 60) u124 124),Z967,Z967⟩,⟨Z1924,Z7203,Z1924,Z1924⟩,(R u123 (R u121 Z3058 121) 123)⟩,⟨⟨Z491,Z4948,Z491,Z491⟩,⟨(R u94 Z1107 94),Z6589,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2220,Z7428,Z2220,Z2220⟩,Z3455⟩,⟨⟨Z635,Z5272,Z635,Z635⟩,⟨(R u28 Z1349 28),(R Z6872 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2449,(R Z7576 u52 52),Z2449,Z2449⟩,Z3675⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3976,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z5579 u60 60) u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1756,(R Z7033 u44 44),Z1756,Z1756⟩,⟨Z2842,Z7776,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4766 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1000,(R (R Z5872 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u7 Z1997 7),Z7262,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u123 Z3256 123)⟩,⟨⟨Z531,(R (R Z5040 u60 60) u124 124),Z531,Z531⟩,⟨(R u7 Z1146 7),Z6715,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2291 u124 124),(R Z7464 u44 44),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3505⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5369,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1464,Z6895,Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R Z7614 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),(R (R Z5415 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1559 32),Z6938,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2635 u52 52) u59 59),Z7659,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩⟩,⟨⟨Z268,(R (R Z4307 u60 60) u124 124),Z268,Z268⟩,⟨Z903,(R (R Z5772 u60 60) u124 124),Z903,Z903⟩,⟨(R Z1813 u100 100),Z7112,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2875,(R Z7812 u44 44),Z2875,Z2875⟩⟩,⟨⟨Z441,(R (R Z4874 u60 60) u124 124),Z441,Z441⟩,⟨Z1047,Z6209,Z1047,Z1047⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z7303 u44 44),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3373⟩,⟨⟨Z576,(R (R Z5146 u60 60) u124 124),Z576,Z576⟩,⟨Z1205,Z6806,Z1205,Z1205⟩,⟨Z2404,Z7505,Z2404,Z2404⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z769,Z5469,Z769,Z769⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6978 u44 44),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2699,(R Z7687 u52 52),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z306 7),Z4619,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z940,(R (R Z5805 u60 60) u124 124),Z940,Z940⟩,⟨Z1900,Z7162,Z1900,Z1900⟩,⟨(R u57 Z2943 57),(R Z7850 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z478,Z4907,Z478,Z478⟩,⟨Z1075,Z6471,Z1075,Z1075⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7384 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3425⟩,⟨⟨Z609,(R (R Z5192 u60 60) u124 124),Z609,Z609⟩,⟨(R u57 Z1248 57),Z6850,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,Z7549,Z2431,Z2431⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z806,Z5541,Z806,Z806⟩,⟨(R u36 Z1715 36),(R Z7014 u52 52),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7717,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4724 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z971,(R (R Z5850 u60 60) u124 124),Z971,Z971⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7211 u44 44),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z500,Z4962,Z500,Z500⟩,⟨Z1114,(R Z6615 u44 44),Z1114,Z1114⟩,⟨Z2224,Z7438,Z2224,Z2224⟩,Z3470⟩,⟨⟨Z644,(R (R Z5290 u60 60) u124 124),Z644,Z644⟩,⟨(R u123 Z1386 123),(R Z6880 u44 44),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2453,(R Z7586 u52 52),Z2453,Z2453⟩,Z3710⟩⟩,⟨⟨⟨Z188,(R (R Z4044 u60 60) u124 124),Z188,Z188⟩,⟨Z875,(R (R Z5584 u60 60) u124 124),Z875,Z875⟩,⟨(R Z1760 u100 100),Z7047,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2851,Z7781,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z365 71),Z4795,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1008,Z6031,Z1008,Z1008⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7270 u52 52),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3318⟩,⟨⟨Z543,(R (R Z5049 u60 60) u124 124),Z543,Z543⟩,⟨(R u71 Z1161 71),Z6731,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z7471,Z2295,Z2295⟩,Z3521⟩,⟨⟨(R u94 Z681 94),(R (R Z5380 u60 60) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1472 u30 30),Z6900,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2522 57),Z7620,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z692 94),(R (R Z5395 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6913 u44 44),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2585 u54 54),(R Z7630 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z194,(R (R Z4116 u60 60) u124 124),Z194,Z194⟩,⟨Z884,(R (R Z5730 u60 60) u124 124),Z884,Z884⟩,⟨Z1765,Z7061,Z1765,Z1765⟩,⟨Z2857,(R Z7791 u44 44),Z2857,Z2857⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4811 u60 60) u124 124),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1018 u92 92),Z6059,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2022 71),Z7280,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3323⟩,⟨⟨Z548,(R (R Z5071 u60 60) u124 124),Z548,Z548⟩,⟨(R u71 Z1171 71),Z6749,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2318 u46 46),(R Z7477 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z739 71),Z5425,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z6953,Z1591,Z1591⟩,⟨Z2646,Z7667,Z2646,Z2646⟩⟩,⟨⟨Z289,(R (R Z4364 u60 60) u124 124),Z289,Z289⟩,⟨Z909,Z5780,Z909,Z909⟩,⟨(R u36 Z1822 36),(R Z7141 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7827 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4882,Z459,Z459⟩,⟨Z1054,Z6305,Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z7337,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z585,Z5167,Z585,Z585⟩,⟨Z1221,Z6817,Z1221,Z1221⟩,⟨Z2414,Z7515,Z2414,Z2414⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z774 32),Z5487,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1663 1),(R Z6988 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2717 u100 100) u124 124),Z7702,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4644 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z947,(R (R Z5821 u60 60) u124 124),Z947,Z947⟩,⟨Z1911,Z7182,Z1911,Z1911⟩,(R (R u57 Z2948 57) u59 59)⟩,⟨⟨Z484,Z4926,Z484,Z484⟩,⟨Z1088,Z6511,Z1088,Z1088⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z7393 u44 44) u52 52),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3443⟩,⟨⟨Z623,Z5218,Z623,Z623⟩,⟨(R Z1313 u30 30),(R Z6859 u44 44),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2437,Z7556,Z2437,Z2437⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,Z5558,Z811,Z811⟩,⟨(R u36 Z1726 36),(R Z7020 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2826,(R Z7727 u44 44),Z2826,Z2826⟩⟩,⟨⟨Z334,Z4746,Z334,Z334⟩,⟨(R u28 Z978 28),(R (R Z5860 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7234 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3211⟩,⟨⟨Z519,(R (R Z5019 u60 60) u124 124),Z519,Z519⟩,⟨(R u7 Z1132 7),Z6649,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2237 u105 105),Z7454,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3489⟩,⟨⟨Z651,(R (R Z5308 u60 60) u124 124),Z651,Z651⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6887,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z7603 u52 52),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z707 7),Z5404,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6924,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7637,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4184 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z890,Z5744,Z890,Z890⟩,⟨(R u36 Z1773 36),Z7073,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2862,Z7795,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z398 1),Z4825,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1022 u92 92),Z6075,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 Z2064 104),(R Z7289 u44 44),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3341⟩,⟨⟨(R u28 Z554 28),Z5098,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1177,Z6764,Z1177,Z1177⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7485 u44 44),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z746 71),Z5458,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u96 96),Z6963,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u123 Z2656 123),Z7675,(R u123 Z2656 123),(R u123 Z2656 123)⟩⟩,⟨⟨Z295,(R (R Z4548 u60 60) u124 124),Z295,Z295⟩,⟨Z913,(R (R Z5784 u60 60) u124 124),Z913,Z913⟩,⟨Z1879,(R Z7150 u52 52),Z1879,Z1879⟩,⟨(R u104 Z2914 104),Z7831,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z464,Z4888,Z464,Z464⟩,⟨Z1062,Z6327,Z1062,Z1062⟩,⟨(R u57 Z2099 57),Z7364,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3390⟩,⟨⟨Z594,Z5178,Z594,Z594⟩,⟨(R Z1230 u96 96),(R Z6827 u52 52),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2424,Z7531,Z2424,Z2424⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z785,Z5498,Z785,Z785⟩,⟨(R u1 Z1675 1),Z7003,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2735,Z7706,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4672,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z954,Z5834,Z954,Z954⟩,⟨Z1921,(R Z7198 u44 44),Z1921,Z1921⟩,(R u123 (R u121 Z3055 121) 123)⟩,⟨⟨Z488,Z4941,Z488,Z488⟩,⟨(R (R Z1102 u30 30) u54 54),Z6579,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z7409 u52 52),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3451⟩,⟨⟨Z629,Z5234,Z629,Z629⟩,⟨(R u28 Z1343 28),(R Z6867 u52 52),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2441,(R Z7566 u52 52),Z2441,Z2441⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),(R (R Z5570 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z7026,Z1744,Z1744⟩,⟨Z2832,(R Z7772 u44 44),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),Z4759,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z987 28),(R (R Z5868 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),Z7258,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z525,Z5036,Z525,Z525⟩,⟨(R u7 Z1141 7),(R Z6701 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2281,(R Z7459 u52 52),Z2281,Z2281⟩,Z3500⟩,⟨⟨Z657,(R (R Z5325 u60 60) u124 124),Z657,Z657⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6892,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u104 Z2498 104),Z7609,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z716 7),(R (R Z5410 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z6933,Z1553,Z1553⟩,⟨Z2626,Z7654,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4284,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z897,(R (R Z5752 u60 60) u124 124),Z897,Z897⟩,⟨Z1791,(R Z7078 u44 44),Z1791,Z1791⟩,⟨Z2872,(R Z7801 u52 52),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4866 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1032,(R Z6093 u52 52),Z1032,Z1032⟩,⟨(R u104 Z2076 104),Z7299,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3355⟩,⟨⟨(R u28 Z563 28),Z5111,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1195,(R Z6789 u44 44),Z1195,Z1195⟩,⟨Z2401,(R Z7499 u52 52),Z2401,Z2401⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z754,Z5465,Z754,Z754⟩,⟨(R Z1604 u96 96),Z6973,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2662 u113 113),(R (R Z7683 u44 44) u52 52),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4614 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z917,(R (R Z5788 u60 60) u124 124),Z917,Z917⟩,⟨Z1895,(R Z7159 u44 44),Z1895,Z1895⟩,⟨(R u57 Z2936 57),(R Z7839 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z473,(R (R Z4901 u60 60) u124 124),Z473,Z473⟩,⟨Z1072,(R Z6387 u44 44),Z1072,Z1072⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7375 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3418⟩,⟨⟨(R Z598 u92 92),(R (R Z5185 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1234 u96 96),(R Z6837 u52 52),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2428,Z7538,Z2428,Z2428⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z797,(R (R Z5506 u60 60) u124 124),Z797,Z797⟩,⟨(R u65 Z1698 65),Z7008,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2744 u54 54),(R Z7714 u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4704 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z968,(R (R Z5845 u60 60) u124 124),Z968,Z968⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7204,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u123 (R u121 Z3059 121) 123)⟩,⟨⟨Z492,(R (R Z4950 u60 60) u124 124),Z492,Z492⟩,⟨Z1108,(R Z6593 u52 52),Z1108,Z1108⟩,⟨(R u123 Z2221 123),(R Z7430 u44 44),(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3456⟩,⟨⟨Z637,(R (R Z5275 u60 60) u124 124),Z637,Z637⟩,⟨Z1358,Z6873,Z1358,Z1358⟩,⟨Z2450,Z7581,Z2450,Z2450⟩,Z3677⟩⟩,⟨⟨⟨Z162,Z3980,Z162,Z162⟩,⟨Z864,Z5580,Z864,Z864⟩,⟨Z1757,(R Z7036 u52 52),Z1757,Z1757⟩,⟨Z2848,(R Z7778 u44 44),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4767,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1002,Z6005,Z1002,Z1002⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7263 u52 52),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3257⟩,⟨⟨Z535,Z5041,Z535,Z535⟩,⟨(R u7 Z1148 7),Z6716,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7466 u52 52),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3506⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5371 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),(R Z6897 u44 44),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2515 57),Z7615,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z723 7),(R (R Z5417 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1560 32),Z6939,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2637 u52 52) u59 59),Z7660,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩⟩,⟨⟨Z269,(R (R Z4308 u60 60) u124 124),Z269,Z269⟩,⟨Z904,Z5774,Z904,Z904⟩,⟨(R Z1814 u100 100),Z7122,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2876,(R (R Z7813 u44 44) u52 52),Z2876,Z2876⟩⟩,⟨⟨Z450,Z4875,Z450,Z450⟩,⟨Z1048,Z6257,Z1048,Z1048⟩,⟨(R u104 Z2080 104),Z7311,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3375⟩,⟨⟨Z577,Z5150,Z577,Z577⟩,⟨Z1209,Z6809,Z1209,Z1209⟩,⟨Z2406,Z7506,Z2406,Z2406⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z770 32),(R (R Z5471 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1614 32),(R Z6980 u52 52),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2705,Z7697,Z2705,Z2705⟩⟩,⟨⟨(R u7 Z311 7),Z4620,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z942,(R (R Z5809 u60 60) u124 124),Z942,Z942⟩,⟨Z1902,(R Z7167 u44 44),Z1902,Z1902⟩,⟨(R u57 Z2944 57),(R (R Z7851 u44 44) u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z479,Z4914,Z479,Z479⟩,⟨Z1076,Z6481,Z1076,Z1076⟩,⟨Z2177,Z7385,Z2177,Z2177⟩,Z3427⟩,⟨⟨Z611,Z5202,Z611,Z611⟩,⟨Z1288,(R Z6852 u44 44),Z1288,Z1288⟩,⟨Z2432,(R Z7550 u52 52),Z2432,Z2432⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨(R Z807 u96 96),Z5545,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1717,Z7015,Z1717,Z1717⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7719 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4730 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z972 28),(R (R Z5852 u60 60) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u104 Z1951 104),Z7221,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z503,(R (R Z4964 u60 60) u124 124),Z503,Z503⟩,⟨(R u94 Z1116 94),(R Z6639 u44 44),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u123 Z2225 123),(R Z7440 u44 44),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3471⟩,⟨⟨Z646,Z5294,Z646,Z646⟩,⟨(R u123 Z1387 123),(R Z6883 u52 52),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2454,Z7587,Z2454,Z2454⟩,Z3712⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4052,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z877,(R (R Z5586 u60 60) u124 124),Z877,Z877⟩,⟨(R Z1761 u100 100),(R Z7049 u44 44),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2852,(R Z7783 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4797 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1009,Z6041,Z1009,Z1009⟩,⟨(R u71 Z2016 71),Z7272,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨Z544,(R (R Z5052 u60 60) u124 124),Z544,Z544⟩,⟨(R u71 Z1163 71),Z6732,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2308,(R Z7472 u52 52),Z2308,Z2308⟩,Z3522⟩,⟨⟨(R u94 Z684 94),Z5381,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1475 94),Z6903,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2560,(R Z7621 u52 52),Z2560,Z2560⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z695 94),Z5397,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6919,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7632 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4176,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z885,Z5734,Z885,Z885⟩,⟨(R u36 Z1768 36),Z7062,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2858,(R (R Z7792 u44 44) u52 52),Z2858,Z2858⟩⟩,⟨⟨Z387,Z4812,Z387,Z387⟩,⟨Z1019,Z6065,Z1019,Z1019⟩,⟨(R u71 Z2023 71),(R Z7281 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3325⟩,⟨⟨(R u28 Z549 28),Z5084,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u71 Z1172 71),Z6755,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2320 u46 46),Z7478,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z740 71),Z5426,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1592,(R Z6955 u44 44),Z1592,Z1592⟩,⟨(R u123 Z2647 123),(R Z7669 u44 44),(R u123 Z2647 123),(R u123 Z2647 123)⟩⟩,⟨⟨Z292,Z4408,Z292,Z292⟩,⟨Z910,(R (R Z5781 u60 60) u124 124),Z910,Z910⟩,⟨(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z7142,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z7828 u44 44) u52 52),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z460,Z4883,Z460,Z460⟩,⟨Z1056,Z6313,Z1056,Z1056⟩,⟨(R u57 Z2091 57),Z7347,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3385⟩,⟨⟨Z587,(R (R Z5170 u60 60) u124 124),Z587,Z587⟩,⟨Z1224,Z6818,Z1224,Z1224⟩,⟨Z2415,Z7516,Z2415,Z2415⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z777 32),(R (R Z5492 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1666 1),(R Z6990 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2718 u100 100) u124 124),(R Z7703 u52 52),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z318 71),Z4648,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z948,(R (R Z5826 u60 60) u124 124),Z948,Z948⟩,⟨Z1914,Z7185,Z1914,Z1914⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z485,Z4927,Z485,Z485⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6525 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2189,(R Z7395 u52 52),Z2189,Z2189⟩,Z3445⟩,⟨⟨Z624,(R (R Z5220 u60 60) u124 124),Z624,Z624⟩,⟨(R u94 Z1331 94),Z6863,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2438,(R Z7561 u44 44),Z2438,Z2438⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),Z5562,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1728 36),(R Z7023 u44 44),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2827,(R (R Z7728 u44 44) u52 52),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4749 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z981 28),(R (R Z5862 u60 60) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,Z7242,Z1977,Z1977⟩,Z3231⟩,⟨⟨Z520,(R (R Z5027 u60 60) u124 124),Z520,Z520⟩,⟨(R u7 Z1135 7),(R Z6689 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2269,Z7455,Z2269,Z2269⟩,Z3491⟩,⟨⟨Z652,Z5309,Z652,Z652⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6888,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u104 Z2485 104),Z7605,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R (R Z5406 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6925,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z7639 u44 44),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4220,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z891,(R (R Z5745 u60 60) u124 124),Z891,Z891⟩,⟨Z1776,Z7074,Z1776,Z1776⟩,⟨Z2864,(R Z7796 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z405 1),Z4849,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1023,Z6077,Z1023,Z1023⟩,⟨(R u104 Z2070 104),(R Z7290 u52 52),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3351⟩,⟨⟨Z557,(R (R Z5100 u60 60) u124 124),Z557,Z557⟩,⟨Z1182,Z6773,Z1182,Z1182⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7488 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z5460,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u96 96),Z6964,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u123 Z2657 123),(R Z7676 u52 52),(R u123 Z2657 123),(R u123 Z2657 123)⟩⟩,⟨⟨Z296,Z4560,Z296,Z296⟩,⟨Z914,Z5785,Z914,Z914⟩,⟨Z1885,Z7152,Z1885,Z1885⟩,⟨(R u104 Z2923 104),(R Z7832 u52 52),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z467,(R (R Z4892 u60 60) u124 124),Z467,Z467⟩,⟨Z1064,(R Z6333 u44 44),Z1064,Z1064⟩,⟨(R u57 Z2100 57),(R Z7366 u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3412⟩,⟨⟨(R Z595 u92 92),Z5180,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1231,Z6832,Z1231,Z1231⟩,⟨Z2425,Z7533,Z2425,Z2425⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z788,(R (R Z5501 u60 60) u124 124),Z788,Z788⟩,⟨Z1680,(R Z7005 u44 44),Z1680,Z1680⟩,⟨(R Z2740 u54 54),(R Z7708 u44 44),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4688 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z964,(R (R Z5835 u60 60) u124 124),Z964,Z964⟩,⟨Z1922,(R Z7200 u52 52),Z1922,Z1922⟩,(R u123 (R u121 Z3056 121) 123)⟩,⟨⟨Z489,Z4945,Z489,Z489⟩,⟨Z1103,(R Z6585 u44 44),Z1103,Z1103⟩,⟨(R (R Z2213 u44 44) u59 59),Z7417,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3452⟩,⟨⟨Z631,(R (R Z5266 u60 60) u124 124),Z631,Z631⟩,⟨(R u28 Z1346 28),(R Z6870 u44 44),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2443,Z7567,Z2443,Z2443⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨(R u65 Z843 65),(R (R Z5575 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R Z7031 u44 44),Z1746,Z1746⟩,⟨Z2836,Z7773,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4761,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z997,(R (R Z5869 u60 60) u124 124),Z997,Z997⟩,⟨(R u7 Z1995 7),Z7259,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u123 Z3254 123)⟩,⟨⟨Z526,Z5037,Z526,Z526⟩,⟨(R u7 Z1143 7),(R Z6709 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7460,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3501⟩,⟨⟨Z663,(R (R Z5338 u60 60) u124 124),Z663,Z663⟩,⟨Z1447,Z6893,Z1447,Z1447⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7610 u52 52),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z719 7),(R (R Z5413 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1554 32),Z6934,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2632,(R Z7656 u44 44),Z2632,Z2632⟩⟩,⟨⟨Z247,(R (R Z4305 u60 60) u124 124),Z247,Z247⟩,⟨Z899,(R (R Z5759 u60 60) u124 124),Z899,Z899⟩,⟨Z1802,Z7089,Z1802,Z1802⟩,⟨Z2873,Z7802,Z2873,Z2873⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4868,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1044,(R Z6095 u52 52),Z1044,Z1044⟩,⟨(R u104 (R Z2077 u100 100) 104),Z7300,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,Z3357⟩,⟨⟨Z573,(R (R Z5113 u60 60) u124 124),Z573,Z573⟩,⟨(R u32 Z1197 32),Z6800,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2402,Z7503,Z2402,Z2402⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,Z5466,Z758,Z758⟩,⟨Z1605,Z6975,Z1605,Z1605⟩,⟨Z2693,(R Z7684 u44 44),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4615 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z926,(R (R Z5794 u60 60) u124 124),Z926,Z926⟩,⟨Z1897,Z7160,Z1897,Z1897⟩,⟨(R u57 Z2937 57),(R Z7842 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z476,(R (R Z4903 u60 60) u124 124),Z476,Z476⟩,⟨Z1073,Z6457,Z1073,Z1073⟩,⟨(R (R Z2159 u44 44) u46 46),Z7377,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3422⟩,⟨⟨Z599,(R (R Z5188 u60 60) u124 124),Z599,Z599⟩,⟨(R u57 Z1239 57),Z6838,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2429,Z7540,Z2429,Z2429⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z802,(R (R Z5508 u60 60) u124 124),Z802,Z802⟩,⟨(R (R Z1706 u105 105) u113 113),Z7009,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2761,Z7715,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4714 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z969,(R (R Z5848 u60 60) u124 124),Z969,Z969⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7206,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u123 (R u121 Z3060 121) 123)⟩,⟨⟨Z493,Z4955,Z493,Z493⟩,⟨(R u94 Z1110 94),Z6597,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2222,Z7436,Z2222,Z2222⟩,Z3458⟩,⟨⟨Z638,Z5276,Z638,Z638⟩,⟨Z1384,(R Z6878 u44 44),Z1384,Z1384⟩,⟨Z2451,Z7582,Z2451,Z2451⟩,Z3707⟩⟩,⟨⟨⟨Z181,Z4036,Z181,Z181⟩,⟨Z871,(R (R Z5582 u60 60) u124 124),Z871,Z871⟩,⟨Z1758,Z7038,Z1758,Z1758⟩,⟨Z2849,Z7779,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),Z4780,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1003,Z6007,Z1003,Z1003⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7266,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z540,Z5042,Z540,Z540⟩,⟨(R u7 Z1149 7),Z6724,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7468,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3517⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5375,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z6898,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),(R Z7616 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),Z5421,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,Z6940,Z1566,Z1566⟩,⟨(R (R Z2638 u52 52) u59 59),Z7661,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩⟩,⟨⟨Z270,(R (R Z4361 u60 60) u124 124),Z270,Z270⟩,⟨Z905,Z5775,Z905,Z905⟩,⟨(R Z1815 u100 100),(R Z7126 u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2877,Z7816,Z2877,Z2877⟩⟩,⟨⟨Z452,Z4876,Z452,Z452⟩,⟨Z1049,Z6265,Z1049,Z1049⟩,⟨(R u104 (R Z2081 u100 100) 104),Z7314,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3376⟩,⟨⟨Z579,(R (R Z5155 u60 60) u124 124),Z579,Z579⟩,⟨Z1212,Z6812,Z1212,Z1212⟩,⟨Z2407,(R Z7508 u44 44),Z2407,Z2407⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z5472,Z771,Z771⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6983,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7698,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z314 7),Z4624,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,(R (R Z5812 u60 60) u124 124),Z943,Z943⟩,⟨Z1903,(R (R Z7168 u44 44) u52 52),Z1903,Z1903⟩,⟨(R u57 Z2945 57),(R Z7852 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z480,Z4915,Z480,Z480⟩,⟨Z1077,Z6489,Z1077,Z1077⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),(R Z7386 u52 52),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3428⟩,⟨⟨Z615,Z5204,Z615,Z615⟩,⟨(R u28 Z1290 28),(R Z6854 u52 52),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2433,(R Z7553 u44 44),Z2433,Z2433⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z808 u96 96),(R (R Z5549 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1720,Z7016,Z1720,Z1720⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7720,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4732 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z973,(R (R Z5855 u60 60) u124 124),Z973,Z973⟩,⟨(R u104 Z1954 104),(R Z7225 u52 52),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z514,(R (R Z4977 u60 60) u124 124),Z514,Z514⟩,⟨(R u94 Z1119 94),Z6641,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2233,Z7441,Z2233,Z2233⟩,Z3472⟩,⟨⟨Z647,(R (R Z5296 u60 60) u124 124),Z647,Z647⟩,⟨(R (R Z1388 u89 89) u92 92),Z6884,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z7597,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3713⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4088,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z879,Z5713,Z879,Z879⟩,⟨(R Z1762 u100 100),Z7055,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2853,Z7784,Z2853,Z2853⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4799,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1012,Z6043,Z1012,Z1012⟩,⟨(R u71 Z2018 71),(R Z7274 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3320⟩,⟨⟨Z545,(R (R Z5054 u60 60) u124 124),Z545,Z545⟩,⟨(R u71 Z1165 71),Z6733,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z7473,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R u94 Z686 94),(R (R Z5388 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1476 94),Z6905,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2570,Z7622,Z2570,Z2570⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42809 ok42809)
