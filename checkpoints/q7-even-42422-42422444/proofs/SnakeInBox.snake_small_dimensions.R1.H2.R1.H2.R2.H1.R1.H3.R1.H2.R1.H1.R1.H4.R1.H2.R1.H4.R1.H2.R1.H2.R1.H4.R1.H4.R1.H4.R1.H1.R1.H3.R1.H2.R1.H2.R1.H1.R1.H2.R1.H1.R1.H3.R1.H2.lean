import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26824 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150539909450900865052) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 100062672404534) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 8781623047872106397734) (lf 3293443) (lf 3293443))) (node (node (lf 80999653353768227677749252) (lf 918844280247222312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 8265060184905422045248) (lf 3959857203) (lf 3959857203)) (node (lf 1117012018962530504) (lf 1130517867088445482) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3359035)) (node (node (lf 1237015) (lf 1026915279751823404) (lf 1237015) (lf 1237015)) (node (lf 12953575601) (lf 8486511192379956658252) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901)) (lf 3252619)) (node (node (lf 2886000675) (lf 8412670159695316156468) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 8486529217773582450784) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056439) (lf 7969741119849947774998) (lf 2056439) (lf 2056439)) (lf 109958679560203))) (node (node (node (lf 1597587) (lf 94561892663336) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 100064014712886) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 1130514567479771162) (lf 121510330785989) (lf 121510330785989)) (lf 3277079)) (node (node (lf 385055) (lf 116555346772008) (lf 385055) (lf 385055)) (node (lf 12148170917) (lf 8486529200181396406336) (lf 12148170917) (lf 12148170917)) (node (lf 53332690034767) (lf 1130522266477199422) (lf 53332690034767) (lf 53332690034767)) (lf 3342661)) (node (node (lf 1269787) (lf 7896161321232462676012) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 116555749474388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711983305) (lf 7453367386077380771848) (lf 16711983305) (lf 16711983305)) (lf 94560953106439)) (node (node (lf 55528894275589) (lf 1026919679543509044) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 125352782200932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147479) (lf 855768595756744730) (lf 8121147479) (lf 8121147479)) (lf 9329164378))) (node (node (node (lf 13221601413) (lf 918833285130780712) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 112156226453562) (lf 7449468967) (lf 7449468967)) (node (lf 14430134423) (lf 138003608223776) (lf 14430134423) (lf 14430134423)) (lf 3178789)) (node (node (lf 3288473609) (lf 1117015860944044072) (lf 3288473609) (lf 3288473609)) (node (lf 16711606453) (lf 7896161336625625464904) (lf 16711606453) (lf 16711606453)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385)) (lf 3490135)) (node (node (lf 156132798865434) (lf 1026915280154820652) (lf 156132798865434) (lf 156132798865434)) (node (lf 125908377182341) (lf 1117009264277127252) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929895) (lf 6051225687487578062860) (lf 62129856929895) (lf 62129856929895)) (lf 1116987274916986924)) (node (node (lf 56628540137507) (lf 100063074795574) (lf 56628540137507) (lf 56628540137507)) (node (lf 130306155323589) (lf 1130493675550572552) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161176) (lf 792724797103849504) (lf 206716307161176) (lf 206716307161176)) (lf 8456634379))) (node (node (node (lf 13422895236) (lf 100063074762792) (lf 13422895236) (lf 13422895236)) (node (lf 62125695672361) (lf 123152819290170) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865737) (lf 1103478676869480486) (lf 66526426865737) (lf 66526426865737)) (lf 3457325)) (node (node (lf 1728659) (lf 7896017206044386557996) (lf 1728659) (lf 1728659)) (node (lf 69823216705591) (lf 1026930673720262728) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 6051225685288554807304) (lf 15504023779) (lf 15504023779)) (lf 3359079)) (node (node (lf 12819095707) (lf 8265006135112823734324) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 1117010363386036310) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040902830) (lf 7969876222341210996748) (lf 16040902830) (lf 16040902830)) (lf 1116992772475125814)) (node (node (lf 1333091880732491784) (lf 900819988549009462) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 62127843418185) (lf 1130488178260787212) (lf 62127843418185) (lf 62127843418185)) (node (lf 1040481) (lf 7010528450110397169700) (lf 1040481) (lf 1040481)) (lf 819740901202378780)))) (node (node (node (node (lf 286739) (lf 1008892085954936860) (lf 286739) (lf 286739)) (node (lf 1351106279510458404) (lf 1008906379203444790) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430150867) (lf 1130517865746268182) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 7969876242132420296752) (lf 3227913) (lf 3227913))) (node (node (lf 112710479126669) (lf 109958679560232) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 918839885556187200) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 1130507971886301232) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506491)) (node (node (lf 118209782210711) (lf 864785692495446060) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 1026932873683042380) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7010510420318724866056) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 15235063971) (lf 8265105214304626065460) (lf 15235063971) (lf 15235063971)) (node (lf 14564335817) (lf 1035951067114553440) (lf 14564335817) (lf 14564335817)) (node (lf 2056403) (lf 7969849206241004863510) (lf 2056403) (lf 2056403)) (lf 112157702848523))) (node (node (node (lf 872488965) (lf 954857684640038952) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 918839882200645690) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832804037) (lf 1130534358689366042) (lf 14832804037) (lf 14832804037)) (lf 3162395)) (node (node (lf 1302673) (lf 117655261069352) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1035933474928508992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 1130525565414785092) (lf 69825364451415) (lf 69825364451415)) (lf 3260747)) (node (node (lf 50031738740763) (lf 8265105209906579554348) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853827) (lf 1008922873220038740) (lf 117111478853827) (lf 117111478853827)) (node (lf 16644882632) (lf 7674755336560062316552) (lf 16644882632) (lf 16644882632)) (lf 125351036780555)) (node (node (lf 125906229436579) (lf 1116991671688364084) (lf 125906229436579) (lf 125906229436579)) (node (lf 112163810721930) (lf 1117019159479058534) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523800631) (lf 6272640667264605274138) (lf 8523800631) (lf 8523800631)) (lf 125351439925259))) (node (node (node (lf 73735) (lf 98963563118632) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 116555749425210) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 1130496975964553252) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 5436219409) (lf 125352782102568) (lf 5436219409) (lf 5436219409)) (node (lf 16644489396) (lf 954873080621727816) (lf 16644489396) (lf 16644489396)) (node (lf 53332287299617) (lf 7674476113383164837896) (lf 53332287299617) (lf 53332287299617)) (lf 3473755)) (node (node (lf 14832345229) (lf 9150620983040286703660) (lf 14832345229) (lf 14832345229)) (node (lf 8412670170696942895236) (lf 8412724221582542372950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 882782497342226444) (lf 69826572574823) (lf 69826572574823)) (lf 954862082686615563)) (node (node (lf 88859811120685952352403462) (lf 7822284278442500816950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 1103478674856214536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056413) (lf 999890383049900064) (lf 2056413) (lf 2056413)) (lf 136348771008632))) (node (node (node (lf 221195) (lf 6040272936) (lf 221195) (lf 221195)) (node (lf 91882494582086001678942224) (lf 1117018059967332410) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120967257) (lf 1130514568285077542) (lf 8120967257) (lf 8120967257)) (lf 3211569)) (node (node (lf 12147990675) (lf 810742498443296812) (lf 12147990675) (lf 12147990675)) (node (lf 96114251522628260181950494) (lf 109959619362888) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 738665108095631368) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 14966841503) (lf 864790092957876276) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039078920) (lf 123152416637018) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7583965233) (lf 7969687076654419230742) (lf 7583965233) (lf 7583965233)) (lf 117653516009483)) (node (node (lf 58827831861283) (lf 8486421108292781178934) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901350691461298454544) (lf 1130496974353940492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 991297) (lf 7969786163542802956324) (lf 991297) (lf 991297)) (lf 85767947239452)))) (node (node (node (node (lf 1138821) (lf 85769424027676) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1026920777712959542) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1130534358420930582) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 7969930296323065118788) (lf 3293453) (lf 3293453))) (node (node (lf 112711552966797) (lf 112156226453544) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1008911876090445888) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 1130517867491098672) (lf 15101305045) (lf 15101305045)) (lf 3244351)) (node (node (lf 117659959279767) (lf 7822320301741961707564) (lf 117659959279767) (lf 117659959279767)) (node (lf 1663171) (lf 1117004865827897420) (lf 1663171) (lf 1663171)) (node (lf 15504007335) (lf 8781397851398063046664) (lf 15504007335) (lf 15504007335)) (lf 3383707)) (node (node (lf 12013887651) (lf 1008905279020679220) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 123153758945376) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 8781532967083465801750) (lf 1728691) (lf 1728691)) (lf 1008923970718318603))) (node (node (node (lf 4630618117) (lf 1035922479140667432) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1008911876090232890) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 138000118136864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293467)) (node (node (lf 1433759) (lf 7114276904) (lf 1433759) (lf 1433759)) (node (lf 12282388647) (lf 1116998268758130752) (lf 12282388647) (lf 12282388647)) (node (lf 105785658228184424664121374) (lf 1130525565817438282) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178833)) (node (node (lf 85232590957989897477251082) (lf 9150548925446248644652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377182403) (lf 1035944470044786772) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098538) (lf 8781623031379431981064) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810742500255236140)) (node (node (lf 810742502000967812) (lf 918834384642457654) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921869) (lf 8456634474) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 792723697592205344) (lf 16712130791) (lf 16712130791)) (lf 125353654730852))) (node (node (node (lf 1140924421) (lf 864791188308672552) (lf 1140924421) (lf 1140924421)) (node (lf 16040452267) (lf 1117010363385823290) (lf 16040452267) (lf 16040452267)) (node (lf 5973401685) (lf 1130514568150859812) (lf 5973401685) (lf 5973401685)) (lf 3522857)) (node (node (lf 11879456905) (lf 8456585256) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629418) (lf 963880279876485192) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709958095064) (lf 6051207670890045292552) (lf 123709958095064) (lf 123709958095064)) (lf 3318163)) (node (node (lf 2214846487) (lf 1116987274044571692) (lf 2214846487) (lf 2214846487)) (node (lf 15503909065) (lf 1026938370301657174) (lf 15503909065) (lf 15503909065)) (node (lf 69826438324303) (lf 7010501415318493364236) (lf 69826438324303) (lf 69826438324303)) (lf 98963563118603)) (node (node (lf 126456052375714) (lf 8412580088802280210486) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 1103496267042521096) (lf 5436465227) (lf 5436465227)) (node (lf 137455329968348) (lf 936853181466918944) (lf 137455329968348) (lf 137455329968348)) (lf 1116978477548240924))) (node (node (node (lf 1269899) (lf 136347495383080) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 126452293746746) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762043093) (lf 1130525563401519142) (lf 136903762043093) (lf 136903762043093)) (lf 3391797)) (node (node (lf 14295474309) (lf 7084369473998944649260) (lf 14295474309) (lf 14295474309)) (node (lf 105565935550622) (lf 954875278705459276) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848542244) (lf 882780298318970888) (lf 195719848542244) (lf 195719848542244)) (lf 3539307)) (node (node (lf 6509830173) (lf 8412616116499787612212) (lf 6509830173) (lf 6509830173)) (node (lf 13490495625) (lf 125352782102618) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 882787994900365334) (lf 811091) (lf 811091)) (lf 7516667915)) (node (node (lf 90068884532267569981440010) (lf 954863184077553718) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085524113) (lf 1130517865075179532) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 8191327236412815376420) (lf 3162371) (lf 3162371)) (lf 864776897878818844)))) (node (node (node (node (lf 1204363) (lf 85770363600924) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1035927977370370102) (lf 130303739125925) (lf 130303739125925)) (node (lf 186922882998354) (lf 1130496975293464602) (lf 186922882998354) (lf 186922882998354)) (lf 3244303)) (node (node (lf 7527046286980976582794) (lf 112157702848552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 169328347856932) (lf 8412724209487914467392) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803997) (lf 1130534360165761072) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 5972959241) (lf 7896125292435443646508) (lf 5972959241) (lf 5972959241)) (node (lf 46734412161093) (lf 8486466160781729382484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892519) (lf 7231916385199915925512) (lf 1892519) (lf 1892519)) (lf 918820090991050763)) (node (node (lf 29140078370853) (lf 1008905281033994292) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 1035953267077333092) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 8781623039076013375510) (lf 2007253) (lf 2007253)) (lf 123151745499147))) (node (node (node (lf 11074084997) (lf 94566456066088) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 105560632983610) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 138002265882656) (lf 122610110881943) (lf 122610110881943)) (lf 3211553)) (node (node (lf 2214731789) (lf 1026943867054456872) (lf 2214731789) (lf 2214731789)) (node (lf 16577388711) (lf 8265060189303468556360) (lf 16577388711) (lf 16577388711)) (node (lf 15034212566) (lf 1130534362850115672) (lf 15034212566) (lf 15034212566)) (lf 3473749)) (node (node (lf 85772310036618) (lf 8412724198492798189612) (lf 85772310036618) (lf 85772310036618)) (node (lf 125907571875973) (lf 1117009263874359380) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 7231799293808627335180) (lf 15906676909) (lf 15906676909)) (lf 94567328858156)) (node (node (lf 8412526040113556504708) (lf 1008906378532044854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 1130485978969063432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781943) (lf 936838887815544864) (lf 16577781943) (lf 16577781943)) (lf 136348770959466))) (node (node (node (lf 79791760605864921497911300) (lf 1008906378532012072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 7516930106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901719) (lf 1130525563267301412) (lf 8120901719) (lf 8120901719)) (lf 3309867)) (node (node (lf 1812127763) (lf 6715425585324827770924) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 1008916274808094792) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7231799291609604079624) (lf 1859683) (lf 1859683)) (lf 3424613)) (node (node (lf 6375596059) (lf 819754096684089396) (lf 6375596059) (lf 6375596059)) (node (lf 126458200129730) (lf 9150621006130030886998) (lf 126458200129730) (lf 126458200129730)) (node (lf 1958118) (lf 7010528436916257636364) (lf 1958118) (lf 1958118)) (lf 100059450884103)) (node (node (lf 26940786663433) (lf 864791192469504054) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 8523604031) (lf 1071964470836232224) (lf 8523604031) (lf 8523604031)) (lf 7379508363183486566428))) (node (node (node (lf 24740152582149) (lf 1026926274868150312) (lf 24740152582149) (lf 24740152582149)) (node (lf 105564995960976) (lf 8456634426) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709622493385) (lf 1130500274902138922) (lf 123709622493385) (lf 123709622493385)) (lf 3522869)) (node (node (lf 116558702723204) (lf 819749697698054188) (lf 116558702723204) (lf 116558702723204)) (node (lf 35738356162593) (lf 963882477960216652) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 1071931485487104008) (lf 15369789637) (lf 15369789637)) (lf 3359091)) (node (node (lf 87046201075363972919820304) (lf 7822338320538517733428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1777865) (lf 8456585306) (lf 1777865) (lf 1777865)) (node (lf 2023669) (lf 6272631657866327261206) (lf 2023669) (lf 2023669)) (lf 105562445267008)) (node (node (lf 95669055742090) (lf 963870382929657910) (lf 95669055742090) (lf 95669055742090)) (node (lf 123159329734800) (lf 137998775877654) (lf 123159329734800) (lf 123159329734800)) (node (lf 3227907) (lf 7674728331454972461094) (lf 3227907) (lf 3227907)) (lf 8486421093999130017820))))) (node (node (node (node (node (lf 286725) (lf 9150548916650155622428) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 100064014581814) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1130500273559961622) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 7010555475006696325162) (lf 3318163) (lf 3318163))) (node (node (lf 81000833945388945089052676) (lf 954873077803057192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 8412634137495366893632) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554312) (lf 1130522265135022122) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391803)) (node (node (lf 5838921751) (lf 94565114003500) (lf 5838921751) (lf 5838921751)) (node (lf 12953567408) (lf 1008918474234003532) (lf 12953567408) (lf 12953567408)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845)) (lf 3375481)) (node (node (lf 11208532131) (lf 8486457135990288580660) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 1026943867859796064) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 6494019608349008805910) (lf 2023651) (lf 2023651)) (lf 963882476215304203))) (node (node (node (lf 1597603) (lf 864785690750451752) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 1116992771199991862) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 1130517866014703642) (lf 14832804051) (lf 14832804051)) (lf 3293463)) (node (node (lf 647215) (lf 116555749425192) (lf 647215) (lf 647215)) (node (lf 1482917) (lf 1026926275673751616) (lf 1482917) (lf 1482917)) (node (lf 69825498701915) (lf 1130525565012131902) (lf 69825498701915) (lf 69825498701915)) (lf 3408201)) (node (node (lf 50029859676187) (lf 8412670155297269645356) (lf 50029859676187) (lf 50029859676187)) (node (lf 97926681079912863791333380) (lf 1117009263874228308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644882660) (lf 7674728314962298044424) (lf 16644882660) (lf 16644882660)) (lf 94560953106443)) (node (node (lf 88253503491431971867082756) (lf 1035926877858742324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 1117018060370149476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 6272631660065350516762) (lf 8121147447) (lf 8121147447)) (lf 123152819290123))) (node (node (node (lf 1351813) (lf 963869282075574312) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 112157300195386) (lf 7449600047) (lf 7449600047)) (node (lf 16577716439) (lf 138004682096672) (lf 16577716439) (lf 16577716439)) (lf 3195173)) (node (node (lf 5435957257) (lf 123153758814248) (lf 5435957257) (lf 5435957257)) (node (lf 16711688375) (lf 8265096218100487585864) (lf 16711688375) (lf 16711688375)) (node (lf 53332690018337) (lf 6493884492663606050824) (lf 53332690018337) (lf 53332690018337)) (lf 3359067)) (node (node (lf 156132597514252) (lf 1026915280557473836) (lf 156132597514252) (lf 156132597514252)) (node (lf 8412670172896167502018) (lf 1026938369496268886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574827) (lf 7453178237092054122508) (lf 69826572574827) (lf 69826572574827)) (lf 94566456066059)) (node (node (lf 88858040197222780681601030) (lf 1116992771199549494) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 1103473177297993736) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 882796790993436704) (lf 2040055) (lf 2040055)) (lf 9329164400))) (node (node (node (lf 13422952585) (lf 1116992771199516712) (lf 13422952585) (lf 13422952585)) (node (lf 62126769446957) (lf 123153758814266) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 1130500274633703462) (lf 5973385289) (lf 5973385289)) (lf 3506477)) (node (node (lf 10403111059) (lf 8264952087519248678956) (lf 10403111059) (lf 10403111059)) (node (lf 96111964126363120197550110) (lf 1026930674659786824) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 6272586614173472079880) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 14966579355) (lf 8412580087702768582708) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 117656200806486) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211025) (lf 7969903243938975268876) (lf 7584211025) (lf 7584211025)) (lf 105557411708935)) (node (node (lf 1400875) (lf 9150485880549023481910) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 137998104789004) (lf 62128917192781) (lf 62128917192781)) (node (lf 1040449) (lf 7674611236765148987428) (lf 1040449) (lf 1040449)) (lf 819740901605031964)))) (node (node (node (node (lf 548883) (lf 1008892086894460956) (lf 548883) (lf 548883)) (node (lf 1351106279510458380) (lf 1008906379606097974) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916739) (lf 1103500666028621846) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 7969930285327948841008) (lf 3178765) (lf 3178765))) (node (node (lf 112711552868493) (lf 1117002666804314152) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 954868681635692608) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 1130511270421233712) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522875)) (node (node (lf 100066162565266) (lf 8412580083304722071596) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624713411) (lf 1035940071998275660) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 7231871349203642138632) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 11476983971) (lf 8412679166894570913844) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013001) (lf 123152819372128) (lf 119311039013001) (lf 119311039013001)) (node (lf 2056371) (lf 7453367393773962166294) (lf 2056371) (lf 2056371)) (lf 112158642372619))) (node (node (node (lf 2483101701) (lf 94564040146984) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 954868679756480570) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 134701180551200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195163)) (node (node (lf 1433745) (lf 1117010363385823272) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1035933475868033088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451407) (lf 1130534361507938372) (lf 69825364451407) (lf 69825364451407)) (lf 3342667)) (node (node (lf 50031738707987) (lf 8412679162496524402732) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907571876035) (lf 1026937270790029396) (lf 125907571876035) (lf 125907571876035)) (node (lf 16644866248) (lf 7969903241739952013320) (lf 16644866248) (lf 16644866248)) (lf 7516520459)) (node (node (lf 125906229502117) (lf 98964503134260) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624688778) (lf 126452293828710) (lf 13624688778) (lf 13624688778)) (node (lf 7986798679) (lf 7969741122048971030554) (lf 7986798679) (lf 7986798679)) (lf 125351842578443))) (node (node (node (lf 188423) (lf 1116991671687872552) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 1117009263874179130) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 1103478676735262756) (lf 53332287348821) (lf 53332287348821)) (lf 3309863)) (node (node (lf 9731940489) (lf 126451354222632) (lf 9731940489) (lf 9731940489)) (node (lf 16644571318) (lf 8265105225299742343240) (lf 16644571318) (lf 16644571318)) (node (lf 123710025212113) (lf 7969624018563054534664) (lf 123710025212113) (lf 123710025212113)) (lf 3490139)) (node (node (lf 120956816408716) (lf 94566456573996) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172895966150788) (lf 8486511197877514797142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574799) (lf 909804095509102604) (lf 69826572574799) (lf 69826572574799)) (lf 963869282075574283)) (node (node (lf 127005875298467) (lf 7896071254737473241142) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132620) (lf 1130500272620437512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007277) (lf 1071947978161569824) (lf 2007277) (lf 2007277)) (lf 864776894657396764))) (node (node (node (lf 352267) (lf 126450682773544) (lf 352267) (lf 352267)) (node (lf 91882494649641645491191824) (lf 125352782102586) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120901705) (lf 1103496269055787046) (lf 8120901705) (lf 8120901705)) (lf 3260721)) (node (node (lf 14295474323) (lf 9150395803058917769260) (lf 14295474323) (lf 14295474323)) (node (lf 106115691372719) (lf 1117002666804641864) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 747672307484590088) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441003)) (node (node (lf 999903581552459926) (lf 7527172400960118521908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027399365) (lf 123152819290202) (lf 14027399365) (lf 14027399365)) (node (lf 974947) (lf 738672804677025814) (lf 974947) (lf 974947)) (lf 6040272907)) (node (node (lf 90067113590792198824411146) (lf 918834387058524214) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556937) (lf 1130500272888872972) (lf 123709085556937) (lf 123709085556937)) (node (lf 925793) (lf 7969849213937586257956) (lf 925793) (lf 925793)) (lf 1116978477548388380)))) (node (node (node (node (lf 1204357) (lf 1116978477548781596) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1026920778115612726) (lf 97318390292621) (lf 97318390292621)) (node (lf 963886882651390098) (lf 137999044313114) (lf 963886882651390098) (lf 963886882651390098)) (lf 3326221)) (node (node (lf 6346382602072256233604) (lf 1008918473160097832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347856932) (lf 105560230543424) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305037) (lf 1130522265537675312) (lf 15101305037) (lf 15101305037)) (lf 3277119)) (node (node (lf 2214780937) (lf 7896107278036934131756) (lf 2214780937) (lf 2214780937)) (node (lf 1728707) (lf 112158642667596) (lf 1728707) (lf 1728707)) (node (lf 1958119) (lf 6494019600652427411464) (lf 1958119) (lf 1958119)) (lf 774704900767711243)) (node (node (lf 15235113123) (lf 98964502954036) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 1117015861346893920) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056518695862450) (lf 7674755344256643710998) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117655261069319))) (node (node (node (lf 4630814725) (lf 94565113888808) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 1026926274868150330) (lf 3288719399) (lf 3288719399)) (node (lf 122610110882003) (lf 138000520839200) (lf 122610110882003) (lf 122610110882003)) (lf 3440925)) (node (node (lf 95668115996810) (lf 7516930088) (lf 95668115996810) (lf 95668115996810)) (node (lf 12819292327) (lf 105561572900928) (lf 12819292327) (lf 12819292327)) (node (lf 105785658228184424395685918) (lf 1130534361910591562) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375445)) (node (node (lf 85232590957989897410068490) (lf 94565114265644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 9150621005030519259220) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545428901930) (lf 6051207673089068548108) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 918828887084204043)) (node (node (lf 1026919682631049378) (lf 954863182198292534) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 42336231399437) (lf 136347898544234) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 855774093314916384) (lf 16712130775) (lf 16712130775)) (lf 126451354222603))) (node (node (node (lf 2751537157) (lf 918834384642424872) (lf 2751537157) (lf 2751537157)) (node (lf 12819226791) (lf 117656200593466) (lf 12819226791) (lf 12819226791)) (node (lf 6510288983) (lf 1103496268921569316) (lf 6510288983) (lf 6510288983)) (lf 3195179)) (node (node (lf 14026940553) (lf 136347495825448) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629402) (lf 109958277054536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709958095056) (lf 6124994647185017716744) (lf 123709958095056) (lf 123709958095056)) (lf 3514795)) (node (node (lf 4228128799) (lf 8412535051706494795828) (lf 4228128799) (lf 4228128799)) (node (lf 15503909059) (lf 9150611998930776129622) (lf 15503909059) (lf 15503909059)) (node (lf 69826438291535) (lf 7969732107153134878732) (lf 69826438291535) (lf 69826438291535)) (lf 1116991672963498036)) (node (node (lf 126456052433063) (lf 8486367065097252634678) (lf 126456052433063) (lf 126456052433063)) (node (lf 6376005711) (lf 1130517864806744072) (lf 6376005711) (lf 6376005711)) (node (lf 8523800671) (lf 972881979022753824) (lf 8523800671) (lf 8523800671)) (lf 7379472334386467536924))) (node (node (node (lf 1400971) (lf 8456192040) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 136347495776314) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622509769) (lf 1103512761730449446) (lf 123709622509769) (lf 123709622509769)) (lf 3424565)) (node (node (lf 14295670941) (lf 7896026213243641315372) (lf 14295670941) (lf 14295670941)) (node (lf 105565935485086) (lf 9150539935839179931724) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603336999258325028) (lf 909801896485847048) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 53330676293661) (lf 8486403092794760036404) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564335817) (lf 126451354222682) (lf 14564335817) (lf 14564335817)) (node (lf 811059) (lf 936831191234117654) (lf 811059) (lf 811059)) (lf 136348770959418)) (node (node (lf 96218878664867) (lf 954863185017077814) (lf 96218878664867) (lf 96218878664867)) (node (lf 123159329734856) (lf 1130525561656688652) (lf 123159329734856) (lf 123159329734856)) (node (lf 3187075) (lf 8781623046772594769956) (lf 3187075) (lf 3187075)) (lf 864776898818342940)))) (node (node (node (node (lf 1335435) (lf 1116978477951549468) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 9150620988537844842550) (lf 130303739125901) (lf 130303739125901)) (node (lf 186922681647172) (lf 1130500273828397082) (lf 186922681647172) (lf 186922681647172)) (lf 3260687)) (node (node (lf 7527046286980775231620) (lf 1117004865827602472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 20669964324) (lf 1008911876761583680) (lf 20669964324) (lf 20669964324)) (node (lf 14832738461) (lf 1130511271360757822) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 153937533730838) (lf 8265060173910305767468) (lf 153937533730838) (lf 153937533730838)) (node (lf 55530505183301) (lf 963886876006727764) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 7674638242969750470664) (lf 16711999717) (lf 16711999717)) (lf 85767946993675)) (node (node (lf 55528357437477) (lf 8486529193584326639668) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 125351842627684) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 738675003700281370) (lf 2007221) (lf 2007221)) (lf 9329000538))) (node (node (node (lf 13221568645) (lf 819754091852234792) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 105561572507706) (lf 4228243499) (lf 4228243499)) (node (lf 16577667287) (lf 138002668584992) (lf 16577667287) (lf 16577667287)) (lf 3244321)) (node (node (lf 3288473613) (lf 1035951066443415592) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 918844282663174216) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034212510) (lf 1130534363252768862) (lf 15034212510) (lf 15034212510)) (lf 3490133)) (node (node (lf 86871821664394) (lf 1008900881645305900) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377247941) (lf 116556689129556) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 7453160222693544607756) (lf 15906480301) (lf 15906480301)) (lf 1026915279751708683)) (node (node (lf 1026919682631049348) (lf 1026920777309962294) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912724082829) (lf 1130488177992351752) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577650871) (lf 972867685371379744) (lf 16577650871) (lf 16577650871)) (lf 8456585227))) (node (node (node (lf 9664798852) (lf 1026920777309929512) (lf 9664798852) (lf 9664798852)) (node (lf 1450033) (lf 136347495645242) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 1103512761596231716) (lf 53332287332425) (lf 53332287332425)) (lf 3375405)) (node (node (lf 1237139) (lf 810742494819418156) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 1008916275210747976) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 7969669054559328321544) (lf 6913040483) (lf 6913040483)) (lf 3457381)) (node (node (lf 4228112407) (lf 1035926877187293236) (lf 4228112407) (lf 4228112407)) (node (lf 15436792008) (lf 1035945570495938646) (lf 15436792008) (lf 15436792008)) (node (lf 16040902830) (lf 7969759128750899150860) (lf 16040902830) (lf 16040902830)) (lf 100059450884107)) (node (node (lf 26940786647049) (lf 7527172402059630149686) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 972891874627551264) (lf 69826438225983) (lf 69826438225983)) (lf 7527082315773431414812))) (node (node (node (lf 42333143965709) (lf 105560230330408) (lf 42333143965709) (lf 42333143965709)) (node (lf 105564995944592) (lf 136347898544186) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930389) (lf 1130507971483648042) (lf 136904298930389) (lf 136904298930389)) (lf 3359031)) (node (node (lf 116560313417874) (lf 819749698637578284) (lf 116560313417874) (lf 116560313417874)) (node (lf 4362592305) (lf 9150548943038434689100) (lf 4362592305) (lf 4362592305)) (node (lf 15369789605) (lf 6125057697579801018376) (lf 15369789605) (lf 15369789605)) (lf 3391859)) (node (node (lf 1335331) (lf 8412634130898297126964) (lf 1335331) (lf 1335331)) (node (lf 1646729) (lf 136347495825498) (lf 1646729) (lf 1646729)) (node (lf 2056437) (lf 6493992586751244533782) (lf 2056437) (lf 2056437)) (lf 105560632983563)) (node (node (lf 94569476931722) (lf 963870383332311094) (lf 94569476931722) (lf 94569476931722)) (node (lf 123159329702032) (lf 1103472078725873686) (lf 123159329702032) (lf 123159329702032)) (node (lf 3252619) (lf 7969876236634862157862) (lf 3252619) (lf 3252619)) (lf 918820093004709916))))) (node (node (node (node (node (lf 548869) (lf 1116978477548650524) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 8412724203990356328502) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 1130507970141470742) (lf 6107586627) (lf 6107586627)) (node (lf 3416479) (lf 7969786166841337839658) (lf 3416479) (lf 3416479))) (node (node (lf 81000834017446539126980612) (lf 963880277192015912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 8486421113790339317824) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1130525563669954602) (lf 52232909840411) (lf 52232909840411)) (lf 3440955)) (node (node (lf 84023517546408279781031942) (lf 1116987273641410604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 9150593979034708475980) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 7969732104954111623176) (lf 130307497435301) (lf 130307497435301)) (lf 3408249)) (node (node (lf 11476967587) (lf 954862084565925940) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 1026943868799320160) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 7969759134248457289750) (lf 2023635) (lf 2023635)) (lf 1026932871938015243))) (node (node (node (lf 873787397950750852) (lf 900814488306286632) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 792728653582860428) (lf 100064014762038) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916741) (lf 1130522264061280282) (lf 14295916741) (lf 14295916741)) (lf 3408153)) (node (node (lf 81605370723245044590002182) (lf 116556688949288) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1026926276613275712) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 1130534361105285182) (lf 69825498701911) (lf 69825498701911)) (lf 3195211)) (node (node (lf 50029725442067) (lf 954857686519414828) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681115941660810297348) (lf 1008922872280514644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15436906696) (lf 7969876220142187741192) (lf 15436906696) (lf 15436906696)) (lf 94567328481320)) (node (node (lf 99517413499043) (lf 98963563561012) (lf 99517413499043) (lf 99517413499043)) (node (lf 112163810721930) (lf 126451354255462) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523800679) (lf 7010501423015074758682) (lf 8523800679) (lf 8523800679)) (lf 1117015860944044043))) (node (node (node (lf 1613957) (lf 1008905279020367912) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 1117004865827602490) (lf 11879702699) (lf 11879702699)) (node (lf 14967038103) (lf 1103473179177041956) (lf 14967038103) (lf 14967038103)) (lf 3162407)) (node (node (lf 3288604689) (lf 125351842578472) (lf 3288604689) (lf 3288604689)) (node (lf 16711688373) (lf 954873079682203720) (lf 16711688373) (lf 16711688373)) (node (lf 6510338129) (lf 7231754255613330292744) (lf 6510338129) (lf 6510338129)) (lf 3391835)) (node (node (lf 10537361549) (lf 9150611975841031946284) (lf 10537361549) (lf 10537361549)) (node (lf 7822338331541218279556) (lf 117655261102166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929871) (lf 738667307118886924) (lf 62129856929871) (lf 62129856929871)) (lf 98965375107124)) (node (node (lf 88859811084653856798556166) (lf 100064014319670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1130494775062216712) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040025) (lf 909818389160312864) (lf 2040025) (lf 2040025)) (lf 136347898544135))) (node (node (node (lf 109960827576452) (lf 100064014286888) (lf 109960827576452) (lf 109960827576452)) (node (lf 62126769446953) (lf 1035953265466703930) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901717) (lf 1130507971215212582) (lf 8120901717) (lf 8120901717)) (lf 3522861)) (node (node (lf 12013723795) (lf 8412526040109193527340) (lf 12013723795) (lf 12013723795)) (node (lf 96114251527134608856825886) (lf 1035937872975020104) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789603) (lf 7010456377123196321800) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 12819095703) (lf 864790091615698996) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 1117010363788755030) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210993) (lf 6051225692985136201750) (lf 7584210993) (lf 7584210993)) (lf 105557411708939)) (node (node (lf 58827831877675) (lf 7822338321638029361206) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 1130493675819008012) (lf 62128917192777) (lf 62128917192777)) (node (lf 991345) (lf 7969759141945038684196) (lf 991345) (lf 991345)) (lf 9150404801462079504412)))) (node (node (node (node (lf 548899) (lf 1035913683719208988) (lf 548899) (lf 548899)) (node (lf 1351104630041640972) (lf 9150593966940080570422) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 8781623053369664536624) (lf 3195149) (lf 3195149))) (node (node (lf 95118293049477) (lf 109959619084328) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 954868682575216704) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 1130514568956166192) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162431)) (node (node (lf 117658348609682) (lf 864785693971841068) (lf 117658348609682) (lf 117658348609682)) (node (lf 14161584323) (lf 9150621000632472748108) (lf 14161584323) (lf 14161584323)) (node (lf 1612353544697692198) (lf 7674593206973476683784) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3219847)) (node (node (lf 12013854883) (lf 8486466143189543338036) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 123153758896224) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 7674728322658879438870) (lf 1859795) (lf 1859795)) (lf 116555749425163))) (node (node (node (lf 4630585349) (lf 1008900880973791272) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 963875879145439290) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 137999715434528) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 1302667) (lf 117656200593448) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 105560633327680) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451359) (lf 1130517869235929162) (lf 69825364451359) (lf 69825364451359)) (lf 3375437)) (node (node (lf 85231410240267290920763402) (lf 8486466138791496826924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 7969930263337716285448) (lf 61030076604459) (lf 61030076604459)) (lf 136348770959400)) (node (node (lf 125905692565637) (lf 1116991672091082804) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 1117019159881777254) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7969903251635556663322) (lf 7986798647) (lf 7986798647)) (lf 1117018061242564708))) (node (node (node (lf 319495) (lf 98964502642728) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 116556688949306) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 1130500274499485732) (lf 48934106603593) (lf 48934106603593)) (lf 3408169)) (node (node (lf 11879456909) (lf 7517061160) (lf 11879456909) (lf 11879456909)) (node (lf 16644571316) (lf 963880278936961096) (lf 16644571316) (lf 16644571316)) (node (lf 123710025179345) (lf 5682272789415183171592) (lf 123710025179345) (lf 123710025179345)) (lf 3539291)) (node (node (lf 1302559) (lf 1116987273641852972) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167501956) (lf 1008923971389489238) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324327) (lf 936825693675978764) (lf 69826438324327) (lf 69826438324327)) (lf 98962086723595)) (node (node (lf 100067236438178) (lf 864791190053584950) (lf 100067236438178) (lf 100067236438178)) (node (lf 8707854107422429315212) (lf 1130507969201946632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007261) (lf 855780690384781344) (lf 2007261) (lf 2007261)) (lf 1008892084880736284))) (node (node (node (lf 614411) (lf 7114014760) (lf 614411) (lf 614411)) (node (lf 91882494649641645491159056) (lf 126451354222650) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709622509781) (lf 1130517866820010022) (lf 123709622509781) (lf 123709622509781)) (lf 3309873)) (node (node (lf 14295670931) (lf 810742499382820908) (lf 14295670931) (lf 14295670931)) (node (lf 106115691372703) (lf 109959619412040) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 792708304429383688) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 2214846493) (lf 7822320306140008218676) (lf 2214846493) (lf 2214846493)) (node (lf 14564270277) (lf 123153758814298) (lf 14564270277) (lf 14564270277)) (node (lf 974931) (lf 747680004065984534) (lf 974931) (lf 974931)) (lf 9328869434)) (node (node (lf 90068884478223274941366282) (lf 918834387998048310) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724066449) (lf 1130507969470382092) (lf 114912724066449) (lf 114912724066449)) (node (lf 925761) (lf 7969876235535350530084) (lf 925761) (lf 925761)) (lf 864776896402423836)))) (node (node (node (node (lf 1335429) (lf 85770363551772) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 1026920779055136822) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 1130493676758532122) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 7526974222789667537028) (lf 1026932871938015272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 20669964338) (lf 105560633196608) (lf 20669964338) (lf 20669964338)) (node (lf 15101304989) (lf 1130525564072607792) (lf 15101304989) (lf 15101304989)) (lf 3309887)) (node (node (lf 5972959255) (lf 900814490990870572) (lf 5972959255) (lf 5972959255)) (node (lf 1859779) (lf 1117004866230616140) (lf 1859779) (lf 1859779)) (node (lf 16040911015) (lf 7969759126551875895304) (lf 16040911015) (lf 16040911015)) (lf 85765799510027)) (node (node (lf 8338730055520019054755) (lf 8412724202890844700724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 1035953265735155812) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 7969903249436533407766) (lf 2040053) (lf 2040053)) (lf 117655261069323))) (node (node (node (lf 9463472261) (lf 94565516541992) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 1035933474257109050) (lf 4228259887) (lf 4228259887)) (node (lf 14564384979) (lf 138001460477984) (lf 14564384979) (lf 14564384979)) (lf 3490077)) (node (node (lf 1187857) (lf 136347495645224) (lf 1187857) (lf 1187857)) (node (lf 12819292311) (lf 1116998269160849472) (lf 12819292311) (lf 12819292311)) (node (lf 105785658223678075989245982) (lf 1130525566220091472) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829)) (node (node (lf 711654513434574986) (lf 94565516918828) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840344261) (lf 1035944470984310868) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630361895557480490) (lf 6272568601973985820684) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963864884028997643)) (node (node (lf 1026915284114751620) (lf 963870381587251254) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 136347898544240) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 882795691481792544) (lf 16712130743) (lf 16712130743)) (lf 126452293746699))) (node (node (node (lf 2751602697) (lf 954863182198259752) (lf 2751602697) (lf 2751602697)) (node (lf 16040452263) (lf 123151745499194) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 1130517866685792292) (lf 66526426882121) (lf 66526426882121)) (lf 3244331)) (node (node (lf 14027202705) (lf 8456634408) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 109959619231816) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709958062288) (lf 6493929528659879837704) (lf 123709958062288) (lf 123709958062288)) (lf 3375461)) (node (node (lf 2080595991) (lf 819754095341912116) (lf 2080595991) (lf 2080595991)) (node (lf 14362935490) (lf 1026938371241181270) (lf 14362935490) (lf 14362935490)) (node (lf 110620845065368920025317422) (lf 7453232280287582666764) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 98964502642699)) (node (node (lf 26940786663461) (lf 864791191127326774) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1103500665089097736) (lf 7449747535) (lf 7449747535)) (node (lf 8523735135) (lf 1071961172301299744) (lf 8523735135) (lf 8523735135)) (lf 774704903854850076))) (node (node (node (lf 1663115) (lf 105559156588584) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 8456585274) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930391) (lf 1130534359494672422) (lf 136904298930391) (lf 136904298930391)) (lf 3473717)) (node (node (lf 14295670917) (lf 8412535047308448284716) (lf 14295670917) (lf 14295670917)) (node (lf 105015575691422) (lf 8265105227498765598796) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 936823494652723208) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 4362346513) (lf 900818889037381684) (lf 4362346513) (lf 4362346513)) (node (lf 1712329) (lf 1117019159478976602) (lf 1712329) (lf 1712329)) (node (lf 679987) (lf 972859988789952534) (lf 679987) (lf 679987)) (lf 9329164346)) (node (node (lf 783720904639398026) (lf 8265105215404137693238) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229187940496) (lf 1130534357749841932) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195139) (lf 7453277330577507614758) (lf 3195139) (lf 3195139)) (lf 9150485866255372320796)))) (node (node (node (node (lf 1597579) (lf 810742494416699432) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1035927978309894198) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922882998340) (lf 1130507970409906202) (lf 186922882998340) (lf 186922882998340)) (lf 3293455)) (node (node (lf 253969) (lf 963886874261880872) (lf 253969) (lf 253969)) (node (lf 12148170917) (lf 1008911877164236864) (lf 12148170917) (lf 12148170917)) (node (lf 1826911) (lf 1130514569895690302) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 153937533648904) (lf 918828889500385324) (lf 153937533648904) (lf 153937533648904)) (node (lf 55531042054213) (lf 9150548947436481200212) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023753) (lf 7969786148149640167432) (lf 15504023753) (lf 15504023753)) (lf 85771235835932)) (node (node (lf 55528894308389) (lf 1026919678603984948) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 125352782151780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 747682203089240090) (lf 8523817079) (lf 8523817079)) (lf 7516930059))) (node (node (node (lf 1155205) (lf 864790088797028392) (lf 1155205) (lf 1155205)) (node (lf 7449468971) (lf 109958276907066) (lf 7449468971) (lf 7449468971)) (node (lf 14564384919) (lf 134704670638112) (lf 14564384919) (lf 14564384919)) (lf 3277089)) (node (node (lf 5435957261) (lf 123152416636968) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 9150503904843137646664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967029918) (lf 630578716770140168) (lf 14967029918) (lf 14967029918)) (lf 3539285)) (node (node (lf 1286173) (lf 1008900882047959084) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 1117009263874408532) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307430383788) (lf 7674521151578461880332) (lf 130307430383788) (lf 130307430383788)) (lf 94565113888779)) (node (node (lf 1368103) (lf 1035927976698921014) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 137997836353544) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117028512710705334) (lf 999889283538255904) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 136347495825419))) (node (node (node (lf 109960827576452) (lf 1035927976698888232) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941189365801) (lf 8456454202) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769429) (lf 1130534359360454692) (lf 66526963769429) (lf 66526963769429)) (lf 3391789)) (node (node (lf 1269907) (lf 7084360466799689891884) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 9150593976835685220424) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 8781325793804024987656) (lf 7181475939) (lf 7181475939)) (lf 3506533)) (node (node (lf 6375858207) (lf 98963160514612) (lf 6375858207) (lf 6375858207)) (node (lf 15436792002) (lf 1117010363385987158) (lf 15436792002) (lf 15436792002)) (node (lf 1958062) (lf 7010555458514021908492) (lf 1958062) (lf 1958062)) (lf 100064886734902)) (node (node (lf 1333091880732508196) (lf 8265042165009354391606) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 1040505) (lf 1071975465952673824) (lf 1040505) (lf 1040505)) (lf 7527091322972686172188))) (node (node (node (lf 42333143932933) (lf 105560632983592) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466419) (lf 900825486107148352) (lf 1466419) (lf 1466419)) (node (lf 136903762026697) (lf 1130511270018580522) (lf 136903762026697) (lf 136903762026697)) (lf 3408183)) (node (node (lf 116560313335940) (lf 864785690750566444) (lf 116560313335940) (lf 116560313335940)) (node (lf 4362592289) (lf 112158642487372) (lf 4362592289) (lf 4362592289)) (node (lf 125909316706469) (lf 6272631650169745866760) (lf 125909316706469) (lf 125909316706469)) (lf 3424627)) (node (node (lf 2617548835) (lf 8486421107193269551156) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 8456634458) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007267) (lf 7231862349700968775702) (lf 2007267) (lf 2007267)) (lf 105561572507659)) (node (node (lf 95668988559498) (lf 9150548930943806783542) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 7969930279830390702118) (lf 3260675) (lf 3260675)) (lf 918820093407363100))))) (node (node (node (node (node (lf 548871) (lf 85770363420700) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 8486511180285328752694) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1130514567211335702) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 7674728336952530599984) (lf 3178761) (lf 3178761))) (node (node (lf 95118293082253) (lf 1026930672914726952) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170915) (lf 918839884616663104) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 1130534359763107882) (lf 50033349713947) (lf 50033349713947)) (lf 3473723)) (node (node (lf 100615985488019) (lf 94566456180780) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033730115) (lf 1026932872743518284) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 8781388844198808289288) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3449251)) (node (node (lf 12013838499) (lf 963869282344288308) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 1035951066711900256) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 7969786155846221561878) (lf 2056419) (lf 2056419)) (lf 112157300195339))) (node (node (node (lf 1089541) (lf 918828887084204072) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 1116992771602710582) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564368581) (lf 1130525562596212762) (lf 14564368581) (lf 14564368581)) (lf 3522841)) (node (node (lf 1187979) (lf 1008923970718318632) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1035933474525855808) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 1130514570298343492) (lf 52232909938767) (lf 52232909938767)) (lf 3244363)) (node (node (lf 50031738724379) (lf 954857687458938924) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115943860034904068) (lf 9150593983432754987092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136354878750920) (lf 8781532959386884407304) (lf 136354878750920) (lf 136354878750920)) (lf 112155286634507)) (node (node (lf 125905692565667) (lf 98964503085108) (lf 125905692565667) (lf 125905692565667)) (node (lf 13691871370) (lf 1117019159479009382) (lf 13691871370) (lf 13691871370)) (node (lf 8523800663) (lf 7969732114849716273178) (lf 8523800663) (lf 8523800663)) (lf 1117015862219309152))) (node (node (node (lf 13221798021) (lf 98963160465448) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 112158642372666) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943)) (node (node (lf 5436088337) (lf 1117018059967332392) (lf 5436088337) (lf 5436088337)) (node (lf 12886393012) (lf 9150539933640156676168) (lf 12886393012) (lf 12886393012)) (node (lf 53332689952801) (lf 7453115184498247565320) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 14832345243) (lf 1026915281496997932) (lf 14832345243) (lf 14832345243)) (node (lf 8412634141899923931268) (lf 1117010363385856086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929839) (lf 747674506507845644) (lf 62129856929839) (lf 62129856929839)) (lf 864790093830291508)) (node (node (lf 88859811120685952419553286) (lf 7527136373262611120182) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 1130496974085505032) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 972868784883023904) (lf 2056429) (lf 2056429)) (lf 136347898544139))) (node (node (node (lf 106507) (lf 105557411708968) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 125351842578490) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510288969) (lf 1130511269750145062) (lf 6510288969) (lf 6510288969)) (lf 3178801)) (node (node (lf 14161207443) (lf 8486313016404165951532) (lf 14161207443) (lf 14161207443)) (node (lf 96114251527134608588390430) (lf 109958679838792) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 7969687068957837836296) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 14966579351) (lf 864790092018352180) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 1026943867054456922) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 7010456384819777716246) (lf 62129856716849) (lf 62129856716849)) (lf 116553870163979)) (node (node (lf 58827831894059) (lf 8412634131997808754742) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553310987325458780586000) (lf 1130494775330652172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991329) (lf 7010555471708161441828) (lf 991329) (lf 991329)) (lf 918820090991296540)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150620974244193681436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510409228) (lf 1008906380545622070) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 1130525562327777302) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 7969903274725300846660) (lf 3260685) (lf 3260685))) (node (node (lf 112711552835717) (lf 954875276826345512) (lf 112711552835717) (lf 112711552835717)) (node (lf 819754100241744018) (lf 963875881829974080) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558295504352788506) (lf 1103496269726875696) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211583)) (node (node (lf 117659959222418) (lf 864785694911365164) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235326147) (lf 1035940072937799756) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 7969741112153366380552) (lf 1892579) (lf 1892579)) (lf 3416479)) (node (node (lf 15235080355) (lf 963869284760207412) (lf 15235080355) (lf 15235080355)) (node (lf 14564270217) (lf 1117015860944175200) (lf 14564270217) (lf 14564270217)) (node (lf 1859763) (lf 7969876227838769135638) (lf 1859763) (lf 1859763)) (lf 116556688949259))) (node (node (node (lf 2483134469) (lf 1026915279751708712) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 105559156588602) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 137999849668640) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 1433739) (lf 123151745499176) (lf 1433739) (lf 1433739)) (node (lf 12819292339) (lf 105561572851776) (lf 12819292339) (lf 12819292339)) (node (lf 105784551419033653416149022) (lf 1130522267282505802) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 963864885774172204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 1035944469642133588) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545429098570) (lf 8191327221019652587528) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 8456044555)) (node (node (lf 125906229436549) (lf 864791188308705334) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 136347495825514) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 747687700647411744) (lf 7986667575) (lf 7986667575)) (lf 125352782102539))) (node (node (node (lf 1122313) (lf 100059450884136) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 117654858416186) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1130507971080994852) (lf 66526426882133) (lf 66526426882133)) (lf 3457321)) (node (node (lf 14026940557) (lf 136347495776296) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 9150548940839411433544) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714764496) (lf 675614713043927048) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277151)) (node (node (lf 2214846491) (lf 94566456623148) (lf 2214846491) (lf 2214846491)) (node (lf 14430052547) (lf 9150593984532266614870) (lf 14430052547) (lf 14430052547)) (node (lf 61030076833871) (lf 972854491231813644) (lf 61030076833871) (lf 61030076833871)) (lf 1035926879670681652)) (node (node (lf 126455515504802) (lf 8265006136212335362102) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854109071898083468) (lf 1130514566271811592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941725) (lf 972874282441244704) (lf 1941725) (lf 1941725)) (lf 85769423487004))) (node (node (node (lf 1155211) (lf 7516667944) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1117019159478976570) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441764553) (lf 1130522264866586662) (lf 119311441764553) (lf 119311441764553)) (lf 3375413)) (node (node (lf 12147990661) (lf 819749694074175532) (lf 12147990661) (lf 12147990661)) (node (lf 105565935550638) (lf 1117002667207360584) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542276) (lf 855758700152094728) (lf 195719848542276) (lf 195719848542276)) (lf 3506539)) (node (node (lf 4362346525) (lf 8265042163909842763828) (lf 4362346525) (lf 4362346525)) (node (lf 1646789) (lf 125351842578522) (lf 1646789) (lf 1646789)) (node (lf 974899) (lf 855766396733489174) (lf 974899) (lf 974899)) (lf 9329000506)) (node (node (lf 90068884532267570048622602) (lf 8486457137089800208438) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085556881) (lf 1130514566540247052) (lf 123709085556881) (lf 123709085556881)) (node (lf 794689) (lf 7969930278730879074340) (lf 794689) (lf 794689)) (lf 864776897476165660)))) (node (node (node (node (lf 1597573) (lf 1116978477548830748) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 1035927976967716918) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 1130494776270176282) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211535)) (node (node (lf 7527046280383705464964) (lf 112157300195368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328347856932) (lf 105561572720704) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832804045) (lf 1103512762401538096) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 5972877321) (lf 900814491930394668) (lf 5972877321) (lf 5972877321)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 7010555456314998652936) (lf 2023655) (lf 2023655)) (lf 864776894657298439)) (node (node (lf 1351717) (lf 1008905280094470196) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1035953266137808996) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 7969930271034297679894) (lf 2007269) (lf 2007269)) (lf 117656200593419))) (node (node (node (lf 1122437) (lf 1116987273641295912) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 105560230330426) (lf 7449485359) (lf 7449485359)) (node (lf 14967054551) (lf 138001863180320) (lf 14967054551) (lf 14967054551)) (lf 3178785)) (node (node (lf 1140957193) (lf 8456454184) (lf 1140957193) (lf 1140957193)) (node (lf 12282290327) (lf 7822338331533634011208) (lf 12282290327) (lf 12282290327)) (node (lf 123710025162911) (lf 1130534362313244752) (lf 123710025162911) (lf 123710025162911)) (lf 3424597)) (node (node (lf 86871888846986) (lf 1116987273641672748) (lf 86871888846986) (lf 86871888846986)) (node (lf 125908377215173) (lf 116555749605460) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 6493929530858903093260) (lf 15906676941) (lf 15906676941)) (lf 94564040146951)) (node (node (lf 1026919682161262724) (lf 100061598400566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495239061920104460) (lf 1130480481410842632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577781975) (lf 909817289648668704) (lf 16577781975) (lf 16577781975)) (lf 7517061131))) (node (node (node (lf 4899282953) (lf 100061598367784) (lf 4899282953) (lf 4899282953)) (node (lf 16040583343) (lf 7114276922) (lf 16040583343) (lf 16040583343)) (node (lf 5973401673) (lf 1130522264732368932) (lf 5973401673) (lf 5973401673)) (lf 3260715)) (node (node (lf 1204243) (lf 136347898544168) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8486511190180933402696) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 7010438362724686807048) (lf 123709823844560) (lf 123709823844560)) (lf 3391845)) (node (node (lf 4228112411) (lf 819754095744565300) (lf 4228112411) (lf 4228112411)) (node (lf 15436677314) (lf 1035945569556414550) (lf 15436677314) (lf 15436677314)) (node (lf 110621361578709332299202606) (lf 7969741114352389636108) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 98965375664180)) (node (node (lf 22542605918217) (lf 864791191529979958) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1130522262853320712) (lf 6375989323) (lf 6375989323)) (node (lf 8523735103) (lf 972885277557686304) (lf 8523735103) (lf 8523735103)) (lf 9150359765465805717532))) (node (node (node (lf 1155085) (lf 1008911876090232872) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 136347495825466) (lf 97318457409680) (lf 97318457409680)) (node (lf 136903762043081) (lf 1103478677137915946) (lf 136903762043081) (lf 136903762043081)) (lf 3506485)) (node (node (lf 98966516678788) (lf 819749697295401004) (lf 98966516678788) (lf 98966516678788)) (node (lf 1581121) (lf 8486466156383682871372) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 972852292208558088) (lf 195719848296484) (lf 195719848296484)) (lf 3482023)) (node (node (lf 6510092321) (lf 900818889976905780) (lf 6510092321) (lf 6510092321)) (node (lf 14027399305) (lf 7517061210) (lf 14027399305) (lf 14027399305)) (node (lf 1666396739890462770) (lf 1071939182068498454) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026926277485690944)) (node (node (lf 783720904639398026) (lf 8486466144289054965814) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912656949392) (lf 1130488178931875862) (lf 114912656949392) (lf 114912656949392)) (node (lf 3219847) (lf 7969786164642314584102) (lf 3219847) (lf 3219847)) (lf 8412634117704157593628)))) (node (node (node (node (lf 1335443) (lf 819749693805658152) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 100063075188790) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564368595) (lf 1130511268944838682) (lf 14564368595) (lf 14564368595)) (lf 3227927)) (node (node (lf 385041) (lf 1026937269984591912) (lf 385041) (lf 385041)) (node (lf 1482931) (lf 1008911878103760960) (lf 1482931) (lf 1482931)) (node (lf 53332690034775) (lf 1130517868430622782) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)) (node (node (lf 153937533730824) (lf 9150503889449974857772) (lf 153937533730824) (lf 153937533730824)) (node (lf 55531042086981) (lf 963886876946251860) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711999689) (lf 7969849198544423469064) (lf 16711999689) (lf 16711999689)) (lf 1116978478823964700)) (node (node (lf 55528894341157) (lf 9150611980239078457396) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1117018059967430756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 792718200034033690) (lf 8121147495) (lf 8121147495)) (lf 136348770959450))) (node (node (node (lf 11074117765) (lf 900818886352863272) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 109959619084346) (lf 4228243495) (lf 4228243495)) (node (lf 14967038163) (lf 138003205521440) (lf 14967038163) (lf 14967038163)) (lf 3293473)) (node (node (lf 2214731785) (lf 123152819290152) (lf 2214731785) (lf 2214731785)) (node (lf 12953510069) (lf 918844283602698312) (lf 12953510069) (lf 12953510069)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 18143888236557) (lf 8486529189186280128556) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 116556689178708) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 7969669056758351577100) (lf 1957999) (lf 1957999)) (lf 94565516541963)) (node (node (lf 56628540153895) (lf 100062672142390) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 1103472077786349576) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 1071946878649925664) (lf 2039929) (lf 2039929)) (lf 136348770959472))) (node (node (node (lf 109960827576452) (lf 100062672109608) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416605737) (lf 123152416636986) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 1130496976098770982) (lf 6510288981) (lf 6510288981)) (lf 3440941)) (node (node (lf 1466515) (lf 7379508371979579588652) (lf 1466515) (lf 1466515)) (node (lf 34638576148527) (lf 1008916276150272072) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 693629111553441800) (lf 7181492323) (lf 7181492323)) (lf 3539301)) (node (node (lf 10671579287) (lf 98964502691892) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 117656200757334) (lf 1646665) (lf 1646665)) (node (lf 16040902830) (lf 7969786150348663422988) (lf 16040902830) (lf 16040902830)) (lf 864791188308672523)) (node (node (lf 1333088032240467976) (lf 900819988146356278) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53331750395977) (lf 1130485979237498892) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040497) (lf 7969741127546529169444) (lf 1040497) (lf 1040497)) (lf 819740900128636956))) (node (node (node (lf 42334217805837) (lf 105561572507688) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 900825487046672448) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 1130514568553513002) (lf 136904298930377) (lf 136904298930377)) (lf 3424567)) (node (node (lf 116560313417860) (lf 94564040261676) (lf 116560313417860) (lf 116560313417860)) (node (lf 4362477601) (lf 8412724216084984234060) (lf 4362477601) (lf 4362477601)) (node (lf 15906676933) (lf 6493992579054663139336) (lf 15906676933) (lf 15906676933)) (lf 3506547)) (node (node (lf 2885984291) (lf 8265096207105371308084) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 136347898544218) (lf 14027399365) (lf 14027399365)) (node (lf 2007251) (lf 7969732112650693017622) (lf 2007251) (lf 2007251)) (lf 1008916277022687304)) (node (node (lf 1417261) (lf 963870384271835190) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 3285391) (lf 8191327237512327004198) (lf 3285391) (lf 3285391)) (lf 9150503880653881835548))))))
set_option maxRecDepth 524288 in
private def p26824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31411b806901b2001e1ed8485000d19ae2e3866b1d4e01bc742808b04a63b4c11383bb831607f2019c17f00d60f0c1dd8cab196600cc183800e9db700d402f4ed381163aa618082b305dd022e7428c5d1d4e022c63a8ea903ae3b6a754cea91da53b6615282f71c8d3b4e63a8ed91932092476e8ed30cd63a9c1098c87047201ac026816919763a4c05286190bf6191c75282a51dbf0c041774edd9d4e310c04580bf1db73ac45ee4ed99d0a317463a817d1d4e01bc33581ff0b8e096c113824f03fa007c7618c2900d23b6476080c518853b661278ea700de022c74980b302d232ea760c233009a0294750861905ee17ec1778647054a070a742cea7011619ac0ff8217043a00fc6438c9900d608c4760814d02d2059465d8c1118863a4c02580c5014a18642fd86471db231d47428ea11d4a0bdc15282ee9d0b07647424ed99d8202c476bc1831d970acc0e64ec198863b0476b8bdc9d833b2c7604ed79d4e00fc045805a9c8f099c72381c29da31c2c3224ea79d4e02b476b4ea78cd63b3462185c71d4e08ac76b81651822044c7684ed78cd63b3476ac2491da70c041794ed197ba3b3e0218e569d4f2fd43358ecd188602e4753824900ce07fc10881fd18ba007c011802f1d8630a409f80810c1617cc3148ecf05e605a40b283ab1976304465980d9090a04ba767c66b06023b362e38e9b845208b4039824f0c5d022e33585c7014e02a405582f304e2022c11486a9845a18be0c281fc811719ac05480ab05e609c464c82f71d22029c0ff808b019e032c1d38cb718862f746598ea7056601240368c750466076474d45ff8e1a185a003c12f0c5618bc2fb85ff0c2e1aa4052800707393ad631786f30d513a760528e9d0c6d04de03881369d2f3a5c09f806f17e919ae75a866b19320c0417980a904e519ae0dd8c870cd6080462e820317ea3ad46218ec717ba3b340b28ec89d9b0bd4765c2b51d93044c6084ec7807e3b16065805a9d87058473c4eb58cd606ec64380ab0162092464c8201040631745fa803f1d6a310c7428ec18226304475ec0db02153ad605581bb190e19ac1248c99040231741018bf5056a304401f8c4302263a1602d8bdc8e73188437986488cd71ce475a866b057e3af417a466b9d6a0c0464c87390cd63a140d98c5d03aa31d475e8ebf85660bd275ac7391d7a0bca39cceb50e713af633580ab04a6092463a8c9903b207545ee8c5d1d3300e402d47398e721cdc75481bb190e02a40b4816502c232ec6088c2901b23a647444ebb875a0e7275cc7110df106ee03981ba9d6f0eec1d3466b905619ac75ac16902c232ec6148eb3890a3a22335c8390cd6178c4114eb1806a016a374c70f0dd11c8606e813a8cd70bdc41988210e4a06ec64381e70e421c8c4158ea90602310c64c8e9b018a32dc7508e93073219ac65d8cb309760fbc1d34eaf82ca036c756c2b502153aae32580a50c0618720ddc24f03f106ce0d9801503753aa66218ea7829a053c0a88c2918223a8e0388ea29d4b06040e14ea381c604ea750c2671d3f02943338e9d8e16185274dc0c904ce199c2f98615014a0f44744466b818a099c333866b0be617fc30a863d014a3a4c65d84bb097e05e409e8e97026e30a274ccc2918863a5c74980690b92121449988ff03ce1f54097814b0c5618bc01e80970bee17fc1d686170d520e740528307018e32ac1e18cb69d2f04f409f8bf51d2b00f40494e9387ae3a267288cb29d0b3a247428e911d2a094c1248c7519323a4c41b85dd10713a4e0ec8e9317b93a567428e9105ea05946088c431d26044c5ee4e939d0e016a748c0a901560bd2747c2531d17060c0e64e899d123a1c7458bdc9d1b05940854e8b8b8a32e408c8c429d1314842e28cb91886018408c8bdc9d0b39f42e28e849d0f171c2c3857b007200ec2834e8599720ad4608811518853a0e00b8023036139f673b8e7c9d0300ec1c04e7f8196017a73ec9510bbe253273dc5c90b1215ec19b842a9cf301c409d4e778bba0bc62f2894e85df0bc405882ee9ceb16641998497085539b67368680831f06340c78592811302241e74e73824e0502738c7050ce31c3c3384e6f830e009233dc7110cf539b6388866e9cd7100420c42ab82060aaa37ec6fd0aed39a631986b78e0e1ada733c05708ae336a344c6cb0da61a22732c6b30d871c443614e63892a052a730c6330ce71c1c3394e5f8bbe251a72ec01f004213aa218c5af08a6040c218457d8b0e15f471141f5849e07d272dc24d03ed17c6190800f0d361c2c2f84e59802600841a24e5781a2016a1c7c38f00c1395615080df01ed394e18883a49ca301d418883aa9c9f036c07b4e4d8a1e164a725c0f7003e06da724c2691c8f191438586668d1b1c2c3464e4586ae16dc1aa4e4386ae390628785170b25061e0c381890b2538fe03a83aa9c7b0a8c07b4e3b8716017271cc493079538de24983ce9c6b0e3402f4e338a761742718c38700bd38be125855e874b01d41d24e2d8b02111c52744cb89961742715c3fb015212ea714cbcf090a2f62713c36b06120d5a1c0c0d307020172712c1af035200922bfc5890afe388e24d85d09c431c1436bc70f0dad387e2c4857f0a76387624985d09c370e5c2474e1987e202ca70bc40b081a00922a3c5450a8e029270ac49f08061222709c1bf03b92c161f083e51609) (q (ReplayFast.packedGroup 6 0xb6c4ea4f6f8bc628827b6c5ed17613dae16e89be9ed307c432a87010c8e3d9e77b8f658a1215627b1c11317753d862f28bb09ebf0a041494f5d9ca232727adcc9d07b232927abc0711ead3d660b082f49eaf07ec0fc801f016239e27aac17b03f53d4e0af8ea29ea301c406e814502713d3e14182e105a53d3660c852d184138a67148bba895b04a42568c269e9714542ad4f49846208cc62f47378e6e096c79f838e9e430f5c7904f4782ca0ad417a4f4581ba3b0a74ac0a9015a3a527a1c5fb18613d0615181b08e6f1cdc79fc2570ab93cf67948f2c8e6f3b0439b8ead029a3ca279dcc3902a2301a756c14d1e76004c7568f2c9e773cb415a8e9100b524ce1408f1e8e6f3b040a68737126620cc48181d902522eec794c0dd1cf11cde760866b03763bb47948f2d00e21cda796cf1917ee053c5fc4f298cd606ec7608eed0a5a05347518eef02b2053c7798c409ddb0534618814f02a230647518c008e6f08cc0de804d0a5a3bb40ec873710721424724c5431ca23922776c14d17722f3c0aa83ab1776008473c4ec184b61552743c04d0c3619240528553039139fe0f68a17814a17fc3294555942e155250fcf29143e2fa250bca1706f6018250bc37b1d0e018c05480ab1d220bcc161852a90d73944656866d81a63c12301c3d907aa39445f78cad06ee17de01a8e7e8aab19b4335838f1d5e21ac2aa83d91e4d1556335838f1d5e19b44358bb9018a013411b8ec1178e01ac05285f30c2e18742fb86030ca61bd411b8f2d04be09847288bcf0a5a155428481bf1dda285c16181150a520de45eb4f2d830201ac0f6852d1e4d3b06039824f03f207f40ff8ecd042e007c0bd8f2b1d863b040348bba90d703140ec886b00e6093c0fc81fd1d9a007c0118ec31e5a3cbc0348f3982262fda796c3d507b20f6c1d58cad1962033c0b480b290d73cb44358f3787b2394479ac113180d3cce7288c7e9e5b01ac2fd486b83b203142f985fb822630022f9c04d046e029430c85fb0c8e18542f9866703023bdc7528ec10a120a9443582ef11a20bdc2a4826c8cdb0e3c335866d1e362ef40ec8f2d1e63394461c4f2d809a08dc03683d9014a185430c85f30bf6199c3238f2d18623cbe039824f03f207f40ff817b1d813cb602682370a5a3a9477b88d1054a152417782f704d93cae0ea81d917813ca61038203189119b60268237006e016c05480ab0196034c1798ecd17c630ec17b81bb00ce19b41018c308c131c043044f279ca22f3a1c7ceaf000e2ffc6178113022a2f146378037071d3c962968c689e470f64790ce5118d13ba602580a51dd2041278fc2931cda0b4a78ec7110d013c6e06280c117792a9e5538eed0a922aba78cc15102aa304a50fc20117c9285e5108a1f0a92285a306c70d0c193a7e74f82689e2f0a947524f158bba29ca789cef319693c467798bf29d7315dc75c86d49e1f17545bc4f0d8a9215045bc4f0b819e3c2601f80929e0f01b4783804d02ca3bcc64281591e120294750861905ee17ec1778647054a071a784c1651de63214242815900da013478180a51e0f02d406480c119022f1c782c3771df53c0e0ff806d009a185c30c85f70bf618ac3528647038e07141528009001a3a4417a812f073a02bc09e83ad00fe02645f44ee79dce191a780c04d1ded39266348bcf1dee03047244eff829e04fc05280831dfb1854385860a9df700dc02e4ef982f607f277bc18103893ade0378eb69deb093c0fe4ef3888a12f2778c3d90fab39446464007800e1f543354eef9ca23082772c8cd03ca21ba771c0391c6919b606483d50cd909ae13580a49daf0204133860d1da71c343344ea7806e016a3eacecd0376094c2e482b305de3a4417a81cd05ee02b40a6816902c20054011817b0306052c1d58ed31d4e30cc60d8beb189a31e464a8c8d027e121410287d49d4f012c76b8ea71dc608041018be49d4f012c6288ee51d4d3b5e2e4814b17d2312460c8c3118fe3214103813f090a1f52769c165015a06ec7698c00800f094c76b80069ddb2acc556854d15513bae43d887f0a8621f2774c61f1dcf1c0430c466d814a159c135c61d04d6180c3364edd80b62eea765c52d180d3ad6034806b18313a1660d81551805181660c81551801001e00382531d95001e2e3825300de0eec113866b002a007c0118ec30c0a3b84054814d02d2025c04983ab075a04f400381651d09001e00f8ec302f600542e382530776089c035823d1dba012c0038ee51836325464680d907b6121429683a11d6a04ba772c1db04023b8c02d8bce9dc708f403583d90a5a24cc0f686530bee185c05280c5182612146204007989a30546168c5918a2036406280069dc3094c75f4edd8b8e094c1dd82271d7e3b4e00f8ec3004605a40b283ab18062ff45fb8c07181e0804296848512653a167428c008c0b19ac159860490d70794439854d10d51cde41988390a9a20c2302c01f1d86008c00a85c704a601bc1dd8227037a0b5c1778e9105ea0bdc04b8093029a05a40b283ad027a0eac3028c0318022fe46078bfd17ee301c11b806b018a0f6c24282010e6e3a82302c5c7044e012c7428ea70a5a181442f4ea7847a01ac6468c51187232c410080c507b63a82302c52d106621b445888d1050616a4154867d0c0a1a0c169848518b2080464a4e85986231e460c8c8518fe) (ReplayFast.packedGroup 6 0x30b44ef8be29e3f0b3c0f54f098806127c2454edd893e2e124a5c16104920bca423c06b03d520467c080a48c7f091c13980a91e51156e12f82611559128612281fc877701240b68f5300e20b7c15288470b1616042ad82f7102202c40a6816102c60af41dd805512962de43dd8edd022621ec6078c0101ba08ec09c82e7027a1a54368861d0c7e029425081789dbb012461a8c41186208ec17386951d5b1b4430e80a507ae3cc24a5c16102c602c44a58c3515d3310454dc5db14bf1574621494b82c202c4089876f10f52046794816c8d071c3c341455b82da0b7c423804f1ea601c42c585810b8e3dfc61f85550ab6044c7bd8c031ea2037415e813b048e02a41dd82730456065c264455b9ea601c42c5858118663d1406e82bd0276091c4a54555809e3dfc61f81db09922ba461644c982262ba45fe416d85be211c2648c1b182605b45dd81d9182e0adc79c416d9826132460d85c9006e016c76280ab01a6052c2ae8c231852159c408816f02da2ab42aa83028a2b145412a855a89933ddc5dd84c90602297c60e84c905be211c06d8a9b0162091c125810d182e30a415f81d71826305408c8043184a03f421c846d1dba309a54dc4c901b60b7c42385c91536305c15f81d7182a010c07b814b019a2d7e10e82768993211c2648a5f1536305c0eb8c1515d30a8c2e282cc95370adc16f4a5f9e3e2fda4a5c0a904f113262648c250b9216042c4824918260bcc0b2816917ee309c22384d11ec5132642385c90af6162460e84c915d2305c4a581d7047e036c60a82a3008603f407b842b027a140c0d981b703fe0874108817b17c2306475a80b7005207b404086598cb21b4430844c9984a172406a8c231826135c2648a5f171a0b6c54d4ae9848e09e2527c0cd043a09ca51ec2a3059927e62ef8aae93bf01bc066821d1e1123de0c5824d03f91de632c800f0da218023b7cf531479193e12381cc894f19d423bc6f70c9d0b7e3b784771ed63dcc16b8847149e01c47a98f5101ba04e473c813d016205340b18f1505be129c089805718821de451085db1d5a310a3bcc2e102060a9c5af8ae9185e0d440e944a79ed63dcc16b83030b8e2edc25382a7178a1de41dd8bc1178e08ac10288f6894f2f647b58f7305ae28842ed8ead17b90b7e7bf8c3f17be2fe46078bb900ce02e4024805705be129c4fc82e10bb6277c60883510ac127e6574847306e62e342638c08894f27e41708b5e85bf3dac16f8a210952280216fc2df05c22de424f84a71d3b3a740bc4f818de6186a7bfcf6f17f204645dc4f6f822e04545de4c3f981a30fc0898bd69ec710bc2618b4c949f1dbc7b58f7305ae293c5fb8f1f177600dc02d80d106053c7e0898c129e3317141644f1581523a9a527c76f01b6042c08780b10152059c6138a4f1dba15746144edd9826176c5c684c3087a3092527cc270ede3dac7b982d7108e17242688ead08e630a403185db1776015c57444778ede3dac7b982d714ea11dc5278bf701b6042c0b38c270bb630a4756c3031c5b092c2ae4a4f9ea611dc53a876f01ba39e40588a3d82c6303c2ed89658aba304223bc76f14ea3dac7b98477058a3c523bcc2471d1511de4df8103149e1dbc7b58f7305ae211c3bc82c918260c0c08a8113184a2eec23b895581a2018a3bcc9bf0206293c0808a5714ea162406e8e790152058c71682c908ee11d451e806314be015c2518bd88edf1de44aa876f10f630740808a5714ea162406e8e7902c6328c25484a3149e38b452f8475059125760ea8c4e8edf1de44aa895d0ede211c2e38f451dbe306c4b28c150332075439b8c17044e094c1dd49659e8a3b7c60d8e911d1e010c60b81d91db925563bc876f1f0d1de67b7877912aa3d144ea8301108e304c4b282571d5a0e3a4b2ce91140228842c085891e8e0bd45fb8169184e12a425189f91412111c23980631ec525563bc86811f062552340c28105a61a04388866f05291de67b782830ef2065c78c82a31e3e259278cc8471e320c047bf82f504ae0e3c7a28ead983607645dd8ead0aa93dfe78c8e9102c205946098f8517ed3c6643d8c1d186a3ca405481131d4e2f323bccf6f108e3e043bc8f831e8a0c047bf8f19182a306c0ea8555182e095c28a81d29f0730740388f868ef30bbc3bc8f8318391b1638786c49f033e042d48283108e17747c582d30d021a1438887070cde19fc14982a9033a06fc7c685df175d3e362ef8ba50a362e6a7c5cf81134b177c4d24f8986ea0fda7c0cf811ec33d845d94f879f0630747488f7f18263e160898ea717753e0e06e8f45027239e443d80ef015230d402d811317993e061418f6f155e0b4c34087110cde0b1414a89a69edf3dbc17b82ef10f6040460e85810b120b2c7c0849d0206178c5af844708ea17bc5c64f8180e2328c7a7c1630e4121ee60e8f531809211e43688d1108e0b6c170887b10be0b0c7a74f7f9d5e3dee7a28bf6908f23442f188468d6b1c3c35a4847908e21ea7a7c5dd119d211e4368f4f0d023dec38888cf0cde0b144238f7d85020a527bdc5dd11a13de65e68f7781a23a9a7a7c86d11a23d3c169885f05020afc4234f75875632727b8c1fd18f53dae17b8f711ed629d27b9cf71146d23de47b89029297305c60e858b0b022fdc15e82a71ee226fa47bc94b05c223da7b8cf7105b20b845574f719442))) (q (q (ReplayFast.packedGroup 6 0x2c405f80c318762f8c75b8ef918713e660c180431e813e5e3b2816316bd3e5605883d91e9632ea7c9c52d19613e3e1ed875f1d253dd61218c869df314b452f4ee785f209b2624cf8310f63122756c113187121ee0588e8a8ecb17fc09083bb1ea62ffc7c18c011ca2301c2968c110ebf02c47a545ff82420eec0b181611ea6053405880ad0092162c2c081bd057a1d942ff8bf9180a303c05f823f189a1d7c7ba8f51014a2f7c30a861900521c2c380860b0c8e1dbc0eb8bfd042230040c080dd039204e4284813d0ac2020460881e50bb627123b7c0b1015a3a940e18ef918011d7e7a981610bfe301411f8bf9017e1d942c58581037a0af409083bb00920c0c60181d905f21d7c3b745ff809e17fc43d80bf1e3630ca43dc5ff10f607640898c3290f71d940b1814d009221ec11f811318823d445f1806717ca3ab43254be5816202b475281c31df230c22ffc1630bfe2d7e0898c4095370f6c74945ff8bfe21ec3b28f5302c2162c2c081bd057a044c54d8864838f3b9c0e34a9b81622a6a34aca0305b626da2ffc0b1015209e40eb8a3d0eca058c0a680b1015a012417b887b047e17fc5af8c4918b2257c0fe8be502f61574033869518ba176c1734b5f82c608446428211029a02a405882770aba08746438be907b6176c03380a505ce186c379869295d330c41088c2c947b02a405880bf016e30b45af8be28bff08fc3b281210776058c0a680b1009217fc379869305ce044c5744765947a1d927c5c0a9016209e23b2c121077605847a9804917f2301405f823f1f160c0c31781d905f21dbc3b282e10ef91dbe7a98bf902c2301417c8163181e31340a680b11d4207fc7ab8c0103ca1dbc51d4f8b9ea6058c6078c4d02c2301411f8bf9017e04841dd814d016202b40248f75014a1854385860b1ea22f7c01480dd027204f40418081075a07fc1d38f57180e300429689649eeb01ac0338c0118ab257c5ef4c4d87ae311e7288c06947b0584153868e90f70584347c113186919261eb80a48c5f32241538c028bff08e40c0806b0c36192405281c90a12153c2b08e93197513267b58a3684bb003c05285ff0be9014e12e81d703b216fc0278053045e08fc11c857b0c5e313c180869d099230b2317c04f042231ec180869d0d1e13262648c3e8af7313463c80730c5d014e12e81d703b216fc0298c4d1866044c60182a31d5e0c9e18182cc80a716fc12e81d700a6015402b857b064e313c616869d14790c9e02482110d1e044c08c8a3d1ea61a7475a83268d3b0ad476f43279ea6172443d8ca10546010c06d814f01fa03dc6238415084e052c6518c9b00de033410e809703663d041d684ed00460c9c34e870d0c2e02941eb8f74947b044c0278c3f180a0c04264468f986a0c0451e457b8b7e315451e8c5504220b5c2df825d00a6015402b80490b16160417b868f186201ac15182c9054a0af47a98c1302ae3e3c2bd468f98aa16fc12e805300aa015c02481190d1e32a615182c88d1f054c17b821105ae162c2c082a5057a0afc7c58f930af73d4c2e4857b0b12010c06d80fd01ee10540a5806f019a087404b81b3075a13b419d842b188e309c65482cf064e0b8c34e870d0d1d3e4e6418c8501b6311a7c5cf5304223ad40a982f70b923e3c641804301b603f407b8415084e052c63e806f019a087404b81b31e820eb42768023064e0eac34e8c7f0e1a0f5c7c54f8f83021a5417182e7059e176c7168c288d2b1a4434a87010da2191c30e81c9014a14241ed8e2f1d251a7e34f8c28842306141084c5584ba075c02a8057009230b4089811918aa2ff27c6c2450ab9315e1d58c5098ab315c06d8c4718b23d4c60a8c2d0b7e17242bd85870b8e315426983891f1a14ac213850698ab315c7c78c5501aa3e461c483fa9f1f01a40a984c707a6029430a870b0d6217941f44f8d871210f42404c4782ce10e4086469f859e321a1d4c7010d3d097612e8c6f023230ba192c24518bd09761928c6504ba090c117855d18e90c967578f8e84bb09745f38f8d182e014c02a85bf009231947c78c2f064a0ea4631830303b60b341518c46864b04fc06d8067064a029430a861b0e161bcc3058693010207fc21e810d021e02b405882a503f2317c16785dd05d13e367a98f8e9f0f044c6174325864a31940ab815b1f0d0c967a28f8d182d09767a88c1704ba0c947c6c14f185d09767c68c6303b608d412e8f49188e319410b87369f1b08bc066895f18be08ec6328c67860209e24afc06f042607e2192cf51182e16fc1928c67188e0a8c7c682c918be3e4463282cf0bba257a633cf51182e01a401e805500ae01240cb81db18c60ea405286150e161ac463384270706120c25f8309068a0eb41e183e718d9319e2bd85870b8e141c1bc852a864b3d4460b8069007a01bc029805500ae16fc024858b0b020a4416682c905ee0a947c88c65057a0c0c06d80fd082a109c6338f93033a0c9434e870d0c2e02941d4cf231c5a31d2192c325064e0c1418383ad075231a27c9c0cd00de311c2ee821d05ce06cc04b869109da0eb4380869f064d3e4615a8f8f985e044c5ff4efd9dfa02927c6c03f042e06140d84f8b8c2e02927c3cc171ea62ffa7c2cc79059e32227c1c07311ed0846039821103f530fe7bf8c3e9ef717745d04f638b7e0b22746c0db1d193ce605f80b71866) (ReplayFast.packedGroup 6 0x1bee2b0805102ca2594181876f14be21cc37d8c2f18ca31a463185db17c9311e17c8a968df702c462386fb03b2075c2bd4c4782ca0c0c05880ad02f605f47b881fd0af6176c6188c7f17cb0be42428a968df70f6c0a6804900d2029430d86f30d9e186438086470c2a1c2c3338165060618440e182a5188e176c5f286fb187212147cf4c478a120f6c0a680b1015a327463d8c89090a07f40fc802303fe0d74134842d0a9212d25f2c5db0df60be45f28f9e8df701a41ed8a970df62f962428c8c94bf01440b2830307b617fc0a680b1015a305c60e8c13183630642ed81d905f207f43be817b0df51dbe028816512ca0c0c1ed85ff029a01ac3b78c17183a304c60d818103b20be437d496587b615842ff89650776305c52f8e511e99297e2ff814d016202b402481fd12be0844011817b17c23054033802903ae28f605286318c221854284870b0c0e18c24b2c3db0ac201440b2814d016202b40248069014a186430d87010de6191c367876f10e625946178c35187230c457485db090a07f40eb84b5003e2f9421682a5021d25961ed8561029a012403480a50ede21cc30d86f30d9e1854385860b00a2059405880ad147a176c4b2848518fe07e44af81ff1df22fba51ec069016202b463d81f912be07fc77c8bec92cb053405484b1097e130c263896519063e4464049658bfe02c42e4895f029605c44034873816202b41c883ab004607f4799476f87b615840a6804900d2029430d86f30d2601440b28e510a9f05342a386950a9e327234ac5db059e0bf417245478a8e30d2322c52d14ad1586028816505c617fc05880bf018202dc0618c13186a31046218c3317c630ec4af8eb71862151e61c82cf0a5a121452b405185c601442ff814d016202b40248bf717fe303c0348547189a158460081fd004606145fe81d71f2e304412086450c22030405b8c55180519162c085890a120d741ab837986f2111a308ceab0389158602880b112ca01441718c0f0bfe2fdc7288c070a9f12141f3c52d1e1d0b8e028816717fe0b8c0ec8c031f2e17fc5fb8169180a075c5fe821118020b3c2a38069047e2fe405f814d00920f9c60881f10ca61c347288617180e0f6405243e782ce01445ff82e303b2300c7cb81d717fa08446008c110a5a311a171c05102ce2ffc0b48c0517f2162c2c082bd05c63dac7cf85470bfe2fdc034823f017e053402483e70c961b4430e80a50732311a1f3c23f03860b6416e887285c701440b38bff0a8e17fc5fb806902d2301411f8bf9017e162c2c082bd029a02c402482e3038a14242a78561180630447288c0707b2029430a86170e161c34305865307ce3004167852d03e1153e2a385ff17ee01a4602814d04b60c0c7b98f971822153c37d4547816202b40bd818103fa3002171c04900a2059c0b48c050bfe2fdc5ff8bf9017e0b8c034823f0b16160415e814d0162192c32286d10e16187433386110c5e0c0c1368f730a8e2592308c16700a22fe405f85ff17ee01a45ff8169180a08fc0a680490c961b4430e80a50c8e1c0434886550c2202c41f38c0103020b3c17281f10aa225921f3c5ff02ce2fdc0348bf9017e02c405681f912be07fc77c8bde85c701a411f814d016202b43b7864b0c8e1b44380861d0d22029417182cf180207f401183ab180e0f644b24051829a02c4024858b0b0204040898f870d2a014416b823f054e0af451e8c6714be02dc7c783e717ca2f8c323895f0e0230c43488f989f1f0b5c08085ff02d5297e0a682a7047e28f46338069016201245f2864b0da218740528a5f13ab0f6479843e7854e319c16b8303139a0f9c4ea4e8783fe07e2633c5ff182528f62ff8c1303ae0764153823f029a02c40248069186628f45748181059e271417186910d261c0437986471d0e07247c78c4280a3044c0288c34954f14b463d46fb8482012406080a50c2a186438587010cce191c13681c50a821424553405182263ce46208f870bfe304c37d80510bfe304c034814d01620c0461980c114be30cc1ed8f2f0be630c237dc0a9016207646338c328d2b044c2ff86951e721bec6094f3982d230d237dc2f71f0e044c05480b11f46044c34a8c4105ee014461a463186ae0d7c02c46018e1e1bec2bb40519f0e044c05882ef054a01441208a5e80a3012406c8e51187212141eb8069020205340278be50c961b4430e86010c4618c40528105025e3c6c0618051187e10b409e8c3b1e720dcc0be8355060a003a34ac2f71f0e044c08085ff0b16160416b82a7057a1a547b58fa118260f9c7d38fab90ca3ea616d884e9f4f02a405881d904f232521f3c2a7047e040402783e7187d3e960ff81ea9f47076413c8c3287cf01a40a680491ca210dc61c84b907320e5c25f84cd1876030c05286150c321c2c38086b10c8e0f9c02b8be49f430b5c08085ff093a05aa7cfc6951f370b6416e8a5c939b273454b82e1145d38f60218e3c9f330b3c1714f97816215727b8c0b1015a05ec0c08f709df300a477c4f8f8a12158277cc13f01011d96643821118b917fe2ff87651f0e3e0c7cb8f991f1e3be27ccc06b00da3cca77ccf830eca3be40898c309df31d940b0814d015a012477c8113186a3e6c11d802901ba029409c8615027a1c2c305808103fe08147cc8c2c9df302dc77c4f9d847608c46444f9b9ea22f8a77cc1210776)) (q (ReplayFast.packedGroup 6 0x3d02347c049005605fc3bc81f08067014405880331ca23d2c749439387ce327215bcc11194a03641678132806700cc2ff80511f063ad40a680b100920adc0b481670bf22f943478e5107263a5c315870d0c2e2d7c0524e97825e04c406c82cf18091a3e5f282b702ce05a40198e970d1e39445afc75f1eb60b3c52e8a570aa2044c621468f9d2e2f940588051056e05a42fc8167006617fc7c18eb5029a02a402480a50c2e1c3431586530d4a2d7c7288ec901b204cc167868e9d933014603855507453a5e1c982b780a23e0c0588be5056e17e40b28eea856f2f9402882b71eba00cc2ff8f831d6a053402480a51d52186c37986cf0c2e1c3435286530c563ad40a680a91d2e04c4097800b06e60b3c6528e51074632721b9c61b0de61b3c30b870d0d4a31ec7998c31190a321c1ce85db075a12c425f84c709863204641837307e93a5e0a680a9015a04f44b28b5f1d2e30d4728813f193a2fb4296803d07420eb404a4e97859e297452b8e5118cf176c7c94b5f9886329474b82cf03fe04cc00481ea92cb31ec6188c85190e176c0b884b090f70b3c43d41ef981e1214603403380a202c44b2816902ce17e40198e511e961d7c08981ee8ebf30441ec8c068bf73e0c7a58eaa8bf317e411d823d1e9632922fccf8318f63d2c3af4033806625940b385ff00a23e0c75a814d0162012405286170e1a18ac3298e511e960e4c2fc812d001203640f88ecb182117e64b2839302d212741678c6718690e4e0288f830bf630c2019c96502ce2d7c5f2803303df2754621403380a23e0c75582b70bfe3ad405480491e6e04fc0518125024e3a2474b8bf507a20e641c981ff043a32dc52181ef18ba00cc32a87010bf13aae79983d9190d2d7e4b2816900a23e0c5f28b5f1d2b1d7c77c4b5f92ca059c5f28127027a17fc0288f831d6a053405480ad0092029430b870d0c56194c3528b5f1ca23a546218f3918721554296839f03de0eb403f81ff01322f8a74ac127027a059c15b85ff00a23e0c75a813f02262f7c4ef8ec896bf01447c18f4292cb259474a8b5f181d3a564b284851ca23cd461c496580a23d747c18f190bfe3ad40a6804902ca3cc4167823b014a3a5430b870d0c56194c5f2812d001207ac0f881ff1d56259465d4eab8bfe01447c18eb5029a0124052861b0de61a4c15b80a90162121474485db1d560b927aec0b10aba2a6c7ca88729d2b04f40288f831e320594798823b059e17fc75a814d0092029430b861b0e1a1bcc329869317ca3d7465d8c411ca204fc6588bf30a5a3a540ff81ee9ebb3cc411d82cf090a3a242ed82e502de39442a34f31994639442428c9c9e333ccc2428c849e1f150c52c4ef998f608f46524eeb8cd608f47a14c678226319a772c42709053b266008bdf17fa3a540bf8fa49d6702a405882769d570bdc1394e9380a23e0c2ff8c57877631267a68c28874714b41d145fb80a23e0c2fd4aaf8bb61214403475f84763dd22a5cec918850ade02882b70a9632243af80068a97014415b854b1de21d7c64c487b8a5a175c53a455584760b3c005800d02660e6c0f8454b8bfe01447c18eb5056e31e411d814d0092029430d86f30d2617fc15b8c1b00a2053405880ad0ebe3264619854b192a059c0898c028a973e0c63c823b059e176c52e82e9090a0a9464683ab0046073215bc0510ebe0adc0288007186a152c0288f83000e0adc2ff8c43182630c418182cf146e14b4798454b80a20adc00382fb186915162f18b78856f01447c180b1015a171c2ae800706063aac759854505f209946528c7b056e008c0c183ab044e32742968832856f014405881cd056e3a4a2a2c0510162157400383031d563acc7c18a3d0bfe171c2a585451852321c62682270306014405881cd056e3b222a2c5ff00a23e0c75a814d016202b402485451d42076c2aa81cd18923dcc01181830a5a315a2aac051056e15522a5c5ff00a23e0c75a814d009232942a2887b1d4115162a2854b155d3ace058855d04c609847598eeb19493ace130826310ce098413180b10aba17fc0288f831dd61a7a755c0510162157400383031f063aac7598ab314722ab40f28c8718f6176c64285fb82ce17ea759cf8305f2097c7728c7a9d5701447c180b10aba001c51e83030bfe05340248eab1d6a09ac5598a39155a154434f8ca49d570be46528eab07b23d72755c2f90bfe01447c18eb5029a012474f887b83b621ec749c1131809319e65181671809315630a80a4989b0be416788fc90f721ec6274be58ebe014243dc2b710f528f67ce823518f50146058855d00a11dbe75a8c190302184237dc3d71ddd19061678a5485c70f5c7ae405180a2059417185618ac209041218c648ac331d411f8ca485c71584028816505c617fc0a680b1015a012437d8c751852310c6528cbb1d2601a405286150c321c2c38086410c8e1dbc64381fd03f205ec0c281ff18ba075c01581c30346046415282911e3232e23b7c5ff185201a40a680491d26029430b870d0ca618ac05482cf030207ac0ff8e971d6604c237dc56100a2059417185ff0df631c46518c270ede32141678a3d14bf0f644394a3d8ede32140c085ff184e01a40a68049014a185c386865303e2259629688739ca232c23b7c5ff184e01a40a680b1015a01240fe802302f606141d58c591962075c01583d91479) (ReplayFast.packedGroup 6 0xcc2c5858105ae09a405a80bf018202dc6198e93059e2f8c0378e971ca230e46178ef31c5a0af45fc8c431d7f0a9c756c52d137d3a5e12380b29d2730c40f88be297e32fc40f88c8084d339441344ca787aa324e28a8e8898b301d41d5830b074e171c12385ff0166033471b4269825600cc25e82691de610dc6498c0684d304ac1348c59059e0f641cc8ca70a2a152a653c03305ae162c2c08ca71c5a1dd463a8ef3054e0af44df4ca785ae00cc2c585811de60af47b58303146d329617c8a3698b309a4095803318b221ec7798c07097a10dc649c117195d3166095854b0a2a3162637c2470ab931660958033097a10b4134823b0d2207043ba8c378a261562436cf1318111dd67798c108383055c03481c084d3394409580330bea1dd413483d91de63ab43af4269825600cc1348f830d2b3bcc60084bd086e045c64142698eea04ac3b2886d0256055c03482690d2300cc7798bff097a10dc08b8c6e84d301cc1218049014a1854385866705ae00cc2c58581097a3bcc21b82bd12be076434881fb03fe099c1348f6b0a82150c34a46918c321c0432386150e16181c024802302f606140e281c30a120a9c1ab8bfd06be1a424afcc93022e300a468c43709ad21b6039812b006609143bcc5c9097a12ec059843701aa135a3b2c24300d2055c0198c5f1de61d946004775825617d42a5c0331de6152a3b2c4bd01b20a9c2168ee88cab18643808647190e01cc47b8c7505ae158401980490eca09140eb817d03fa070c00f82a5054e042c60845f5806612f477984370a8e12b66418117180112ae11a823f18c5070606c82a71dd104ae728812b038202fc62041f1848a257a0e0c4ab025632ec65883d90382328c0f88c850a5a12b46388ea9000d12b6255812b197607c4642806902420e5464a81d911a217cc256886c872b00cc76a41f180d200cc024807311ee093c63881fd05ea09040bd8185054a31640eb81c30c961b4430e80a5029e31020e0c4ab025632ec0e08f8310f632120e0c4ab025632ec1ec806902ae012412180a50c2e1c343298c710382321429682cf030207c20e0c12b18e212ac65d83d900d2055c0248243014a070464a81d90aca090c05286150e1619520e0c0730c2e1c342fa86150e16182c0958069009209144af81f903fa2fcc0ff817b005207040408395024a003a348c02b00b117fe03a82e885f70c2c06683ce85d3035405942e580ea17fa11ec66b1949070601480848257394424284ab153605640348cb3047a04ac63f81c1193a094c1248ecb1d7d0706242812b18fe08f411784ab19662a6c0ac806900920b3c2ed81c1048e323406080a50c361bcc34982fb05c9070625584851966176c0958c7f059e08f41178a9b02b201a4019804918d206040e080a505d20a941538ebd03dd0ba602482e90d221c043238055038507062428c690bb60b3c0ac861b0de61a4c36782e905ca0a9415381ef0bde12cc2168110825708f411784ab090a32cc54d815900d201241278245193a32342ed80c1014a186c379869302563a5c172412b89562a6c0348159047a08bc0248485048a323406080a50c2e1c342fa86150e16181c05788f718d20764659824f193a176c3bc812b0d2a14247138ca706ea00b41ad835700b210b41828365001e32bc0e0843d1dd207ba34ac0a50c3a1b4437a85650aad08f63bc84ab090a32cc54d815900d200cc0248e9318fe08f43ba8c9d05ea3b2c05286190c361c0437986470d260acc34a477598fe0b3c2ed87750166035461b4ecb817e30e274bc2f918713a4e255848519662a6c0ac80690c62030405b8c8d12be2fba3bcc4ab090a32cc54d815900d2012465680c31d2e08bc052861b0de61a4c7498c7f0ef2327412982491d7f31a464681d90be53a4e54d806902b232b40618049045e029430a870b0cce02bc659824f11ee091464e8c69191a159c0ec8e929d2f121465680c3095632cc54d815900d200cc024863118fe08f405286190c361c0437986470d261a5474b8ebf19393a5e65982cf0bb6314665685c909a630e42638a628d2b08f40198c690d2a327417a82f3054a3a5a34ac23d02b21a52318c04900e623dc0fe8c69004605ec0c2824118a202940eb802b0c613a5e0248ea503b20c046464779890a32cc0ac823d090a1a5634a8c3889573944255877900d20124658855d045e092c12a825704a232546388ca3190a03040c081d902ae3a5c1cc8f689d2f012474b46558cce3a4a255c55d04ae3cc42ae848502b21de40348e5104a20954125822f009231fc6468c69018207640c085590a120714308864709561c0453c86550d2207ac13182e480a301440524e979eca1842749c2fb04d930de6468c7f05ae171c0678c3906062f965f7822916bf080c626468f8b8e01cc0fc81fd016606143474a4384021cda3bcc7791e7e3cc23bcc2cf0a8e3c62347c0cf045917fe0fe80230755151e128855c80a318643048058806702c42ff8033016e030c0288be118463adc2ae8e92813f14641ad40518066030405f805118663aa401980bf016e2f8c0618c3b1d6e30e40288f8318623e5c621852d186a027c167830714ae30dc1ca83c31485027e01980bf016e2f8c0618c3b1d6e30e40288f8318623e5c621852d018230cc04f85ff1d6a30d42a382cf1882059c5fc80d90d1e30b40c1821d007e)))) (q (q (ReplayFast.packedGroup 6 0x18543858607024215522a5c03306da30dc2b08053016a01a4024854b047a319431885670c8a076403985091d3e18440ff8f548a9730dc2b080690092029430a870b0cce014c05a854b0ace17e45be8a5905b609b40ec869118e1152e2a58073186e15840348049014a1854385860700a63a2463a81d9000201641af836706c632e4655830906aa0016216843d03823042000c0690092029430b870d0d4a18ac05a8027000a00040018029073a04bc30e8bf5075a04f40ff809a8a9730dc2b080690092029430b870d0d4a194c31580b500a6394401985fb097a1a442a58765088a10b40e08ec88c6308f463d85671ca218c230ec0690092029430c87010c8e02d40ec8ea11f36070a2fdc0690092029430b870d0d4a194c31586150e16181c61b80b502420e4c2fc85559d12321c34f85550bf629641f0839c8bf3159c2ed8b7c80a704ac61b80b5191232642fc8e5100e623dc6468557192a176c79b80528aaf00cc25e8445086e257a029c15700d2012412180a50c3a1b4437a861b0de61b3c30b870d0d4a18543858607016a12d42ed842d0962155c1f283e300a60e721b6c15702aa0db47798c048c8b159c2604631993a14b45bb45fb816a01a4024813314b20004004805904c207aa2fccf851932295c7878a5c89832df45bb854d16e50f9e6448641193109a62b0826901150c967a4823918c504ae05a8033064a3e0c123812b07ce17ec2ae8a9b098208f41ec85f901aa02cc3d085510f35130654d80b5006613041c945f9996a32b462c84ba87cf0f541e88c92825704ac19282471f0602d409080330b920f9c17a82bb0aba19ac7a185f901aa17fc059806f0f36052c296871d187204fc5f745f99876044c60443e782560c941238f83016a00cc2ae86310bf20f9c3224631993e08f406a85ff0c6202ca322cc8718f632042ed80d50f4202ca320c2cf0bb629721f3c2cf14ba1db42ed80b301aa32da095c325048e00cc1f3812b1d520c92095c325048e02d4019812b0a2a17e411e8ca31ca21de4318c3f9193917e61238f83016a00cc1c984bd095a1306167876d0ef112b6222843709590e4e6428cbb1ca20b3c3228cb0825701a40248325048e17e40528f83016a13040958c7b047a39441c9412b8c361bcc367849d064a3e0c05a812b0bb6297425882cf098e30c2260cc6f06490f9e0ab8eca86db055c0ac8ca2864b00cc76a8324838f071c0524325864a00cc1b684c119450db61b68325193e035405a80331c5a08f47288c9d07f202cc12283e687f301cc553879a864b02d4019858b0b020c941fc8e2d1ca23bcc15e875f0a963c8c1538a030aa228021fcce2d1536297c65d4325864a1a44192836d006638b42b084bb097a10b424e804f03823d94436432586da02d40198e2d07f231c46368c750bb6035452e87a101660b3c19243f982ae01a4024836d1c5a1584052861b0de61b3c30b870d0d4a18543858607016a394432083f9059e295c6338a5c87f339440ab8069006619541fc8f33048a18c232accb5190a03541f443f982ae02d401985db096a1e8425884bf0caa02cc1228c8107f20d7c1fd43f9897e10b405a806900a60e741d683f88cab04842e480d5019a2fc461d814b060b04fc557405395aa0124182800506ba016428f805316fd19060ab80690092029430b870d0d4a194c31580b5196e195474480d5059e06042aa839d0eda04c40f583ad00fe04f40ff809917e917ce2ec8a5c89833bac25e436d86da0f7479a43e980e60914059436d87ba02d4034804907a60db46518c6502b2394464e8e2d0ac208f405286150c2e1c2c38686070c561a947898305001a3be41af83e887a70f4c1e8887286db055c05a8069009238b42b080a50c361bcc36785f31ca201a40ab8049014a185c38686a5016a0db41b386410d620b3c52e84c102ae01a405a86170e1a18ac167813301ae00cc15b8cb9087a0432358c61b0de61b3c30b870d0d4a055c05a806915d21952320c35f00d2055c0248305001a0fa61ab850900ae18421b6ce510c2e1c3435280b500d20fa41b682cf14ba04ac260c3a315f90db6728861b0de61b3c30b870d0d4a055c05a80690caa19042ed84b115aa13041b682450c620e741f18b7c86db3ccc641839d06da0ebc63e43e98c2e1c3431586150e161ac4303815707d13cde5bc854116f90f9e1f38c7a9e270e8c1ce8c7b076207c45f64ef99ca2327405a8069009217242e38305000a002c1838059025e326c0eb813d189e0dbc281804713be0f2c1a34afd8bb632c2574c3dd0b92171c32085db09620f7c1ce8afd1e6607c41e54641996232141ce81f107622fca2f9cc7118ea176c26284b0896b176c25a43e9816a01a4024800500160164099812f03ae0b3c32a83dd0b92134c574817116da2da42a183e882570f742e484d3016a32ec6218655098e190205ac033016a04ac05f80c1186a3b54619412b82563d7477c82531e96001a095cf37025600cc25d849d009e3c4c77c8f5d0be63d962668ef3187d17ce034803318da324443681d91ca2055465683d90be63cbc6404f5d872a3be2789c0b51e2608f27a0cf3f04793cde1ee812b1e6b00cc468c4bb097a17244684f139e7e3be60958033097a02d4775cef3086e301408b8ca09dd3327c2668ca09d9704840a78f2d186a0aec17a4269846e090463140b58256) (q (ReplayFast.packedGroup 6 0xc00080330092305c60d81d900a601cc0dd824f03fa07fc17982f502f63b62029c0031e7e035a016ce51000600b40198ee0805b000c0168053025602d6180894a80a702fc0008c12805b000c019802d045e0bcc02980711ea604ec00f830103fa0c947a14053800600cc11782f30002305c1198301183500b6016800500060b5c0008c1b1842305c02983d91e81014e0ec8001184201b4001803300920294797861901ae306438082570c8e3c5c17a4005872a000e00080531ca230dc0ae8c37016a00cc2b08f29000200cc61480d71836308460b806d07b2000c0ad80051de62fda001c1d9018201cc00083bb0092029430a86190c361c2c38086f30c0e191c367800317ee0a9c0e381c30a8205ec2aa400383b2030400080331de6309c2ed80db000200cc7798c270092042c08682a5085a10f40e184b3184a000c233805882bb3e0c01680d68147028c6084159991a31e42968c9882670a9c082412b817e030461940b5800200cc05a8f29183902d671680330b92171c0958f83048e3ca405a80d707ba01d41d383ab05f63a5a095ce511c5a15840198f2900020eec01980491852305c61080d700da0f64039821103e209143bc8c1517c20014613817d03ae02dc2ed86110a82235206bc00118ad02d600083bb0066308c61485ff1e99028e2968c00811708fc62f4053983a00b603880330e4100160ad815d181e3d4c6134001800202fc0608c33072a000405f8c35016a001400080c1017e30cc00080b7017e3a4a002c2cf10d20154000c0b5006604ac00080a3000a022c33580070012014c79183e71d560764016408b800a14fc16b8f40800b000409580b5000a022c00480d7059e295c52e85510606310c098c2f9145d035e000808b1ca23d6a045c515000200cc027808b05c6328c25e8445086e30fa045c12b016a00cc2c5858101ae04c405a8005059e022c63881d910d104c6000808b1e42076400282cf016a21a206bcef306060af404fcf9f13990016000812b016a00cc2c58581000a2a6c004809f07b23aac03988f710e60c0c4ea8e511de60af464e82f91399027e11e8c8700e623dc63a83031886076417c887480a700040298cb707b2394465640099de23262002c0010a8e3ccc1eb85f51909000609580b504860004004866b000e09a4002838f005b01240278869116e22c42a681e50a5a3922002c12b0002002400382690cd6090c02980b500d204840198049000a0f9c62f81d9116e22c42a685431e663c1c30280a51e063a7a002cc81049e0012004cf3f0001001601982f5054a0bcc17b8049190201cc47b81bb03fa31b40ff817b03b208cc72340018486014c09580b500d200cc02483d300023e0c51e80a50c2e1c3431586530d4a00140168009193e08f47288c9d07f214b41d183a1001600341d6812f03da04f40ff820317da033c04c4009947a0f4c03482cf0eda04cc098809f0012036409e81eb03fe080c1008e5101ae3b243208ef30725035e5fa8f0b18b9027e52e8a571e1e32da016c00500a60f4c0348049048604ac0008f83147a029430d86f30d9e31ec640802d06ea027a016cc87016a10b425684b50725001628a800180a60f4c12180b500d2012461b8561014a185430b86190e161c3438086670c561a943238001000a327c632823d1ca2076464e8ef7074614241838e271935001605a8561059e295c72880051e4a31d2002c3d300d202d4167813301ae2974019804903b23a9477b82a5000a042c15b400180a60f4c0348049186e1584052861b0de61b3c30b870d0d4a18543858607048604ac05a80330002327c6328c7b1ca21a3c0ec8c9d015605647138c9b005a0c1c02c839d06be0d941d6835b19420fd42168437097e12bc6514159814a185c38686a50a1218441ba854a8003014c1e98069009230dc2b080a50c361bcc367812b016a00cc0008c7518be1a446368c710d1e176c0ac84b08003014c1e98069009230dc2b080a50c2a1c2c3338243016a0764260857b00e6155c2848001116e00162a6854914ae0b6c1364001848607640348049014a185438586071d120004713805919560d7c1b2835b000a32e22bdcc37048604ac05a8c870eca0e4c2ed8303188e30c2260cc81196e155c2848f0d0981155e03980a50c2a1c2c33381c70c220a940bd8f9f03f607fc133455583f607fc74f454b87ee003475d43d382ae053c61a424380a604ac05a80331922090c1e98c990faa0f9c63c852d11620dd402b8ad287cf093c34743d39e7e090e029812b192201a40248c8902ae022c64c8243014a186c37986cf191232640ab80b50066155c64a83e70bb631e4258868f02b312fc055837507f5022e0958c89016a151c2ab8f850be63252029c0b50066162c2c0805307aa0f441e98e89194e3cfc7288ef3193a31a42fa82bd180e0b3c15389b680a704ac05a8c3700a6001c04581590ace22cc1c7c1d9071d05660958c3700a6001c045826900d20484019804918c6152c05281591d0a3bcc64a454b8066012430b86190e1a1c0435286470a9631e4039824f03fa0bd42bd817b054a075c0e1454b9ca2323405a80690a5a0e8c1d08b77060e0f84645836f15a5014e61b80b50066014c2a58f830c6215542b385f914b20e4c16786948aab30dc2a58f831d2a01a402480b500a618c40ab80a50c2e1c3435286530c56) (ReplayFast.packedGroup 6 0x28bc51d8001179e172465884a9094628b4518805d09a104c663f8c8d0b8e2f92007c00f000612ac0ab806900020c0c0988bc518be318c61780d3059e0be40628763146e28bc1cb8399090a28a40528c710c2a12ec38584bf07d618dc0bc813f1db62f9a098c0030606003c2558053097612f425f842d026205741678173000a071a0f5c3eb00bd071e0008bbd1e360be451b8a2f0732070e0e08ef3177105ce001800f00a612ac18184bb097e04c40b5c001000a2f2a0aec001000a2f1a098c04d02ae01a42e485c70452052c09882cf030205ac0ae817317c6080c05d890303d60e6450b417382e60b3c0ae85c90b8e0be46268a37143e0e5c01c8a2907020f320b9c001177a2d7c5db416b800219b45e5413182ae01a463c8be9186204fc05d82f9025b05e43f787ed0c7a0e64408405380060c0c02980050b92171c114814b025a0b3c098815d090a31045af8bf282bb28bc47f82f904062f8a098cc3317d6325409f84850fd104b663c8be91862321409f82f9090a1fb2029c001178e2f2c5de8e29059e04c2007c12d18be0b3c0018c63001e17241818053185e032c01a82f9145e12140ae8c70825b000c00784ab0b920c0c02980cb006a04b40aec4bb097a04ee26b805d88e60172096c04d02ae01a406b82cf030204ec30b870d0ca607ac0ff812c827704ec6488c3b196a0314324413b87a2029406480c7186504b601a80cb00de17242e380971df60dc41e440d78b92134c63c8c31190a320417c8485098e2a42029c003060617242c585810b8e0f2c0a58053097612f426b8439057a035a029c5c7045217242698053059e070c24287e91482295451788ff00fe05cc5f140538b92134c63c8be91862321464083b105f2131c540400f8956055c0348001178a2f4c5e38bcb009a03241e880a50c361bcc34982cf02ae00042e48bbd02760be425d84bd1f32135c15384391771000e00180ad016205340078c1d1842305c036804d047e3e5c0458c29042207c40fc81fd07b230545f081ff002a00bc029800b0172304a029c00117760ecc1d88c1f0702308a007c003016202b40008053179a003c0968c7a801f014c0ae8f5b047a15840018c651ee232740008bcd029a02a4296800f02d63ce40e383771db601340008bcd00d22fb405c80a50c2e1c34329805f03da00e41028c4e838f000c0298c9d02ba08f4296800f02d63ce40008bcd01523ac403ccc9f193a17242e38bed0796052c1d8813f0ff5003e0548167001d014e00180b1015a00042c5858102ba014c5e78c6900f20af460382a7038e32cc16789c5137e150c4e0407982ba014c6598001179e000c05880ad02ce32c42ed8079059e071e0968c7e80f332c40008bcf18a20f74435405382ba158400180b1015a17242c58581038e0af4029821103e207f40a5807900d200045e28bb917ba2ef45e08bb7009a0a9c1ec802f027e02e43f08eff072e1f7a029c003038e05742c58581057a3c5402941c782ba000c0548167038e3c1400085c917ba38a45ec8bbd0c822f1c0f8814b045f0c145db41c78006059c0ae8f15038d0196242864100c9071e2e484d300022f747148bd917a62ef42ed84c716d905767cb800281af17242e383cb0296071c16780d7045e0a9c6368c2f02ba2f9a117cbf9181205745ef41c7990230c462f8be918020ec409f82a70fb9070e5f98c41196a057609f83b10fcd04ee2e484d3000238a45ec8bd3177a131c52a40d7937e26dc1cb89b0813b0b3c756405380022f1c16780d68007000c000813b1775000e001800102762f32001c069013a000c039824503f207fc0f8821102ae0ba409d800100a62f3a09dc00300e60914096c07903f9014e0008bdd07b22f140268052825717945be407981a201e204ecf8d000501e600a805a80a700045e28bd317822edc11f802f076202f4005cefd0109000e0018e2d06da022a001ceb5000217240058e2d0116014c0018bcd193a08f4068852d001e12ec25e84371e0a135a007c001179a3cc4782809c8007162c2c082bd00060b3c0078c69180e32cc026818101b20a9c4e289bf0bb6153465881c9097a192c21686d10c460412007c58b0b020af400182cf01ae0344007812b054e21ec608400f859e1d643ae89b7137e0e6424280a30a5a0e6c06c8c751976060425e842d03820414310861f0de61c042fe86570c5a003c0f5812d004e01e40ff813d01262fd2095c87b18e9035e0008bc517723afc5ee40539c5a022c2c5858100160af40018001178e31ec63f8c5f1802321c06882a707b2014c25e842d038223441bb8c3101723b6c5f44053990a3c642ed8a028017002c7168053011502766518c350b92134c64f84c716d1019665d85c900c9014e7bb805280cb134c0328cb6811731240b64065859e190452a84c71885014e0008bcd179e2f74167852d14ae3bcc714403380022ef40638bd2801731fc7168c8707b2317c0268001178e034460c80031d6a30c400580a501723ac45f4400b9de6186c37986cf0c2e1c343158c8707b200045e380d1190a12144b2812f00160dca016c03b00c9001601a8ec48007000c11d823918c9000e0458c7a800300cc001802d0002094c17a82bb1e790006728800300660014038813b003e3bd40028f530006014c335802d00020eec776852d1e75014e79f8002800b0014016809d0142))) (q (q (ReplayFast.packedGroup 6 0x29430b870d0ca61a94005863f03fe07b4006817f073e2f041d88a4f176d002e30d86f30d2608ec0008bbd02a60a9403882f705ce176c7a78bd8801300240008f788013000c7a9858b0b020af47bb812105be3d4c0388001178a2f3c5de8bb9009a08fc0368153054e38b45ee83d90a5a2f1c7ab821103e209140fe81ff17822edc00f80b9005e002c73c839702c6280c2ed8bd88007000c7c180090a2a022a004c00100122f3400780d31df600041c68bcc801f002464e80031f0631ec28a823d0a5a30d40008bcd000a01e2004c0090606000c7c1800f191a30e463f82f9059e28ec51b8515025a32ca007c00300120c0c007866d00060024181800f1f06014c01b805d00b6172405484bd0976135c239806080bb035c03282cf192a310417c805c80a71454001400f9f0600045e5851502b900260018001001e00245e6400f801e00045e780090005003e001800f00123e0c0008bdd10f62f1a007cc6f0005002676780d1048e3e0c2e382771d6208aa001c009182e0134610806d000630742558c1b02da0c0c609815305f203140298c37011630a403983d9014a18543858667001e02747508ee703fe15040fd817b0c21003e6148c1b183a162c2c08c230ace003c15e81671de5014e0018009183a0c0c60b84ab1836304c0628153184e1bec17c80011776014c04e809f011601cc099409f809a15742ac82510a121dba04ec0011776034c0ea8ee31829014e6138c1300022eec610816d0b92171c61184d3098e2a441cb8a81000a0f2a004c009000632740348c35029e014c7ad809f191230d40628c65009a08cc05286170e1a194c11e8001179a0274069838d0262017c63d8011026504c61198001179a060429681ed0402080c6278ec717d902766448c35018a31940268233047a0c0c64f8567026201cc04e81f903fa07fc0c2895d1d3d0276058809c826303140268233014a185c386865318f6060429681ed0ab6233204fc23d193a00045e68ca3090a0fe404f81310267034c2e3838d1dc6017c00a8035045a07ea098c001179a32746518485013e034c11e83f9186a053c0348c89018a319402682331eb6029430d86f30d2631ec12c854f0165027e651823d186a32242e48c9f09a6131c2b38b6a80a730d46328001179a014c04f838d07ba157471580b11dd23bcc08a8c04813f0c0c7cb809d8b92162c2c084bb097a135c23a8439057a0b2a029cc35029e0c0c0348ca307ae12140298547191203140268233014a1864380864718f6027c0988c7b00022f3406985c714b22ddc0f2809d126904c6119804d04ca3d9a04fcc7b00022f3406985c7145e2a4c0f28909013b3b8c1134053986a322465184850606172464f84d3098e0bfc548400f94722acc17089d6801304c400184ab02ae01a42c585810606003c05680b1001231a46468cb31872013417c80c502d632c40b382bd180e3dcc15389af13b20b3c2a8854318fe3a1c1354009801e02c40568003060604c42c585810012059c15e805303f205d410b809d185e30cc6218bf9185a0a9c0ea8fab027502760ff858b0b020af404f84ab02ae01a404e82f9018a3dcc1cc813302b22ffc025856504d505667b9804d04d63a842a181d513b20a9c5fe413398ea317402681d51d4102762c58581057a318c64c862f05fa04ea029c58b0b020af418184ab00a604cc6178c3118862fe4153809c8267027c0ab806905f203147b983990146012c052861b0de61a4c099852d0386317a099c15718ea321c1538f9880a705647c284c88013000c181813100a6071c6318c330012326464a804d02e501765178a37090a14b465d400f80060c0c09884ab02ae01a400085c9001e2f3c6348c8d196630e402682f9018a04cc039816b196207ac03b8035019612ec25e805d09ae070431e86f30c36180c05241eb991a30e406280690b922fbc0a5813f0fe61fbc25d8551097e3a720b5c001179e30e4659815700d2172454d85db014a2a5c51d8615024e1c2c3f98637006e052c0bc80cb098e130c6568e3b195d04ce6468c3905f232cc1818c7f059e28dc51d812d8a8628e2007c003060604c4007816b038e04b40998001000a2ef20e1c2a70277175c4ec413380e612ac0ab80690002172417c80c5026631d45e28f23006a032c25d84bd00ba135c0e0863d0de6186c052804b1de62ffa099c0c505f201cc0ab80690b92013409983d9014a18543858637038600d406584bb097a070409d41c3818a0f6400084bd085a070a099c04d018a0be40398157000217245ee8035019612ec25e842d00ba135c0e0863b0e02187c3ba80d90265070625f80cb006a05e409e81eb012904b624e84ab0b92052c25d84bd097e10b40968c2f188627545f180bb03823bcc5fc412d82ae01a417c80c5045e2f9c09f8717025908be0ab8069009a04b409f8bf507b207047888bde838f000c1818131038e00140008bdd177a38a45ec82f90bb62a5a0e3c175015617240a58ea700022f745de822f17b105ae18184ab18c630cc0048c99009a05cc64a816b17d602e425e842d03823bcc601417580e6171c35481f882e712ac0ab8069090a176c54b817702ea12c40528f810d9d05760008bdd178e2ef429682cf194904c62a38f970006003c63f82cf00022f3c64685c9060630e417c8131019600d40ae84bb097a017471a84d682bb) (ReplayFast.packedGroup 6 0xfac26b43cb89360f2a169c65705a61a762f285dd0f851a6623c81728d2f13c434ac22f0ce91a4e13f82948d2301bc0388e628857029c215468f840a08046ae468b84b60b5c181467f9aa2080c6f346798336190a333c2f50605199620c82690e12170232bc2c50726195a330c3970a5d19761cb84888caf006400882c501ed0aae2d782aa895b0ffc228841885a712bc3b982d3095a1c7c093879e8cab006400880f8895b195424a84ac8cab01bc038814a8ca71064328c2950c970b3c35e439380de0064008807107250b4e32582d3032e24cc151875285a7192c16980af0036073439680a700de0044039807100b619446a08da51aca368c67082030602044c6cf465180e601c43dc81e519c6075c6d4464b8c961d82169c76105061d04169864b85c21f22169c0a700de0044039807105a61a1417d864b0452089429c81970f5a190c3dc464b8602359c02d8da102263392257c0ad095d19261218686895b12b43d34647845e13ba322c19b0c39190e26e84f08c8302bc05382768c7f166c2e8463d8b9e052a31dc89f111e0c6c44146378322064c2c944b1861212c231ac5e50bba2bb2318c62f0c62177c2f18ab08c632ed42f68ab48c5f17942ee85e9156513d626e84f48c5b136c26f8a108c570d9c1b18d8e8c53010c07e462789ce188e2dc859280a708c41338053108d18860ba85370a72026a30fc22104f7033404b427584f602ac13a461d89b613c230dc3ff0896106230cc1fd0da903fe248817281f703fc00980fa869b39a40a143438686005c1a64617819e025a30ac2cf052518463da85df0f65181635a86d709de15c420b4603867605d22ffce6d1ef917f62a185328bf7128c24645f980d201b42ad84010beb1b1c35b84188be70c5c27745d989ca138c012457b85020b522bbc06d00d6158626e85348ab710042474557849e3d622aac0130361154602080948a9f0a8c02181b68a97166c2cb81b68a8b00d404a453f8a760f320dac047036a06cc01180f306951456055855c8a0f034401d8e308993057c085438b8716018a263c0d504ed130e01580588983125c2cc85d0862b12642e84313862a0c4c2c944b5881205ca1cfc221073d12ce06a827889630dbc1ab44af8032042a256c5eb0f7d12ae12484a1819a09e221ec01f01ed10e60b3810a8857004402d43f981aa0fda1f3c46f081239d21e9c30d06910eee14082d08757008c1a343a7830e06d21d1c5950ba10e8612b855e873f0f1404b426d86120dbc1a441f584da07d21cec0cf0786025a187c30906910c36187830d0b250e6e33d866e8733088c2e84395846607541c7439381fa12640a5438f817600bc103837685cf177c173438181b638f21bbc0671dad0dce026861086e301ac78f436d8086392a02cc04900b1021603380848103019c04041c9809a07220e2c04d038904160258104864b01b41ce408380ce020a182c7070df90bfe38386be85fb1c1c33f42fb8e0e1b6217cc70f0cb90ba63858c5485c71a6434542cf8d3219e215dc6990cc90ade34c8650854f1a6431342738da61b2a136c6d30d8109a636986ba84b31b4c35742518da618d2121c6f70dd908f637b86e4845f1bdc36d41f18e2207c2108c7110dcd07f638886e083f71a5c35041f98de618f20fbc70d0c8507d637f857683e31be42bb41ef80e6396a0f6c07303e907ae0218e54813701bc04d409780de025a0e3c07303f9070e03981f6838301cc0fc417b80e607ea04ac06f0129024e0378092813301bc04c41758b2e141a0b9c599085504d60388134827301c409c400f8722003a0b6c073094105ae0008f2682bb034c771415980022f720abc00117b104ee0008bd6826700045e9413180022f3a097c001179504b60008bc681af00045e240b580022f02052c0011779028e0008bb8813f00045db409d80022eea045c001179901e633a80658dee198202ec53b044d014e7698652801f000c05a800e80671a5c355400f8006092403683010d3a0bcc79680ad015205a400780650006092418082f3015200cc758800304920c0417980a900ba09ca019c0330006092418082f302d2000471480528067003c001824906020bcc0b480a9015a1a74796806d0066019610881f1037612840ff801500b600045dd8bbd1c522f045db80d9005e04fc05c8081025e182c38586288067000c124830105e602a401982731d6201762e38ecf045500ce0008bc70a5a38b45ee400f8006092418082f302d21a745fb81ef0066003c029c545152500ce001869d04920c04179816917ee07bc5fc85c903e2052c5ef813f0fda178c403400f9c5a028a004c0670176081c01780808007000c00080530012003c7c18303000600cc0008bcb177a0be40008bc71796171c7a880dd176e08a473c820302c6243c2ec8bd8801f000c000800f00a700cc5e6400f80063d4c2c58581057a0024181800f0067037478a8e78801f3d4c0008bc517962ee45de82a705f22144795800b85460b1a004c0011ef20024001812100160b7c3278015003e39e4054805b00123e0c0008bcf178e31bc2968bdc80173ddc005400d80420d2a005c009048e3e0c0018001179e2f1c6378bdd001a035413c83d9047600047a98bb900962ef40a9806d0016029405c8f51176d00360008f83178e14b41ec823b1ea62ee40258bbd02a601b41238bd30066)) (q (ReplayFast.packedGroup 6 0x14c2251c4a31326127c4c744a3894a128c4c3494b88b211ac565493589ca0652499ce3f0799070e12281c29213282c2f689ce92070cec46648ff83320a4a47bc4e106ad23461fe81728d8f1024238817285ff1b1c17f8430919b0c2c1d248b785fe1b1a3d4c4a30f511f7e0cf87de9163008400b80f6910316e42748592823f015c08f487b89522d2243ac045068d21ce2db859290db1a5c14d4323818a0c8a3d6c7ad03b921ae200886987fe2d1a3f3c19f033a208a044c49b0111181618f86048ddb1f9c35c84168ca3194420e46dd8dda1b72423c19d107120b618f84ee902319d4117861c900f09fc2d681f08ff709fc14947ef8d2a0a6a3f6c65109591fa635e82a7023d046e08186bd054e046a3f3c22f0ca51f8634a86528bab175429747df833a20b23eac3fd08311eee01f80948f6f033c04a47af833a1872172c0ab05c91eae07580248f5312945a147a381ba03da344c68905a91e863d085eb0bca2c9a3d0cb250bce2cf23cec78d0bbe177459e478d967e17945a0478b8f16177c2f08b248f172cfc2f58b288f131e243c585df0bba2e3a3c5c789172217945c947898bc217ac2f38bb48f0f177c5c647858f0a265c2ef89988f0b17842f589aa8f03008471f477d81620b923b8c021002e03f23a1c017036d17a62f48aac8e7f103c012473d89260e8a1ddce6d07751cee20d873384d21b72397c7050e5719c435a8729852a15d420c472789ba13c2391cb370a922cba37ac1031ccd1bc62a1854d16611bbe20885928af315e42e846eb84e208b2370c57b1cda3d7a368c6d1151a177c54546d18bc617b459f46ad8a822cd2182c3050dd614d22b4c6ad0bda17bc2b446ad8d5a17842ef8a9c8d5b2acc2f58a9e8d331a642f685ef132d1a664b085eb12cd1a3e34785e31ed91a3e4fc8aac899f0fac23f84ce8d0f0cfc33fc1ad02e9198e7b085df0bba2eba32fc65f0bbe17b44b4465f9356178c4b3465b8bba17944d5461188ba177c2f289ac8aef2e142ef8b828ad32e442f18a9c88bb26ac2ee89a888b702ac05481c7003e04d2225c45b08ba112c5674533934615344d54377892a1b4a019c02b006502ee05d837689930c1c37044c58d1e19fa1eec5990da10dc611d83708773124434c418d831a1e821dbc49b0de90e7e07184c885f7033c1cf427380d201b477741618272008409b8e3f02c2000a12cc06900ce050a106c75105f615a4034806b04b21cfc3b8820d05021a1c16a42598f6e196c03680670a721eac2bb86ef04b20ee41db831f06360f743c687810a661e8c03680670a721eac2bb86ef04b20edc26282728bfb01a4035857a8a67173c299456985f61edc3a882fb0cb6127413983ad0b9e15a429e420d80ce01ac032820d03321caa2b4c06d00d615a43de85fd0d5a084429a84df0a3618422fec5690f7a01b403383b9076e0f742fe865f09ae1e8a32fc3df0cbd17f62fe878d0632197e29087808bfb11f423d878107be1e8a2b4c5dd0f8109ce034806d0a721eac2bb86ef04e612343ce42fb8ea20bec2ef87ba8acb177c2f6877c8a6711e426742fb8cb614cc036806b05f615dc2fe87430a721eba17dc65b0a661bac17d85df0e8614e43d784dd09e21cba299c06d00ce01ac2b285330de21bbc15d82590ad2082a2b2c06700d6197c2b2820a8cbf01b4033866304b2158c1db465b80da01ac32d85390a6e1e1c3c487330cbe17f43c5465f80ce01ac37882bb04160984393465b8cbe019c03587850a761cec3d587a90cb6082c13087288cb701b4035865b042217f43d744f1833a13c232fc65f0e4614ec3c3857709ba1bac17d84f1033a1c9a391c73d0aee137437582fb09e20674391465f80ce01ac0cf820d0cbe19cc17d87558d8213c23a8c7550ea115a62b483b68f8717ac3a847b588de05ca3aac5df0ea91ece12381d28f5b1b5c32647a7803e004c0db47a1856207420c1c18303a11e7e0b484ba8f3716ac2d085a717591de618f831d1101151606585448eeb058c09b476f8b260c343b6c4e900491d9618483548ec7144c1ab41ef831607ba3b0c45108a61164593475f893a13423aec401082d0c8e0be83228827104c2c9475986be14aa390cdab027e355a38fc19f0e3b0a6c38bc69509ed19a611c8f0084ef38cc13b41f783ee19a2191c1d506451a9e66886a71a091c46521812c8e1f166c2cc80fc8e1b38fc385c00f02611c2669483b319911c1e2cb85371c451c062e081f10e051bfe33a847703bd1bf62cd8e228df7119c69646f98a5614a427081748def19c414d46f58a7602441e746f38a721742376c26908391a9e08a8ce88c1307540eb8d1c890b1a9430e43d79afe34140898dba875336040898dc686e73df433b826909590c963258f7c864708cc1b940858b1a16440ca4033816e0f5c242830707660c9435380330c120ea430980590646066c04246e781fa03dc372c49902e51b861e883af064a0c841d486a68db7063c0e6410582aa036408246d987de134a369cf2902951b2612186c88da310242dd85928d9f00dc03046cb88fa39d2360c573052d194e26e84ee8adb15b42b786528d7f1254269466b874219aa35dc5cf0d63052c01e80968d5f150426f852e8d5714ec0488228801b004c00646a989ba13c4352c6150dbd1a8603780730a7206ac115469f8d3e34f41d78d388d3f0ec41d98d8c8caf) (ReplayFast.packedGroup 6 0xdfc5ff41378076109c0b38c3f09220ba417b84bf0b32061c0ff85d10a7204dc1c7814d85460db209bc0b9005e020430781f902f2053409b4187830e059c248842709ae00ec2cc837f0c95061e0c381670922109c26b82e9007613f415c838f040e0dfc3e942b9808a0a8c15c4187817200ec2138167187e124426b842505d20bdc25f859906be2fdc1848e4509fa12c40a881790c72061c3068009071d12c625f835f061239146088c3f030e0e3c1ca84b119a5304661f80570142061c1c744fd89fa04640898d8689fb304c66a4187854607ac0c384fd0b252fde1af864b987e1dd209bc14f026e2fda1c7cc110232192a050c0b900120e3c30780a103f205e2609c1151a393046682811519a10ae62aa80f6839f074c0e782b9031d303e00e8346981317742f28818980f0dfc26b4c0596be03da601c1870a9d059e248842709a201dc0b380db008a10e415f80f71d46052a600c4550b42170473888fe97ff01141a3853d0046153c112452785ea144605583f685630b2429382b1057214442c947a382c202723bac5d107820fe2174c13f027a00ec248842709a20ba407682bf0eea10e45fb476586fe0fda174c427008a04f401d87a30ec908fe11f82e88ecb01145ff436b86d61d925ffc13f027a03dc06d8bf797ee046408a8ccc97ef339c0898d68968f02a41fb46138026184a1c2c167022100ee248803b070a034c26b847900c113f627e8bf680a705fc10080528c2700841a3438589220e121c5ce8109ad0e1601d8e8100be0e1426b41fb83f6184a126c0d30715062e0c5824d0399039e5fa81d301ce02c408540e381c62d1a5fec03701f9202e088810f0152004c02f47f390162a7c0b887f2901705dc0b7880a97f3036c087425584aa074a0b2c16502212fde02381b880a3385c0b94049809201425fac18f03a11c96039806f044a1c92258c519096106360c6835d13f2008c15c81d08d471ad4351464b822635fa30dcf7d0c96186a5f9c0c100b12fc614081f0899f124c2674b4381222d0a52ec49314b91a1e29d86868c0714dc3014bef9ca2000a5f6c27104de02ca5f5c0451cb203e25f4c47909a12f9e022834497cb39cc7308f7c8dd708b4115826f038d0f3604386ea819701bc03a83cc812f032c04b477f88d211ac3bf4be382d20bca5e7cdeb179e37ca5f0c40d1cf12f7e1d2800297bb052c06e862895fb011407e479b851a39e21fac3f509751cde3cd8afc84130794104409f825e1cdc04f46ef8b6e1bba262c4c51c0635641038de097b339e40a54bd797ae38146af82051bd12f5e5eb8201040e356a5ebcd53040637925e9c2dd05b623ba5e7c5db1be12f3609780030e2202d25e5c24503812f1e0f282d096bb00ec03043f581520fd25a3c15f02191cde0dd8737040604b2370c1e50dc1155600f8554954f2d1c5538b5c80e3052c0388bc101ba3d140228003061600925e2c3a509c60c2c0ba424f849e071a388c1bb0e212f06011801f1d862ef671f8002977702a425e4b8d971a2542434c6c910d22c8a5dcc5b916e6164a433c309051121464338fa910a1252e234894a976f06640ee4b9383323d7a5c6cbb303ca29ea5bbc0e900490a26143828900492dce1458b72873b01041ce4b73851a0092433c2dd05c2219a593c255039d26a62328469158525864b089a9164d2db62dd8411051a164a515c091079526d616d82dd136926b622f89ac939328ac17089c896d312541d14b5f81be03842c945a78b3a169a5a1c49b0a7d2cbe51282d914f12ca6059808706ed2bf62cf8b5a95f7177453c4917892a174248ac9170bbe2452577c2c10c612ba6574846308a22b3a489cb3d08a22d82488c91108c2113c4894911924211544884ad1959a177c5684ae9963a115c5634ad58e2e0a4a569c59d0b422d8a565c59d0b46289255dc5bf0a5517a62f285e88a6b078c1c88534956b067c0ce8836956312542684aaf86120d62553c39715f52a6e2df8662949f066c52785c0952b10041ff8b4495271c142e049a788e6195a4d2c9a5134d2a4657685e314f92a2e57785df15d516a62d48b7e9503125426b45f58336235a245c5f5091516a62ef8b7a8b4f169c2d489fc94bf39942454a5d88fe195a52bca5714b3178c2f68b7c94af2a5c2ef8a948d9310042018b1c87df0fbc05946a58d92386a27ac19f0d4a13d252ac5b70b261db6273876c91a30c5c468423787a20972064c0c90ace08dc74f4a4f9c42190a2bbc577148717842f58ba09483283c2ef8a0a947b192c20d498f931e19ba423c19f108d28ee18f831d15750ade36f82b71c25211e42388ec946f12643634a2f89ba14c250fc19f0d51285e26f85ad0a8228460df850a8ab7156c500c6c90a5d127e20d87330ca50bfe201849f05fe3c224fcc31306b9275639984f6939b12ec22349c5802a007c07e49bf8632384470783b11ac1194613f83190ca126de0a589af807a03f24d6c46708a62b024d5c46308a22b2a4d4c467158d265e231896e9327039c08748b7916e38524c7c6c30915261e13f88fe8863100c24f843092d30e5c3574965802a008c1a246238b2e1384311496188be118c56e444d84c20822225c44d089611a43b08b1c889b25944b0844c92cb2c5c59384551585258622784611595113656e844d169d257e2ce85a30b3e28724aec3e307ca25aa252c4df0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x7545e14adb94e213f408c8115071e0754669499193a62f5c08b82028d831b5c33886c109e123b60ed8d0e908b179c56d439b87360ab2251c7df10890aee25188ed1321082615d820898e317745754c6f80ce01b46a14c6d929e097c559459d8b421672063c0bd018e353a51cc2e1147131a65d185df173d1cfe2ee85e516251a7e34f873f1a760ed46c94c678a76294a5c2c42701f505560aa8cdf02a233324ccc1171bb9262608b8dc691db2664254898890f721ec5c24847908e21340cd819d11d9319640d85df102d318e5b08c5f8bbe2d9258bc42d1296114c56e4ac3962e2b0a62ec29b094f129c0f046dd863e1b744164c5992962b3c2338b4e98af024429d89328d4b100c09386a498ab103407b499783ee1634301497f866a14a24b6c96d132e25fa4b6c46708be25b260bc4711379047e233811e981f00446074109896e042254bc40901fd296652c8a96864b0c947354ab98ada1702354c2810d5123c6231845f1571110e22188f08b3b168c2ce89fe95d3169c2d78a269097166460b409f9d9a027a39bc5bf0e6d1b6624986d885d3102417443d5819e212a064c3d50191211e14888468e6f167439b49ad935a2ba24d3c493134d23de27188f691030a2c4404c51808639ba0dcc49309ad051e021802501ee18a40dc833100a104d60b180dd028e04d2627c0f101d61db21c3c38d070e0eda626c25303a531262388600988f12640e641cb83960652621c2830555043606d810c988313843014ba789b61dd20c4c18909f6153a58fcb7d024e206258bcb17175215345d74b178a8615245d34ac3975a2ed42a08bb29583119458f49ad88d611642328ac0935726b44d58ac308ae2c5a61dc49702e530760358e7e942301145084203983a080c69a4c3989c221ca61ac1bf1867040c1564c31808a109c72c80fc9023204414d46a5872e1a942974ac589b620b2300c40902e60114184834683f70a0c300408380620c840fd80828fc31f847be4a3b94762b1418d8af0985f177446a4c2d8bca30a62ef88d6984f16fc3c44c25822604546654c2185022b521d8cd230762348239fc69f1b1518ee39f863b1129307e02287710691307603b82031af2081c6c1431386260d5260dc015003e03e260cc0dd1cc5221e18f896c8c7718ec39f8319110d0f4e02283d28ef30a8c314473f8ef218ea324c03d0295127e18f849e8a63038439f42d18a6219241684bf38bb206ac4dd47b7807a1eda04ac03d01292f4e189835890db06744364a8f89221e224e5c9b5139513ce0ce84f3053529c65388a8f19da075c6e04a8f83b607546754a719b6233a40ec8dae9467171470844f38d2a13ca354c19d0d510c2e1858e3e8ec31d84519846508d22c5a519c76114662d3a529c3eb1c6d28ce3b0845f163928c60b18e788de7165c3794a2b9a5e34c42ed8d1e93a314ec1fb49bd881207da4ddc53902e90ac60f282b0935314ec51543bd877a233201cc03900c125861fb896104ef035413b496187ee124c1fd41c981aa072239cc1d917e5072612580b28093030c024410583921ce40824907870e2d7247ec51d0a721be247dc96108d626a20c3c18714e20b6450e48f1942a2a9416c8a6a8887110c4e882e11465110e16e82db137510ee0c382dd05b626f221ac43b086a164a21fc43f11e223f4170890e887f2f4c47d82d9120d063e21f8443031d273e4e782e11461080e1018205040234da101cd33040635ea084c109137316ec2234877880612223e6c2db05ba26e23e5c7cd02ee05c43e547cd90ee05bc3e64a4d93e6293416c8a8c90f3294c4ff82d9151d20f641e87e710f1198626f8660982f102443944c585b6131260ac3ff089e1062609c537092e0cec0654c11866e0732500c011003606da244c397140212225ffc53b1c452fde01480ba976f01bc039822900de0044039801b0a7206dc1124a35972601e603c820893a7274c51a8cbf0402330a51ac203040a33fa262c06f00e61312508c4270691274e6608cfd040e344a4cac6ff052d19fe29c83410cfd254e1158939819a0252480c5970b362402471c5970b2a14aa060c0c30182323a422c845132a066c47147df8fbe24e40cc88b8920308740d948f59d7213ba46dc2410466325a46cc17d04660712425c3c30aa120860b484d0861f165c2cc830e8fa716e415e42d58502079416a47b586a214aa3bac5ad14211b6e2538bb68c9707f433743158b320c5231cc19d04fe1aa21d5c0150755099e01e809a84630d8c70441f7892e0cec0b941a38b8e089c5e6415582aa053c6674097818208c40bf802b0402076c13381f70345014624c8050806b00d404b460d807e185a258c90111b60674410437f977a0c2c001436d881205cc0228e4e85d3124423682b9808a05ca158c2e105060b4210cc4030cb9073620487b4836b2d642288b32830f2aac51a82e113a5059e12981cc826f231c425819f106d02860cc819b133d00ee01d8953033223d201dc19d03362362004c2f7092212fc2cc80b900760ba4213842509ae059c61f813701e617440c3838f036a0c0427e8009072a028430781db03f205e40a88cd306fe13fc29282b304a61b6c2d882b0836b00ec2138167092230fc2cc84d706060dfc3ba418789ae0f0428281870606087c0da41878a0a135c18082b904320f0403b8186857314141e0853c830f) (q (ReplayFast.packedGroup 6 0x2ba4295409f858a07b424180f501da04442048303053e202c04f41ed86063abc16282bf135a23ec60d8beb0c9e18240f6803d0136295431d88f7137507b616288fb0c1204ec5f58c1b1d5e0a7c40581110b362b7c47b89bb0a520fcc4398017074a07b45eb8827105226fc4124adf8c1218ec52acd8f1a4a044c6eb49ad86060afc4d68e91012926b607a80ed02221024181829f10160b1404fc59b013e295429441cf84a6073a088c6cf058a04444d680f3090126b616289ac8c57365c3158cda95bb34fc6128d4e935b04444d68a810f1126b6295811101e62b7415f89ad027631e4293c4950a4d2b7608880f3089604ec1f9849b0a5614dc31f4abd95d62af41f18adc91830b1446041118222008c1aa4517979606ec18141118222145c40582c515be14aa28bc2c50a52166c15186f9053e171c28b44c189822c5a5a3cc3b1826385a56fc331192d13064a584c0959f349466583b51a59285650a8d0d06ca37e250ac36706c2342a4f3cc2f13cb30a446948ed93ca279a327c64f02ce0c0a304c8ed0c1234140ec8de891db37dc4768dde869301141a442318462382a1b1cd0f1bf60d8c6fe44178bca179c5c543cf879e394a088c6cf022103e6010801701f1044608885bf135a0afc2ce85c10e0a1ad455d84810276285463c82a3159e0c5c2df85e5082e1e72567c5bf09021be4563c5cf0a4f135c1fc8b470a4e0c0a3eac59b053e1f5250acc270221145e28b831293c7177c2f58ade911b22242ef888c91830afc248852b067613fc31f88cd00063a441fb84d690170afc16946bd897a1342274c5df1629139e5b08b7b09522ed2260c46708ae2d3a0b2c33b07e5047629b84c08237139c2748c968223044416289ac82230b1431a811b058a12042cd811d057e044462f86bd02062302088c11102ca0e1440580b101520c0c26a813b12c1230661686cf1ccd1af62ef8a26854f177c5c6411d858a2d8459e84ad0d7a0a9c15f8a2311a6040c02b811c8feb098410447e98bbe285208dc2bf058a1fa44d58acf0fea2b1c56e89e302e2046c25647e9858a1fa44d587a11a720b1415f85eb118234dc25680570d7a0a9c08e4d398bd62d3a3f4c9ab11a62bac5c7881716c22cf402b81710fd212b269bc103141934d61ef8b109a5f0ffc5b14bb9858a198a1b4c3e106d11e1e2f587868dbb12441b786c68d47136c36e436986320da4351841c8edb17645b983dc8c4f189c3b68bb89a530ebc1da8d629a4715c420d4d2180e601bc115477589be15343ba4cbb89be100465d48d18bee141c11644ef89ba13bc46881f09a2714dc37c4cfd89223042664cc13132e33240fb4ced866e2ba253fca7d0bbe29fa668c31719a133a60ce87fa8adf0a4c2b785c099cb13844254ce382de05da668c3fd077132961418c3491bb03c407585d88fcf1f9c41e819b11b9246e1f2891a98df0f9457f480987fa30ea3f8c603182632920bbc7f102ee2022574c0ed01ea1a822d0c5a115d101c62e4807097e701a4637416d845a05b41154b19848e073a0dacb1903691a863508bf28a6b31f429a8b429267005c04780451265333e186834b808a0d2a212c593061a10945f3432986520ee24f2c31d13c9331e66389f090cf166c4338a54999b112426b876086530ca464b47d58faa164a664c0ed08163892663cb37167e24941588a48998b179c505427b843a09ea1bec6bf06fa2ac254ac45908ca2c6a20bca95082d330e2a18b9890f709fc4e047a986660f3a21dc7a910f5061e21d818699770e5c182459f8b3e32ea32ec4010cb9291e54482d9148d330618f8a88860b0a0c1824cbb8b42168c4fb4cb98a76130265bcb1f14f132d61988287192d32ce25b81408f77033c3dd4cb1813e0c0a657c5e7141d32b62f18aa299570cc43d5479b8f360af2650c33119412c962df879c88d311942348b24994f135c1f88ea6985f17946174c7b8a7231ea652c4e309ca325a651c0ab0aa1131e12384c6994313841a08c9c821310242368108993f327c0014b6d88de111c0b489cc8913137c2444b1988ca116458c4b679cba2db243dc87b16cd327e385809e993b166470b8bb8992f03d464b498f844e263c1144a9785d22a5a64dc2e908da2a5e1a38a96958311645604c999c32135a64bc0ed00493256205835c9927177c5cc4c918bca3dea647c2ed016521ce2988872881f103c52a400988da002454b4a3d880228f47be414189220502646c46d152d050623684d08013050400481428413066c1044c838122126c0a54a8b8926320a31ac6351515322e6c48d1f0226374a344c28303ca1a224c7c03f036d25c631b817a860b0794182448584fe1212344c3970806049c344848e8407080c08b89d2907f3df42018127131d1a9e1c786a71b76045c6b547098332066c4b843b187621c241d783b5198d13f627e883e911722242f2888a9913185c26b4c8784f2089227ec19f10490ade27e8dce819b16441894099819a026212fc19b0c8a097c15b4c858dd21b8a641c53b0c7d2a4e5a386be8c0b18145494c818a760e8a63fc6950c891cce39984ac841308243214c7d8a760244115420984121b7a62cc12700fe050a58bcb1718b1196629b8e3686e30cb461d402f805e08140bf80810cb20dc25bbc0ef16ed0ec61d88cc498f706ac1164c798a6e124c31f4c759be234bc0eb8dfe9787) (ReplayFast.packedGroup 6 0x26c06d82cb013200341014099805e1474010801f0131106678a8ea71eee02ac3334363894a18c41b1802f0a3a1062252c0ed021d080e10185df13ca2e7c4a6859106ca066c6be43638bba1674560879d0bca1cfc3028f7a8407206c58a8951056e0d8c2fa410f821e099c09c8203094a130433285df13ca2dec5cf8817129a1644093819b1ac919964e187eb14d229444828a4510e2040c0cd85f580fe34ca260ca7b10362dfc15b8363024e3592252c10f0272080c6178e770bba17945d08cb716c628940cd81031ac9080e10186c505950d8e5d185f512a10a9e2ee879d15821992101c2030f11082e2cd80f505961764017833702ea171c2c981d31c2e145c04242038a460b2c1018c1b01f202660e883a508322ee4260868906c6026443c42038596043c01787ff04ce03d42488479065206d449a81bd0f66080c5dc84c110f22b0c46084df0a161b8c37482a70949080e6178e770406082a3ffc7ff183605ea3ffc2cb005e16f42cd84791cf627e23f2c45916c51f5e3eb85928fc701cc03780a7015e321a0dac1b50d9d0c1629b83048faf065470b436386c62ce23e8c5ed10451c0e33684d68e031b14317427b831636020fac5af03e900fe01f827a88d3179423446198c322e9a364c2830e01186630c86448d5f100433245e7872e1aba20bc5e5198a168c2f384170f4224f45c48a6116d632ec58146c58a3a00ba357c6af190a285a1b1cb33167a15041b146a58d6619ec15641f583ea10c2260c4c113fa16ac50d44c18b5a16bc5ac430592fe05d20e9c7b303a6094c181420b8c12062c5eb41b59016016a04cc0990d8a1f5a04cc099129224144988937123e137c352409990d6098404c81e504161ae425681b513fa2a9c182420b80ca090c10584a509811a2641b88b5119e1f44455886310e21a2444d46c5900a1ffc40187eb101e1f9440986c9072e16ac182409994de270c52d8a4514e606fc1cb807f1bea02646aa459f80fe06fc6ab436386c62ce2182c4df0609130603f8b0c883310642f284c08833167c2e087050e061ad4362867b0bca10644d88e6b166e0e5c57844198b3e26c420c8e6b163510662018419091e049c3e787e3194a20324d8cb45182a2c824d6c49b18ad254e2f68ba0922739a425648fb87c231ba460ca6f101e2d645ba8a1b161a1a244a4436586ca2c42445c88b0bda17bc5c143639666137c1b1488b953217ac5514879975e2c445118b61129a205c5bd868914ed1a962a086a48f6f1edc26b482d88021cea3e6c4db0e7514c6012853101b6111a209c30d082517ce26c85f288331064524470188ca100438042d985b21f344e742dd85b60b744e0473b863e1cec4164825904a046408a8cd6904b33bc08b8d6e89832a5448942b796ca040c513420795ba0f5c10382b6896b112425a84c090170fc426b432981ea0ca2391c72305c20b74514472393620b6c4e346f194621aea356c6ad0de21c8a16cca63153e0b64507455f8156157a400c87913960b844da8a2c8d5b2cfc3568b3a8fe32cf42a18b408ee7254c11346f98bbe32b2350ca4d13920b6c16e89b28cd71d040f287728c772c1455e43299c2e0ca22dbc5ed0bc62bb22c8ca2302062d8227dc58f0b2232d40f644839b9a37542b38dd0886b13dc30e831f161510ce76e8b7086c720045918a4b15e61a9458e41b5836a0d8a207cac30cd50f3e2a08cc286cf2cac7358b6e86cb0c7c59e436396ea39ac599402f8d9e00ba1b0c3e513d50cfe2368c8d06122a5a185c5c90b8e000c1bf83ce853b17ac42c4231942a0d8a0e1c1c304620d941b38e068463346c1b08d18838708c468e402f805e05ae088830102a3000c1c8816a8223029404f8303025e3cfc760409f829e054404e8f53014500be04f802f0e0e209204fc111058a202c017809f0b3603a407980ef053e2f9c2078528813f0444162880b005e027c412859b01d203bc151829f0d4217642948bcb09f614640ca40c787f2135a04fc09f104a00bc40582c5022203cc4b28e590b3603bc14f85d90615027e017882510160b1415f81110b3603a407782a3053e176435081750a5213ec18181bb1d86065435d825301520bd2017c09f06022fbc40582c50222166c017829d086900be412880b058a044414f87f118360cfc08882c5013e209414f87f10b362fac01784830a521be42db84e10b9e0fe42c9843309a500be4128111058a202c04f829f0fe22fac15f8c1b0c9e0c042cd85290df216dc47e84e109f606a42e783f903862d7c01e84d7027223ec0178441018e0ea444540c78c56015c089863b1bb500be6738d1f1a5a332c68a8d0519ee031c09f802e8fe3339429443a987ae075c1d441a98b6e393204fc09f057e20940d781ab03520c0c6588e91012506a604f8825035206bc088829d10160b142cd852909f713844394435904a06bc0d484fb061721cc294409f813e209421a8c790a6e1fc42c38c1b02ea0c2c0018827849e068a21ac825058a027c413852909c20444236859b053e2fac0ba85c70869209e04f82bf104a209c162852909c22fac5638174904f04444608c8c813f202c1628111013e20943f8848311f6306c09d833f8b36344c197833f0512009447b86ef0a512096162852a8c7718ec1ef83e5113118ee45f83e1112507b60b985cf02e9027e16281ed09063b9407a809f0136))) (q (q (ReplayFast.packedGroup 6 0xb7e2e882df024e2de2260ce1f077112d62f088be88b710dc151840c886f177421b865a88b30a0443d44378bca16fc6178a250c72198a0bdc17b02d910862548876883732342f983dc88330c7c20d440d8b7e04e431843cd8bba17943f2437d892205a427181cd09790dc62488be8868b0cec5a3434180420d5a191c42d0b410c16205837084933944001824906022f8a15ec40916d90abe58c82bc854f3d140a5420b84fe0a0442741398272082c144cc2f0b7e198c26e886c8273309c32d82bf027203cc04c820a84af155c31e41398cb600bc2ee802d0b7e095c07684790272179439f86630d3a2df465b8329072e008c1d28dad0a4611641a88b6284af196c10582bf013316fc2f28acb0131082e0168c9083df067447441ed8bca2b2a0e5c31f06362b220e3c19d090906ee230879c8323095c181417b807a071a0aac2db14d900b6317802d0a3a06440168155066e05ec29c8455003601bc375417b805a05540c883050b7e05ec17582ed0f1212643488479193105ee0168155060616fc0c883371d661e2462384bd01d105560dd8301032205ec0dd8539079a00b40aa83830832309a0ddc19102f614e461385970bb2245a0bdc191005a0c140bd82eb05da06ec2df87890d2238640e7417b82f606ee39b85bf0bba0a9c2f28d2f0f3905ee1818191005a0c146138eb30b76073c1f884c702f63d4c3cd41558a7205541134191984e00b4182800d037611240c882eb05da07b419b8491077210340e54191805a06440f6c37d037700b4182800d0b3e0cdc2488479077210340dd82eb05da072e07b8011193106ee016859f03230cdc1dc858d1376124460883031d6612f45f4415593761394127408d86060fe4540403586620d5a016c02d006a0a22020c34106621db201ac041006a12440168449018d00d600685970b7e010404680350a72089c1168f830bee05541f98bc5055e14a20aac539044e01cc22a83cd03dd00d624c802d060a16fc01a877f129612d41a0833101d61db42e38bc516ba2f3201ac0350a51023602083050b7e023429c8227045a14a4039854509c223f433f83310aa22dcc22d8e5302a90236020802d08920c142df808d0efe252c204852909c206440f6408d805a0034182804104160ba464685bd01ee00640c840418b2200b62df8789008200b40dd8691093200342cb8955011a14e42e88455186204ea0ddc5bf0f1201042df802d07f2125426b86bf086e12020bdc4950d6100b60208305098213840bd827113761544016859f0a7208ac27089bb0b72165c3758bc50e1618dc21085d082f716fc3c4808d8b3e0c1426084e100822f2c0bd800d0c8225542fa8c8d08da04ec6504041801a165c26084e1008206ec29c8227079a08b44dd808d0bee072c7c188cd03de0fcc157c4990a12174409780b50262029406b813300da027c1e8832283df30c420c41cb86120d120ddc041060a13042cf8035184d06465ae84e10b2e23345e68ca1019a05ea01ac4990b7213842cb869106060abc17682b303760ddc01a81910b8e1f5c3118be10c91010618284c109c200340e58539044e08b44dd8bb70a8a154402081ef0662240c5b9845b02ab02ac28a83551096000409780031e8e055476043398922134c26b846d177507be4b28338839716fc3c48597060a13042cf800d0396171c06681ef191a17d62df85dd0bca184473b8635185e2d8c53c8281180107be18284e102f6171c34e8ca083971244270817516ba06462cb85d1178a2f320bdc28b039503362dc81bb03de05ec4b881910fa6110406645d9978a000a2dec8b106ad167e00685858b7e1844209879c89c70e0c60344a58bbe2132234c67f19550a262f2828888ab23744dd44198eca2a0220bc88308aa2272209c56d0e5e1702068c0d104590e761f0895d12dd0c160068f62851311ac422420b8bca11ac22c8acc8167058c05941c78ee6025405581c6801b1774006830515d20a24006830515d226ec270862f057e082c4af85c10e0a1ad4735812a860b0034317802f19da0c141bec5dd05110ce63758ca3038d0c1618b800d0c5e00bc15f851d12be170438286b519da177420e820a8513119410540ef805e18ba074cab107121afa04dc02f0c61003638085bf06c60a2400680f30b7e026c195830502ea03bc224862f005e03a42348a8115620fc4378432b89c613945bb41cf88e62a02077c28902ea0034317895f01e6165c07784190b821c1434186b5185e167c07485cf0b8e18bc01785bf0faa16142de832b08e6073c558861f096e2f62195c5bf082d073e1818473039e1822144c4a5013618bc0178339001a0cac14480e90bb203cc2cb85f5089211a4540839d00e2112401785bf082611a424a837d150212dc302c39d17b117d6006895f062e03cc2e087050d061ad420e859f8bca331a209c5bd082516462ee846b08ca2b22260c5bf0a51003600684a58b7e0d8e15f86308417179459f400d813616fc006862f005e1474182858718f21e22101c4610eb9026e169862e813317743ce846501310036006809b0c6200bc087c3510a45026e31885e50bba28942f285dd1626003404d8c2f0d8a00bc60d81d104ce17942ee879d0f122eac4a7881908e611942cf409b805e102419b80ed08de0d440f684fb0b06082a04cc5e5167e181439f400d853e043c25283630026) (ReplayFast.packedGroup 6 0x5c5ef407d989a33ac68781151d5e334a03dc397024e2f943408f7d02a619d4337867704861b0c78e82511c3612342bd81430ae2101420381e703d201f403d852f07b6097232ccc6d11a9098e130826310fd129e1308199094e23fa325c52115ad19260ce8ad48c43067413281e10d82193230bca630bbe298230ac19d0e2e33a2301cc7f19d10bee540891705f60c0a2c0c3350cb110c645b84308a7f180c016452d89223122070c337092211e402180e0883b12b420e831915a1141e248846d09ad13e600386f289bf165c61c44b3807620ec40f819f10b5115611485e307f7211c4648947033226821b0c3df06c108e60a58649019e08e217ac16905e90fb62fb84fc87b3255c0df884881bb00f406e814501ed0f2e5128a1d0a8228821e4ca391565034601c80d085a3137c2a682d08787262467543bd86de2aba1dbc84303362382197ca09127604a45c342d183ca0a0c1684279975e2c442448b7a84730f144e886168457147c1ae421789f22d7a070c0fb01ee03840b9421394020eda0d6c0570479056628a80910a76124c32583ed18cd01e603c8f5e825309840cd81bf0f5a1912064c6c90a422592003c5c9000e032428182170359032600380a702c209cc2c585870b02162429c84f5066a0cbc46887a3016a0324386822c81933e0c06b804d03fe0f0c1098133025e0754064876302b103262b380c9116604a443740078b0e1a1c0538539000e08ac310805d077a141c38540078b92140c00381ad9ca214fa003c0a70a7207fc00385c90a0639441e4415d813e0292003c9df1d6e057400187a3025a04bc05281311e7e053c0628159000e14b41ec823901ad029e13c85031686029c64180dd062206b2195c77d1cf109e613c80a708aa0caa13cc0a704f10cae04883ed05cb1b2437540a780ea029c34889a916860cd41fd4279812214e40d58c7b18fa0cac0ba8245066a00bc259827905ca0f2a17ec2691a450ac614182b105c21a1417e82aa8b6f1b7c13f86148abf2ea42ef8bac89eb165c0ba85c70b25116e3d38043087a1a740db443d88b606ca031c55f00c50c2e1af835a84831cdc3eb4167802a10f209bc0bf018635ca069c5970a45028609b80d301422ad447540d3918e02844a24017986e005c06981671ca21c2a0b3c01701a6059c06b815904820134011812f1ca2000c09882ef049e0f64017812d0346029478d81810a5a3a0c04f81ff1839059e011816717dd034e2fb805f01a63a44185423d95da08f463843bb87763df211ec5b714fa00bc4ba87eb13c208f45708ae70c7222220f8c4dd033e0a6427a866f062e20240f847ff818e0c0a3f3c499189108f63f3851b15ca1ffc4ba89e115da22243498675047a1dd45734035806a28da1cdc27f037e0e6c4c347ff805e2a423f5c6350fcf16dc1618a7c8eff06ac00646db858205422dac261037e1b6c4c342d185c20b42265c19914690fd626583f4835b06b40d380248b070b1c2da82cc855f160c2c782ae8ccb0b2c01782c889fb052c06e8bfc845308a441e89630332242a0bbc77f02ee05c46718a9c8877199427e4433886610ec5aa47a985de000a397c5970e5d192e1f587a88713285c3258692816302a4058838912c110ce21d84328fcb166c66747b9853e170c0a8851f0f711f5e4128c8a8fab177c45647b98b3627e2189cadb0c110546017815106251e6e57085df15c51dfe2ef87f2895705b425582268ee721443b6c87f0bda235239fc38509a10c4e01782cb0e7e16c414f859b06251d96017875d8b6e29fa39fc02f0e7e054636782ef02a1072e57181cb157d1d0e42c8103114d034600280d100c51cfe14f802f0596170c2cd8bd28e6f264421f472f8a6e3872388c71107be0f8449e471192362472380cc0918c908e602682388cd719ac3dc46b18d921ac41dc46f18ab2056211cc18104723072344c0910d111bae29c816c8d9314e427281a702e91ac62c6867f1c2d115619d84548d5f0cdc1dc46ab88da26f2274c4e916211a765e089b68d13126c369459f8b3e02d2230c54917390d961b285df08c11a0e46a85e310f9199e2fa88a28ccb06740cd88de8c83177c2f6887e8beb177c45245f38be622fa2d0c5f50b41188e4d2819d0c4507be32081ef106919060cd819f109118ee2f585e111a9188e4d2819f106517d62f585f38bbe230a2dcca7b0bbe29da2d1c5df16690c1618280f10f55118658a831f1681113e31d8b8f1a6a2baa20bc417089e1184442422989da1f9a039c07300de08a22d0c4b511a9164662a8e74886f19c47be43ed8122126c2c8814a83db026431741b987d606e204cc1ed086e0fb4079809887db16fc21b81ed07da1e2428ac0910a7600bc545807114a50fb60f68437005e309c07989a70b3a16fc28a866281130fb404443c187820f0c03889168b3f1c44097459181ba2bf21dbc4c118a10e0e1c18389076d155e2ab86aa8af3034c04445518b0215e2263c0db136d1306011874288b70e645ee433382c62a4a16fc1b3027107b6317845b0bba3d8c01781ed0b4632bc4d3859c83db16fc3c4845b03da14ec7b1802f0b36177424982df0bca131c19984c0898f13742638a79167e1b245be42df902a0b7c53a41ed984e3d8c017845b153615140f685148a8b0fac249847909ad14562df879d1cee30bc2328a4e898f27cc50184650d5d)) (q (ReplayFast.packedGroup 6 0x146c064823d133a015c0f787e70686261451d8463055907be162899d047a0b0c2ca81ef08c6095c4c241ef8d9e14cc5ff81b303de3412064c51b0a3e0b14064879b00ae084413b824505772a043c24277858a0b0c231898104af06d43c2424589361b3c162879b00ae16542998bff074606cc47283c51a0a09846658d1d040a09dc1228d148423146c28f879b0fce25ec1a1898107c2118c18c8d250cda28ca064c51f058a095c10880c9092a2ac454084b707ee033c36940c98a36147c3f3834307e625b41ce80c9110e3842108c51b0a3e095c3f38343058a25ac108805708c60c74156c6cf1a49095e28f82c309361b3c11a8ab1150212dc75e8377187e0f141d14235858a1e12108c7e712f1032628d851f075a0c6c3f383f30686384203ec07d00aa147c2b8407d95a20b14161807d0d9e0324108853b0a6e06cc02b823508ce341412b83b71315095e0ce83c2846b1e144fa8b4d0c722d22108c49b0d9e0b142bf83a30a6612e44d5815703ee05cc15d8433062e119c0ce8c210c2d032603e86cf0586032439e801702220c045de40c980fa2a0424d8ab10472058c25e407d8586149c03e408d818e0fdc18180ab05e901f602a82c5058601f428d86cf07e62b4416282c300ae02343c28b4915ea0c6c30a89f4811b119c69683e507be2be203ec3f315a226345ab89f715ee14945a5805704fe0f8423384a71a5a24b429c80d080ab142402a821115a2149402b807d00aa084456885090586165405385390d820c540688917135603241f981d11a5a343c0df836113e901f610880550a120b0c03e858913261494383808d092a1c0c1d180c703a6045e2808312811b01f42c480550a121494383821115a20b0c1ec805707e6023447989290e2206fc2338116811b066404681bf0dfe261a046c9fb0bd627d203ec05504222b4416183d900ae1424367823511e609fc0df807d132a0674495808d0e0e07dc299846312410236046892f15a224641f0892907e6119c297423583320a6c33a847703be07840df826113f5084602a8509058a149401a877106ad07f63588706829f16cc4e641179bfa34b462681e880ab0f6416282c300aa1484108869f022e053c47c8943037e136c0f787fb03fa19ba0a7c3d90a42015416182110d3e045c0a78e5e83fb16b40fe850c829f136c0ce84f1038e1b7c1678f5f11dd045e1618199022e0a6c33a822f0c8a16d43f441178332142408b87ef029d045e0cc85ad037e261c1cd86750cee08bc23b82690c8a077c08b83668423084411a89fb0c062d4211ac5b50bbe27fa108c8f3038e24aa0adc22d04ae089202ac37b07b20b0c2ca852100aa1a7c0ad8211046a2ffc154c0911ca2327a11ac23504d7067424289f0846b067426d81c713d6187434a84fe84230b0c5098ba117361dd437186711efa299a0adc52107b2056c0e385df07122e720eec59517de2ffa0adc15b05861fa20adc5090586136c27886d50422177c0ad81591442280c4f683cb0cc1056e161870a80ab0bdc16183d903fe148437585df0b4a27ec3ca879316a209fc0df84db033a1bdc4ca864d0cfa1b8c02a81dd05520ab4285823502b6154c13546eb85861bac4ff470b8bd62902375c3d9038e2d52360c2c30a661b3c5fc8f7e8d630b0c00b83568d0f0b1418086850c1114ce367813a87b30b144d282c50a6614242ac869d05861a1c1ec8e008d0f0b1429985090ab21a741618785150219b435883d987b206fc34346b19b960464688469f86de28da299c5090a8214ca34ec2c303a51a1e2ef89588d0b1e9c314462d8c5a128a341c19d0fdd18b62f083fa8ae32d6c2ef8b56890f0c7c4ea84188787066449542ff9b22349c0898dd883eb0bfc218848703e908de34f81170761053e5098645143103661e18d6c8097046408a8cd88093053c034804b1b2e336c6ca83d10091012e0a780690096044c06c8d2d1a560c1c11b40c39bae33c408b8d70817b33e44cc8d76816f02dc06180bd197902de67a80b71a990ebe6a48d4d075e352a297c6cf1a5913ee1488521140a13ec48444ff852e15d439d44fb8f0a026450688590a3e06744088a06896b1f6c36587d8880b190c4d2401b8b66166c14f83d3080a06a42924011803600440d842fd833a0a6c27982fd0ced12364cb802c823b001c08e448b88c61e2a210c86510a6215c42e862d10be15342104217808a22c407b821710e9101e23d84910b1203fc15c8b5d1c9e30fa202c4090db50f0624a86f287531484446438591aa002425a42fb866e1ac2027c04f07510af664682bc85430a8427d40098d06235400485dd11a50026004838505860bec16283c0870b11ec23f88a3005e101442442fb80120b14424840511460aae5588a8105860e142ca84950cda30fc07580f116d228c40a5823906fa0bea004c3db00120b14424400987b60b0c43086930cde19ec13f800911520aac46a82e110dd00263e783db052203ec16188610d2619dc12888b30012049c437440587b60b0c430827f082a0a443f688a901f60a941e0c1b511460f6c24a847509ae2ac433688b3093a12dc2008ebd187e0e8c19f851f0a42297446588c50f9a226219fc401111a08e42318121091506d624a859908da0ba46468cb30a0e06d475e83c1059230fc36e83a309fe0cfa1edcc2f11a5097624a84750ffd07a64aa830283cf) (ReplayFast.packedGroup 6 0x10241f38c3b067a305c367854f0b7a393c28780b7088d012e31d82c50096015429083850be617d42d98595191a101c10b40558096168402a86dd0ccd015629686668097105406440358066012c02a82c3006a0b142ca85a1092a1a445588a81096e19b475e8c3f122e01f421e853d17da0c0c0ad80cf1f1101f62ca8a810cda30fc48b8ab1093a125429086f30a02223419f80c70472118c4158145040d015633380358d3e1f9c28d8034809701f40258033058a0b0c02a80d901be28dc18b81b5117222f43f0861681bf0b0c3c58855113e2284558827f143e12dc344882881b301541c2849b058a0b0c2ca84150b422ac452e845b07da12dc4468ebd0d12118c041c11707ad01f6019863a809700cc02540558a42146c0f7404b870a0b142524033809600cc28f807d00aa1b3c2d883530a360b142ca814d046a143c07d814105d202da02ac07d0066147c02580550d9e16c428d851f0f360d4c16285950106143c0648409088e053402b80b7008a00f41748c3b074a0fcc1d88b0715fe23ec37d40b782ce03dc5af8e510492209c5de4083858a03ec28d82c506da12442bb4055806616c403e851b0a3e012c16285950106015407d819d0d9e053437b85130a32143c05a864d19f62d7c0f080f704b6036417483f30421015604185b10a36147c162859501921b3c11e819d06a61bdc312864d03be078406c8c9b016e0c6c3fe8055160503662048497029a0ae42878f2b180902de36786010b92053410b8d008107147c0d680010b62147c1628595033a0d4c07d84090a1e390c5af827d01ee0a5c1748675045e1c9c3c3407d809600cc28f82c511620d52026c0fb006e1642019c03300960b14458835c806701f402582c50586148406f83e702ce05341bd81d1009a0b0c03e85b301be10241b786c700660e7c09a8378809b0b1401e89391c9e0c4a019c07d01be0f9c161804b06de0b1445883a502ce07441ba837b0a42053436e835f006601341d88083023236e46da83b5075d020e6f78d291bd90136162804b00fa0d7c29080df05861b741f3837b06de0dd40b381d111620e94019814d0812105402680b7010612d43ee87f7038e1fe205bccbf0232354a041c13f19c204646d3404d97e636bc05b8db91b3636d45388db71a8a0f440188301060e13246d983210106048c072869a8067102420a816301b2047c0b88033009903663c2819d15fd01365f98cf119d6337c67a8cbd19e600c4026817d09920c1c09285f08067075c0d18dc31a8e36746e280d9006611146e441a382321c820b1c3b103ae058c08c8dc31a8e0ecc6e241639bf634a46fe411f896a06743fb40e5809a08fa06fc04b01930b1407d407d80960b142de405582e2047a025c055058601f402580c901ca037c18081630aae320a0b1c2c50a36147c36783011d5e06cc28c831281bf03940ee82c505860b4c1a9849b0b2a0c0c75980df02162ef41d18163002a068c0d48a3701f906a62d983530a3e146c1a484091462111a0d1c49b136e18f41e38a3682c73acc2ca849b01be0c1473c89b6822f177c1fd40df8042104406f8bbd0351039628f82c5058616541c980e5003e004c287811703ce037c43941178026008400f82c50b6616542878e3f0a3e018428d87a70602093c0d18b5e81cb039428d851f0fce0d0c16281630386072c0f481b31ca23b0c4db86cf022d07a628f851b02c60b143f382c3135e0c043bc815a83971f9c16281ca8387058c180851b0a3e1f9c1a182c5033a1e6c0e181cb892a2ac451889b683870fcc36781c30a32075411841638a3e0974109851f04ba07a4072851b0fce0d0c12281631ca2045a0b1c24505860b1428f851b0fce03940f4830303ce097411b8393074614f412d851b0a3e144c5f6816303950916162851f0a361f9c31442378a360d0c4db8e51042618a408bc3f307ae052408b42138a360912072ceaf06060b0c11b85b30a36147c3f382c50b2a096c180895503ce0974072810b08723e5c22082450426072a122c19d0aed072e122848b0396046462e41cb868636cc6df8db51b7a176c0e54245868634145e78ded00ae072a11bc5950b1a161c2c781a88423341c681856719fd045e245823711e22ada072c0e50ddd032602a807d00960b0c06482110a4a00d408b823d14322cc458584630ca1045e02a807d0422149401a80c9022e17ac1224117950203241088ab107ee03541818eaf0d620b0c0e986cf0a4a165408b83f4848b1494580864b07e60f8402b848b0a5d0846064804b0586148434f8211048a324a12bc5eb04210916161869f033a09144f789e9063e121c2ba8648848b1a7c2d1827f0c920c7c2ef8b0e842328645cb8b31033a16dc21a40c980960b1416181ef0a421a7c10880c914322e5c31c8ba48423126c0fec00509f907be0fe852481930b1416185950a42297406485eb170103260ce81ef01922ffa0f7c5eb140e18e419740c9816a39440d98091193d012e16285950192268c0f785211336012c4d2895b0fea239c5ff83870551012e16280c9058607bc34f89830a42266c3a7897d063e08443c284951562138c65384b71d7a012c06142118d3e1484064869d058a0844343813b0f0a12545588a8107460c0c25b8e1904de14f2108c2c5071a0aea0f7c9a312e6149402b80351306118c299870706d225f2064c2c50a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x11e02480530dca162402382c3006610b45fc803b00520b14028851f0d9e1e1421684b90d4e067403e808080a3011c02480530dca03c4162839300a20b0c0e980850b120c5428b82150436056c18140538092023400b851b0a3e303c62789070b860b0c019842d17f200ec1628595012e0c5425c8052812f184c1d5828f0b8e1092046c033085a0ef2023c0490932011c046850302e5023602380490b12140418a40478092126416285950f4e06cc02386e50b120c541cc821f00921b942c4831506063b0c31e4047858a130400b804706de0d1a043c51b06b10206216851b0a3e10cc3cd845718e901f62ca85190319012e11583548077012c24884d10096124426b803b002e0fdc019842d1775012e01d80c9092a0b0c5408ab1002e023201dc2c50076124424a80fa8077135c1f88f89002f02042498703058600cc216808109261cfc00b807d058a012c0148a5d187e1a9c397803b0dea1c2446f4081858a012c3c24017858a012c3c2853b006610b41618493002e1cf2025c033085a0b0c02584930102320400bc4d707d6005c1aa4081858600cc216804b09261cfc03e808114ba1b3c01482c5010d02062908033085a146c1ad407d806610b416281b30a3614841ad405583161ecc113405382ae04ec21780a280970b1402580fb006600a402a87710102025c03e80530586147c05c8453148102062ca8bff012201c44d6407d858a012c07d849b01760154014803300fa02046408096817707f407d4081858a01340404097833206743ef84b10c36248a029c04b058a03ec02a804d093600cc21682c317f200a44d586cf0276320404086cf00a50156019842d00aa14844d5404d81f618a42aa80a70f4d012e162804b02ce01341a28043132d0136162804b006610b41618bf9092e01343678029029a30fc64080878d4e014e0cc803b0dea2452025c497058600cc2168bf90096013436780870b5e09fc02984570f36040c22980a315b232040f8891480a7021c1618033085a2fe4025804d0d9e00a402986f5058a06cc3cd843b0101021e025804d0d9e00a401982c50586021c02981b300760202043c45708a62772026c497005200cc16282c30a42147c73a8589190206cc0268087012e020405c845309f502e63fd86750cde08bc33d80b90176190c2298b868177114c5c040b984fe16bc61a40978332067401d894312820e2449f4087800a3c545f0814a810300cc21682c317f20f5a026c521058a125c73a8589190206cc019842d05862fe428f8029009a0204043803b08a60f5a043c033085a0b0c5fc82c502ce074422982c5036600a401980838206013c66d40818a420b140d982c3094613ec019838f020635aa029ccb90b1204ec36586ce809300cc162804880530b140198029009322c40248033085a0d52024c42d116208aa014c033005211443338033085a00a422b888d0a3e114c02482ab1175012602982c3006600a422b888d0a3e01242908453058a02043c28083080622ba041c8b904fe136c043808311e9021e26d83fd100e19bc7be861681070c5c3724081806610b41554053806600a4229842d05860aac42c40498b5616bc42e40298052146c019842d06160ea2014c0b900920b1401488950066014c44b84dd058a210413f8033085a22440fa82ab1125014e420827f0fda223a014c033085a0b0c5fc80b9010604f401982c305ee35d404082d70602361c06280bf005235fc06a800519b6037410d8d8500a6025c018cc43086e19f2014c2f70586020c1808d87005207fc09e8e8f1d32360466d80dd0466088c063402983fe361c09e80ab010e34fc06a8d7f1d16360411980bb006200a46c7890719b5035669f8d87032e0e5413d8224817f020c16281b31afe18b40418c0d0092165429e89168103020c181838501023acc162839301b207246cc804907f2147c06a81b31afe037405f88310a9220e206cc2c5036635fc5408d9707c6128a05fc3e90d7636140a282051a7d020618182711d4e020c181827101b207fc6ba8d8902a604f417b8cdb017e03741108d3f0102183c0fc85eb02f103760418c0d00920b1418a83a30ee20d2c0a48d8f1a7e0ecc1d28d9481b3009c02d8cdb005600a46bf821d1a7d02e60418033085a0b14161883b10b6036406e8c0d01ca0c0c05c83850342037c6bf821f0745039604182c30066037479f885f10ca0e142a18d988173020c1618033058a03746ba8c0d085a03640ff813d05ee0c0c6c4838502a6037c1d18221042a34fc6c280b9010208ec305868d05cd037e24a829c81bb10b45fc40d9836612cc5fc8d7e810700cc08180490586020c54080d907ee147c21040d995022ac416180ab01aa0bd4181408380660b0c04140c797ee34fa041c42d0c761d0a024c595058a015403e8bff010606cc24d83a3058600cc2168bf90a2e031c2d781031afe3614024881d105220bc419820b0d2619d4337822f09dd01260bf8d75058a08041028d871a7e0c047bb83c501ba0f1c1df87d719b618ac6b48d8f047604dc0158048818f06cc42f884f103e12cc0f28de481071054063859500fa2ffc1628033070a01540d982c3085a2fe404140c789360b140fe407d8b8e04ec01b89070af2016a02ac7070a4214ca025c7070b1207da019c033070a00cc3ea803580660b1401a804b0b66165445880fb02ce) (ReplayFast.packedGroup 6 0x1ee2f28afa809f013c03d40878cb2098c487826510710216174801280ab060c02a408383321b82040caa519822a32003c539000e176203ec471002e0b1a039c07302562dfa039ca5900db171400b40678b8a347202fc9b701f5007e22c801e806329dc558803100da1174017847300cd00c60188ab108da017c0394067956203a4240405f976a2ac435f84950db20fac017848108ba03c402f807d02960484033868105c2288a03ec3c5062a139c0ab406d967a2ac4224806d14ed00c6018845d01d200ba018c2d700fa2d840338031144501f653b8ab108e600bc22e866500cf2ac4224806702822cf4036c32516f5019e7be867704d219bc78e86c300da01f403383da80fb2d8435f87bf05da0bac1f78b1116f6139c10c8bae80cf0c0c12d807300ce2ebc2bd84cb0242320c4a640738d7e0c0c1b883f880cf2ebc0f28067129901b65b084ad167901ae03583fd0846107c664851d1586157c3c4875f04f2177c58a8b7f09122eca035c33707721e22034c49502960ccc1bb4067814e0564295406183321132029c0bd022a046466e4039854603ec07080390922059c02188b103621bcc00383a5193e1eec19c8094809f013c2ee85e50f8101460cc8384809f014402785650f8101462f1804f0ef61594027c04f00a6005c23f847b005e014424a83ed00da01ac03e8273025a04c43c0832a80a3013c0298051010e018400b847f08ea11240338083010a0202033c06900ce1c4c0398734810f0584139408580d2019c2fc841d069a1c6a041c4931901020603480670e321e0c039c913028501460278053002e11ec23f802f00a1018600b847f005e11ec03080518e9201443b34061802e11fc0178751002e112423a847f005e01840ff847b00a21c5424a83ed00e601f61068b6880e701ac1398f570259018612c86330ce61adc39484ad0e95014e3e385df0f79013e029804f058a018403987c300da01a403e8e150bf61e5c00b84710f1d01f636682e30bfa005c03e876908e21d9a03ec06d08620b0c3ad4073802e11242fc40618e9a01443b540538f4a1e640298791080601a403682c5091e1e1436682e30bfa185a029c017089211c42fc878a80a317fc2fe404f8bc21f1a024c5df1551011e2e0856f0ad61a5a010c2eb191d00665c481bf1415003e3b9848280170dbc646846f085a006400780090015003e2378c8d001210240108047058e03b47c5810b001d011e0108c4707ce0d44237842d006a09c404a82e50a4500860e685cf188e0f9c0048409191a11bc116809501523af4007842d003300d43c4400f829e0b2a004c019001e0024291401986a2003c004852a801f006400783dd11ee006400783dd0812137c00485bb0b320cdc6768c4700420e0415e82af064d008619b8c4707ce006400783dd09ca14e40bd400f801e172460880090a51003e010846d0b9230442c3867f000e0024216850900c2394c152800302620ad4159800f0146035c09782331dca3d14364809d049e04140c0812c804317242c380070a7200642048173119a000c15a82b3137209243cf816900e63b343db8b2908d207cc0d3893480130084004803d86620cdc28d8356801300f423884090572008416080130012011c0488070808f0dbc3004009807a0084238840905720064160801301d60c5c02385bb0b320c3460187e30c4e1eac31b8c7d00920f7426c865f0d1e013c33a8f7d00a213cc320800880a31be4535404f845e090c20d86f916122dc45d089691731012600c802108e20b0402383dd09b20c5c02487850c2e3df433a86471115012618b85ef0bd6222c4b384f30709004e00980f6807b10a4010c471003210243638a371876173c2e482c107ba059c0c4817a8033163c142828d0042006433f803d146e03da01ec021007732343c4401f8526117200cc01f00420a341458285007614ac2378c47003203da01dc01f00420a341458285081211c400c86e6803f0084146828b050a125c29d80cb003e009407b831116850086022828b051a0084184802480430a141468045072603da00fc53b011e010c0b6401988120ae42e7849903d605ea009c36f0076004c21382a301f5004e01d8411051a00840098019003e16ec2988341061e0124124803c809300ec1a085bb00420064009801f0a620c3c02482a301f61e9c2aa85051d361e7c1ea85068093104414680210b762ef401ec4df180500ee01080130032007c2dd806100760d2450880ed0a6200f42e38249177a38fc127898f179900f62cc80ed0b7a10441468e408077165c00980610042006400f85bb00662e1429888f7016d00ce160809a8053169c1918b64802f00cc216803b008e012428f89ab0a36005c01482c5058603ec36785330d0a013c0a489af007a0e8c00f861f0c9e1822027c04f008e012428f8033085a00ec4d5853300f9013e16280470092146c342851f0d9e00cc21682c317f2005c01d83f3068626ac014804f01062b3c69288ed13b501260238033058a0124290842d0ee2021a024c2c5009200ec3c24049806600a4029808100920b14019803b008e0b0c014801700a2014c04085eb04d5020616182c5006600a400b803b008e290c028405385860b140198029002e00ec023825700a31e143c583ff00a22e04580819d090d01462d58049140a12b413f8103037e1a92024c7330f5d)) (q (ReplayFast.packedGroup 6 0x16fc14d861080d316fc03780691cf901be011802d0b7e32a2034cc2f0046177401680470e0a19c42df85e514f22e4c151845c80bb14dc249833514a60fac04984d30152269c25e401f80ba028400f40238046324200bc01701b901762df80a10d5601ea02dc1af0019008e02d81ed008e1c1436b8023081a065c32185e880b707b415f81ed008e1c1436b8023081a065c338805a804b001c3c44023851201a4276865b01de009402e80230a9d017601180a10a7603e4048816c804b07b432d806f01de02841428069008e1c1437486b50dae14ec27685bf153613743298643062e065c29a8c1b02da023c01280db00e6010c02e81e31f06093c51787d300061ab407883cd1cd5017614280db0a7605b415f805c80e70a1406d853b09ba14d40508c1b02da0afc27683910ac2078c02ec05d0956128412387d30a4501be07780a100d214ec03780750856327c37e865480d339dc3178099008e1c1436b85dd0bca0e1433c8bb080b71d54202403f854a1c8c52340378632026a00bc0170b8e00dc1168005002e171c01b8227025e057418185471d8100de00b8037012202ca01bc5c90b8e05b45e0814a802f05ac76785c9060600141534007892a00dc37980a7000e01a401f85f7014a027c00b821d012d005e24a80370de6161c29c8175014e001c03485f7007e00bc7578c31187d001e01b80a7092a1bcc00b805b0a3a00b4207800680b700dc34882fb092a1bcc0d58bdd000a08740884037892a041c039800518321c0c01b8479049a395c02d80fd0d7e0c0c05582bf05e901ce0588303018a05a408380171d5e01cc348837d01d204e406384cd1c32094c18989e481d3125415180f6818f031408381cf002e1254058830306fa33342718f3f00e63abc634886906ca0bfc06386ed0cc503160748106812f04bc76080970ab902c603980b10167394c1808002816309bc1388691092a0314110814b016202cc55840b1892a0314110814b18320ddc51880b10d7d005e23f8016820f01b429540738a2a01ca082c53b0926031202bc0570135040e0cf829a804f009c0c640f7804e116a058c0270161033601380cc81e3009c5b340e7804e0e9a072c02707a5038e013818e81bf009c07340dd804e2ffa06cc02717e9035e013891681ab009c44040d3804e1dba064c0271c85031601385d08183009c2c940a1814211f400b80c1099e15a2060c0a108fa125c1f38657097102ee2d78c32814315143c44085803e16fc04d81bb003e02142f28acb0b821c143958b24810b03bc32d401f810a03bc55d8c27032e140c64683cd0b3a007a042cabb005a03bc2df8085091a3104224895f0b821c1433885dd0bca18443498a24810b03bc04d85bf03761612039c027092a14ec5ff8091190624cc5e081b702d9010e52b806d008500ce019815080bf0c7404d4059892202143634043808616a200dc03302a2006c64640438bba01ca015c06b0065006e00d86da804f009c2e685990b3602ea013c0c901a6017c2cb8595018a142402180a100562f2463b8c61018219a476886070eb2017c2cb85990b36130c02c8c4b004e1e9c07e402b8086017c2cb85cb0b3600ac0d9898f002a1e9c38740a18192028406c404381aa0614021854a81ab017c0158c4b019231840be8bc901a603042ca80d9018a14242cb852b06be130c3038ed1038a144c46d402b8b2a032406c83db018a034c0158bd10ace144c5ed402b818a165406480d907b6034c0158c6b0ace144c639402b818a165406480d907b6035c015850911b23b4430380d50e71035e0698c530ace035a06cc0d901ba2efc0ec8c4481bb076c5e140d980be2f2462581d718c1035e2898c5a81ab165c2ca875881a7165c2ca83750a55031e3f88b388143165c2cd85990d09017e02f88e2811b0234050405f8b9a16642cd80d703fa035c06c80d3018e2efc615805f01a9031e06b80c70b36165406980dd0c2216540ce89e681bb165c2ca85990b362d4c596899f06e629a2063c0d301b216542cd82cd0b2e04e406385950b3211240dc8760818f02341c18c3d17aa031c0898c0a81b317342cc859b12022f7206bc5990b3603ea063c5cd0b32166c07184c680bf30ac2ca859b059217342cc80c702be041c02f40d5821a031a069c0c50b2e16543da40c98a320312063c5970b32166c089868517f503162ca80d2817302e42a68541174102fe5ca83cf172d02e62308b9a813708f44f186350eba005c3b2823d0bbe11d423d8ad1147e25dc1b98ac880f701ec294403f816e0f04181803f000d007e2e087050ce217942df801e812f092c0c8401f803e196a04ac8d703362e8a046c5dd07f501ee04680470e0a19c403d802d032e0a6a03dc07b0a3a02342df8095012e112c20b8199016e244204bc08d00f6025404b809b0bca228c0cc8925016f124c27c409b8b7e025c03d87a0812f104c0464095811a011c37b870480f70234270853f008e1c1433881971ebe01ea046c65b0a3a00ca023c62f0b7e1e242f2808d0136025473b85e50bba0afc32d80970b82011c2b68c91167e1aac016846d0aaa2a0471e409b8bba179404a8e77057e196c04b85c1008e15b46488b3f0d5633f4016860d00d200e204bc5e50b7e11942358b3f0c6a33f41f382de812b17942df82bf0cb60234004879d08ca2ae2046cad3079a1702023c19f008d) (ReplayFast.packedGroup 6 0x160018009005e11e4248873f01e600a4035800d0142025c04280a7009a0ca408d8287000a069438187b7014618fc35386630006002402d805d0506003c00b867d017606f40eb8195042a335200bc4dd0dae07ec6688652801f096c0ea81db044a3e0c6694005800603cc011802f014201a4035826700ee016403f82a31a65000e007801700560134042863100061e2400280b90a46006c03486630bce010a002c6310006003c002801700ee021402e8261005e1474012800c805718c415f800e804b0824331400f804a1842002c0030bbe003c002878d00d218c401286110d8a003400e849f0cc5003e0078630802f177c00140058006177c00b802b0c620094308805d002e008c01783910f1214ec082804307d605840938e39000a0272015c6630f1a008c31880250c22017401780030f12006c082804307d600340b0812709ba308c2b1855a802f005c3184025804a0a4407d40258c6200940018c2d0bbe39f40cc829b0cea019404f806080271a2c5e3400b90421af2001c00b00261e74249802b08ba00b405b853700f6011c01887070afa15fc33185510b16010c0f28a3d07760c5c16b84f500063a0c71f4031805611740448047016e01ec7be866f00863c7409380f6805b004c015879d005a011c048837308b900b6006802b08ba1e740238043147a269c02f402b8c6200bc4d386310cc601bc3ce809107fe00ac00380890086011c25681270952297a015c0910c6200ac15f802c805701ec03782b1008d006e0178c790036147400280a50de1004e31887890056004c0188047006a02e403d806f06c600b41688662806b18c4009802f0a3a00aa018c6c5017d004e01586310f121e74047845d006202fc021851d0026011a018c45d0c621e243ce808f00f600d42b982950cde19dc3618251008e010c62c870101c200c201ac07b08ba014422e80350502011a01ac08f0f3a117403782990cde1b0c021804708022fc42e980da80570034037808f0f3a007420c86b90d66090c36180430cc613741cb85d50cb90076200804280370fac2c04013806e28f2007c0bf0f11002e078807280130024007800b0cc9003e005800f19fa043a007c7890017002403e80130b6611c401a8009081203cc07a801b003a1b74050800b019609d407380d906f6003c0bb8a70801f11c400485b3006a007405080cb0812004c07980f500361b74005827501ce0dbc14f80c1069e13ac0c9855906ea0dec13383850f96003c15e8240801f3a34007401d8036004c292401b88120d441a9801b0d8e172414f80c8803711c400485b308120d4407680f5002600d4177837f10ce02b42578447003612ea009c0130a36305c29085b308e200d40048409019623dc06082a1003a0d5a009c471006a0b1c004c00908e200d40098c8d0ad1004e004803d0089002602280090812025401d833716ba01d4022803b067602540158009092211b40098c8901d61a44038804080eb0cec1988337005602f405481330a52138406a80cd193a06c404c80750162020c0cc8de2812b0ba43c44045808a0afc577804480b3025403b4045808a01642488471006a15a202cca8f008b03e4238803500b201143bb85e30f61011607c804500b211c401a888a808b03e43638013008a161c627800916d21494050853c808b002407c847103661b1c1c58045006a10240578455016902be2dd80d280b303e43638317001201642b984dd134a0a5433a822f015d034e060830916e502be31184f680b3016407c8471006a1a6407c86c7015e0c5c27940af8d8e0c5c238803500120e1438f87d080b303e4363847100b2138c3004059801203e423881b300b203ac36385bb120e04240228317006a1024050852504ea034c05782f301de1cc43a38745098a1d5a077c4f301de1c92069c32d16e6034c2cf837e81f303e407580090f12323423681090c0a2a0207cc013007503de16a866281e3178403740bf8a4614e429480bf1a420bec29180b7000e14e460d817a817f14a42918007035602fc07d40ef833e1a5c08140e98112011c41f809081c3127406dc65d0cc5032e72987a8817b0cdc0b2405380a602f46cc81131a61026e231809a818f0b043dc40c585461a12009c045002502fe070806b8a4201aa01ac42d006900360068c68805700340154095801a0252018c00d006101ae006806a8053003401440b9801a157a059c00d09d102c6006866a815700342dc40a9801a113a053c00d056d02960068ac2813f00345c64099801a1d4a04bc00d0f91024e00687c4812300345b0408f801a2c42044c00d102d021600688d681070034396407b801a253203bc00d12a101d6006874080e700345c7406f801a2ed2034c00d162901760068a7a80b700345b2404d801a289a023c00d14ed00b60068a228047003440d4021801a318a00fc0b9017d00366138023003e0a8c006401f8b7e0b24011802d0a6e007c19a8a5300ee124c065805b011201a42ee8c2f0b7e011c38282f90c22013412d808700420c0a026c2f10332083a00fc09b005a008c00f85bf010a011c38286b5009a344c18b804304061e72026c02d0046007c026405b80d200b401185dd185e16fc2f28e770cc629e402d8611163e020a02dc0ef00b60172034c02d016e008a016c0230b7e01a43bf82c9004600b403481970046011c38286710efe))) (q (q (ReplayFast.packedGroup 6 0x254003800b0002012c01280110056136c00d80d7003a1cec2f68071009e14ec094805880170254008802b09b6006c0038001009a00dc512825f129e0374004c043105a2c4a003c0050006008400380230022004c0048005005e2e643108baa801300140354007800e12fc01240078006006c010800900e600bc00580070146023c04580df1a1200640068d1704ca0272006c01b01263af2003c01b006a001c224800b0036023c3eb400b8006002400384490016003c4d3800d002a12dc1ba84d4801b000c002801b000e112400b802f00e6008403c8313189a036466b83fd001a017a00ac01b1d79003e001809300363b7c0058021134e010c0078ebd19ad003e00d805f08020036002801b00fe020c3e6800e8017002c0038003000a04540808073003611244d38f6f053e018c02f8083001e0c7c061400b8202006c0038449006a1f5a004c01b006a001c0258451011a022c0484007805a00bc0018005000e004c00d813b004200243d981d1004e313412a8d1d002a038c68f8039145601f4692807b0a760152004c0050006001c010800900ca004c023801b009604ec1b78d25063e01bc005805b1dbe024c7178a8b097628aa005c005000e004c15186088013001468780070026006c0df80a1009d001e0018021005e001c68f80090016313468783a11a6200340df8069144900360018021001200f2005c003000a008400d80230022012403c8d048013000c00280071a3e00bc01082651a3a3b7c717801b1a62008c310801e800f000c002802f0042001c00d8023002200243108a6505b62e62004c1551755001e2f6805c800b00ec001c00d00361b3c042802f005a002c02f809b00ae0024002802900fe099404b80030f6601a40038d0e801300242924029800a003400d800b00fe0214017805700be026c01686cf0ab2019c2a08d3080130034367802d0036002c02f809b027600bc02b8033000a00fc00480608017003400586cf005a00bc014804a810b012c006800b0d9e006c017805d013d01860168d24801b00440068005010a00f40304085801a001400885ed01090036020802f00960034011406b8bc6004a004c00900d500fe004803e8103002460d407b8012020203cc0090189018e00487e480bf002403c4039801209b201bc009167d004e0118037005e00e400480130042003201cc0390022018201cc02f001200dc009803900be00840088084807300dc011819d0e3900de004801100ca004c0168021005e026c02b8039006e0d0c156403980220194010802f005a1b3c00480570026026c09d80fb0d0a037403d8d0480230044031804080230044004803b00710046004802d002214e401d802501a204ec04c401180120044017806300b6021c0538947124e00ec04d86cf012d029e03180410046004401780870332029c33a829a814f00ec02b847703c10046008802e8007026c0014011814e012c0348009005a016c01d85090022065c04d8057014a34c430489c5164d0046004802d0076026c02b80a51a0a27142aa8011028d029e0448063804600bc3d780230d0600ba001c057000638bc4aa8d30800738340318002814b0dec367407d80fa0172051c01b1d1902762ef804480fb098403e405d80ba0b74597409780ae000a025c009002501261c2819d172d010604e8089009100260128097008200241b5804b081603fa04bc4910082135a02ec09700b902862ef85e300b901462f08050813f015c04d802d1a3d01a62f1854d0a9201a2014c0570051002e00d800a813b178c4a94099878203ea04ac0470bda2eaa042c5df008d003e007808513d900ce0398033012901ae60f829f01c900fe03c805f010500de009805f006e01aa007c00f007d019e0078f728007019c0014097801e0f22040c00f0101012e0258002810f003c0434095801e160a049c00f1f1502460638002811f003c16c408d801e2002044c00f0df1021600787228107003c221407f801e061a03ec00f087d01ee007822880f3003c3504077801e1fca03aca5d000501ce2d9800280e3003c544406f801e2a12036c00f150d01ae0078a8280d3003c5564065801e2a82030c00f1551017600789d680b7003c13a4059801e243a029c00f121901460078a9c809f003c4ec404d801e2aca024c00f1549011e0078aaa808b003c54f404188f6000a01ec5e3175500ee29080028073026c0094035801e0bba018c00f009100be1c285df005500b62e280028057003c3b640298136347a012c00f0ad1008e007865e8043147c001401b8582000a00bc00f0195004e368800f80da000a006c05f05f9002e01782ee800f06fc1e540058a36000e31880430f1200140018009001e002c3088007001a12a42ef80e8801b1e2400580070006198c00286110126008c042805d0d52013c006811d00d1002e73e80030016001400b86630c22004c0cb8c410119004e14d866f1e3a02ac140801300f1005e0598017000a0b2200bc0171d660bb41814017800600243c48491075a1af423c8017000a12f426983f90a220fdc067852b0036155473c814b0071006e001878908f207044e9805713cd005e35e824d097a134a007c00300120082005c0030a52148c3c48009192a1aba002c2bf000a000c017806b0a4500163c48003092200bc23c80050e06002439f86bd00163e5c3eb85d700a5) (ReplayFast.packedGroup 2 0x140204009801a013400680950022002c00d808103a2289401584db037e2064001804b02de003c22f8b9100ea0022007c02d1b8d00360058095000e00042f680030022012c26d801b01020744006845f008a01d4021882d00e10036008802b0036013c0948059037e00b402586a300e22a2c03b8dc68017)) (q (ReplayFast.packedGroup 1 0x22000c0090002004400d80a0800300240038005002200bc2f1804b00d200045d386190dc61b5c56285df00a601b45458050800b001404480098012) (ReplayFast.packedGroup 0 0x5280030042000400480310bc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26824 : (runProg 6 (evenMask 217) (s26824,get4 s26824 0) p26824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h92 h93 h94 h99 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u28 := (R u92 Z1394 92)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s26824 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5019,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R (R Z5484 u109 109) u117 117),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z7629,Z3325,Z3325⟩⟩,⟨⟨Z268,(R Z5127 u84 84),Z268,Z268⟩,⟨(R u57 Z1242 57),Z5601,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2292 u76 76),Z6476,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3589⟩,⟨⟨Z493,(R Z5229 u93 93),Z493,Z493⟩,⟨(R u92 Z1637 92),Z5733,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u116 Z2599 116),Z6798,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3854⟩,⟨⟨(R u1 Z823 1),Z5376,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,Z5838,Z1857,Z1857⟩,⟨(R u121 Z2954 121),Z7223,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4503 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5059 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5505 u117 117) u127 127),Z1118,Z1118⟩,⟨Z2167,Z6272,Z2167,Z2167⟩,Z3427⟩,⟨⟨(R u7 Z314 7),(R (R Z5153 u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u74 Z1322 74),Z5638,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2403,Z6588,Z2403,Z2403⟩,Z3641⟩,⟨⟨Z599,Z5268,Z599,Z599⟩,⟨Z1734,(R (R Z5765 u109 109) u120 120),Z1734,Z1734⟩,⟨(R u116 Z2706 116),Z6857,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4121 u84 84)⟩,⟨⟨Z884,(R Z5407 u127 127),Z884,Z884⟩,⟨Z1895,(R (R Z5861 u120 120) u127 127),Z1895,Z1895⟩,⟨(R u57 Z3021 57),(R Z7298 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5077 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R (R Z5534 u93 93) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2230 99),(R Z6340 u80 80),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3488⟩,⟨⟨(R u7 Z340 7),(R Z5176 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1424 92),Z5663,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩,Z3722⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5299 u117 117),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1758,(R Z5788 u127 127),Z1758,Z1758⟩,⟨Z2826,Z6918,Z2826,Z2826⟩,Z4248⟩,⟨⟨Z932,(R (R Z5428 u93 93) u120 120),Z932,Z932⟩,⟨Z1962,Z5976,Z1962,Z1962⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),(R Z7412 u80 80),(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩,(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5099 u84 84) u120 120),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1195,(R (R Z5569 u93 93) u120 120),Z1195,Z1195⟩,⟨Z2256,Z6406,Z2256,Z2256⟩,Z3531⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5199,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1566,(R Z5695 u120 120),Z1566,Z1566⟩,⟨(R u121 Z2535 121),Z6765,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784⟩,⟨⟨(R u71 Z745 71),Z5345,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R Z5814 u120 120),Z1829,Z1829⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z7012,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4364⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5451 u120 120),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2042,Z6040,Z2042,Z2042⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7503,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4962 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5039 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5490 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z6216,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,Z7708,Z3353,Z3353⟩⟩,⟨⟨Z288,(R (R Z5135 u84 84) u120 120),Z288,Z288⟩,⟨(R u121 Z1271 121),(R Z5607 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6500,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z538,(R Z5239 u109 109),Z538,Z538⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5742 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2613,Z6809,Z2613,Z2613⟩,Z3863⟩,⟨⟨(R u65 Z847 65),Z5383,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1861 116),(R Z5844 u120 120),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2959 121),Z7261,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5063 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),(R Z5510 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u74 Z2180 74),Z6292,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3441⟩,⟨⟨(R u71 Z320 71),(R (R Z5162 u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5644 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,Z6620,Z2413,Z2413⟩,Z3666⟩,⟨⟨Z615,Z5278,Z615,Z615⟩,⟨Z1740,(R Z5773 u127 127),Z1740,Z1740⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6869,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R Z4167 u84 84)⟩,⟨⟨Z899,(R Z5415 u120 120),Z899,Z899⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5866 u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3031 57),Z7320,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5085 u84 84) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5548 u93 93) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,Z3503⟩,⟨⟨(R u7 Z344 7),(R (R Z5182 u84 84) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z5671 u127 127),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨Z2472,Z6726,Z2472,Z2472⟩,Z3738⟩,⟨⟨(R u74 Z696 74),Z5305,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1762,Z5796,Z1762,Z1762⟩,⟨Z2830,(R Z6938 u80 80),Z2830,Z2830⟩,Z4275⟩,⟨⟨Z943,Z5433,Z943,Z943⟩,⟨Z1971,Z5986,Z1971,Z1971⟩,⟨(R u126 Z3198 126),(R Z7420 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,(R Z5575 u93 93),Z1205,Z1205⟩,⟨(R u12 Z2261 12),Z6428,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3546⟩,⟨⟨(R u74 Z472 74),(R Z5205 u120 120),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1579,(R (R Z5704 u117 117) u127 127),Z1579,Z1579⟩,⟨(R u121 Z2548 121),(R Z6779 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R u71 Z751 71),(R Z5351 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u52 52),(R (R Z5819 u109 109) u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u64 Z2898 64),Z7184,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4387 u93 93)⟩,⟨⟨Z1041,Z5459,Z1041,Z1041⟩,⟨Z2055,Z6056,Z2055,Z2055⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7518,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z4971 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5051 u117 117) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R Z5495 u117 117),Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6232,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,Z7808,Z3378,Z3378⟩⟩,⟨⟨Z293,(R (R Z5140 u84 84) u109 109),Z293,Z293⟩,⟨Z1288,(R Z5625 u109 109),Z1288,Z1288⟩,⟨(R u126 Z2386 126),Z6516,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3609⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5248,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5750 u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2643 116),Z6817,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3881⟩,⟨⟨(R u65 Z854 65),(R Z5390 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5851 u120 120) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z7271,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4595⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5068 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5514 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R Z6304 u80 80),Z2212,Z2212⟩,Z3447⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1369 92),(R Z5650 u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2425,Z6664,Z2425,Z2425⟩,Z3689⟩,⟨⟨Z623,Z5283,Z623,Z623⟩,⟨Z1746,(R Z5780 u120 120),Z1746,Z1746⟩,⟨(R (R Z2741 u54 54) u61 61),Z6880,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4192⟩,⟨⟨(R Z911 u84 84),(R Z5420 u93 93),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1928,(R (R (R Z5870 u117 117) u120 120) u127 127),Z1928,Z1928⟩,⟨(R u121 Z3046 121),(R Z7400 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5089 u84 84),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u71 Z1171 71),(R Z5557 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2246 12),Z6380,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3515⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5679 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6750,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3756⟩,⟨⟨(R u7 Z710 7),(R Z5312 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1799 99),(R Z5804 u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2839,Z6950,Z2839,Z2839⟩,(R Z4303 u120 120)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5437,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z6010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7456 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5113 u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R Z5580 u93 93) u127 127),Z1222,Z1222⟩,⟨Z2271,Z6440,Z2271,Z2271⟩,Z3564⟩,⟨⟨(R u74 Z484 74),Z5209,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5714 u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6785 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u12 Z771 12),Z5357,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u99 Z1848 99),(R (R Z5827 u109 109) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2945 57),(R Z7194 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨Z1049,(R Z5470 u120 120),Z1049,Z1049⟩,⟨Z2074,Z6084,Z2074,Z2074⟩,⟨Z3317,Z7561,Z3317,Z3317⟩,(R Z4988 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5055 u120 120) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1109,(R Z5500 u120 120),Z1109,Z1109⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6248,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z297,(R (R Z5145 u84 84) u120 120),Z297,Z297⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5632,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z6532,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u12 Z564 12),Z5259,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1723,Z5756,Z1723,Z1723⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6831,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z4079⟩,⟨⟨Z875,(R Z5402 u127 127),Z875,Z875⟩,⟨Z1885,(R Z5856 u127 127),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7289,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5072 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R Z5518 u93 93) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R Z6328 u80 80),Z2222,Z2222⟩,Z3470⟩,⟨⟨(R u7 Z336 7),(R Z5172 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1376 92),Z5656,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6700,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3712⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5292,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1754,(R Z5784 u117 117),Z1754,Z1754⟩,⟨(R u126 Z2816 126),Z6909,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4224 u109 109)⟩,⟨⟨Z915,(R Z5424 u93 93),Z915,Z915⟩,⟨(R (R Z1949 u46 46) u54 54),Z5964,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R Z7406 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z164,(R Z5095 u84 84),Z164,Z164⟩,⟨Z1177,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1177,Z1177⟩,⟨(R u12 Z2252 12),Z6392,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3524⟩,⟨⟨(R u1 Z398 1),Z5193,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R Z5689 u117 117),Z1554,Z1554⟩,⟨Z2507,Z6756,Z2507,Z2507⟩,Z3778⟩,⟨⟨(R u7 Z720 7),(R Z5326 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5809,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6973,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R Z4313 u93 93)⟩,⟨⟨Z976,(R Z5442 u127 127),Z976,Z976⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3221 64),(R Z7467 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4940⟩⟩,⟨⟨⟨Z259,(R Z5121 u84 84),Z259,Z259⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5585 u93 93) u120 120) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2279,Z6452,Z2279,Z2279⟩,Z3570⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5219 u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1614,(R Z5722 u120 120),Z1614,Z1614⟩,⟨(R u116 Z2589 116),(R Z6792 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3833⟩,⟨⟨Z782,Z5363,Z782,Z782⟩,⟨(R u116 (R u99 Z1852 99) 116),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u121 Z2949 121),Z7203,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4456 u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5477 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6176 u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3321,Z7607,Z3321,Z3321⟩,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5027,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R (R Z5487 u109 109) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7634,Z3326,Z3326⟩⟩,⟨⟨Z269,(R Z5128 u84 84),Z269,Z269⟩,⟨(R u57 Z1248 57),Z5602,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u76 76),Z6480,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3591⟩,⟨⟨(R u12 Z503 12),(R (R Z5231 u93 93) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5735 u120 120),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2602 116),Z6801,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3858⟩,⟨⟨(R u65 Z840 65),Z5377,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1858 116),(R Z5840 u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2955 121),Z7227,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4519⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5060 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R Z5506 u120 120),Z1121,Z1121⟩,⟨(R u74 Z2169 74),Z6276,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3428⟩,⟨⟨(R u7 Z316 7),(R (R Z5154 u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u74 Z1328 74) 92),(R Z5640 u120 120),(R u92 (R u74 Z1328 74) 92),(R u92 (R u74 Z1328 74) 92)⟩,⟨Z2404,Z6592,Z2404,Z2404⟩,Z3653⟩,⟨⟨Z603,Z5271,Z603,Z603⟩,⟨Z1735,(R Z5766 u109 109),Z1735,Z1735⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6858,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R Z4123 u84 84)⟩,⟨⟨Z885,(R Z5409 u120 120),Z885,Z885⟩,⟨Z1897,(R Z5862 u127 127),Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z7308,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5079 u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1149 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2232 99),(R Z6348 u80 80),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3489⟩,⟨⟨(R u7 Z341 7),(R (R Z5177 u84 84) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1427 92),Z5665,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2461,Z6720,Z2461,Z2461⟩,Z3733⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5300 u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1759,(R Z5790 u109 109),Z1759,Z1759⟩,⟨Z2827,Z6926,Z2827,Z2827⟩,(R Z4251 u127 127)⟩,⟨⟨Z938,(R Z5429 u93 93),Z938,Z938⟩,⟨Z1963,Z5978,Z1963,Z1963⟩,⟨(R u116 (R u92 Z3106 92) 116),(R Z7415 u80 80),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z5100 u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1197,(R (R Z5571 u93 93) u127 127),Z1197,Z1197⟩,⟨(R u12 Z2257 12),Z6408,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3533⟩,⟨⟨(R u65 Z424 65),Z5201,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1574,(R Z5697 u127 127),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6767,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨(R u71 Z746 71),Z5346,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R (R Z5815 u120 120) u127 127),Z1831,Z1831⟩,⟨(R u64 Z2886 64),Z7023,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4369 u93 93)⟩,⟨⟨Z1023,Z5452,Z1023,Z1023⟩,⟨Z2044,(R Z6044 u80 80),Z2044,Z2044⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7507,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5041 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5491 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6218,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z7723,Z3372,Z3372⟩⟩,⟨⟨Z289,(R Z5136 u84 84),Z289,Z289⟩,⟨(R u121 Z1276 121),(R Z5614 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6504,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3596⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5241,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1692 65),(R Z5744 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z6810,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),Z5384,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1862,(R (R Z5847 u117 117) u120 120),Z1862,Z1862⟩,⟨(R u121 Z2960 121),Z7266,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5065 u84 84) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),(R Z5511 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,(R Z6294 u80 80),Z2183,Z2183⟩,Z3443⟩,⟨⟨(R u71 Z321 71),(R Z5163 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z5646 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2415,Z6628,Z2415,Z2415⟩,Z3670⟩,⟨⟨Z618,Z5279,Z618,Z618⟩,⟨Z1741,(R Z5776 u120 120),Z1741,Z1741⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6870,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R (R Z4179 u84 84) u120 120)⟩,⟨⟨Z908,(R (R Z5416 u120 120) u127 127),Z908,Z908⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5867 u120 120) u127 127),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z7328,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5086 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5549 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,Z3505⟩,⟨⟨(R u71 Z361 71),(R (R Z5184 u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z5673,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2482,Z6727,Z2482,Z2482⟩,Z3739⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5309 u117 117) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1763,Z5797,Z1763,Z1763⟩,⟨Z2833,(R Z6940 u80 80),Z2833,Z2833⟩,Z4279⟩,⟨⟨Z958,Z5434,Z958,Z958⟩,⟨Z1974,Z5988,Z1974,Z1974⟩,⟨(R u126 Z3204 126),(R Z7422 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5110 u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1206,(R (R Z5576 u93 93) u127 127),Z1206,Z1206⟩,⟨(R u12 Z2262 12),Z6430,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3548⟩,⟨⟨(R u74 Z473 74),Z5206,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1584,(R Z5705 u120 120),Z1584,Z1584⟩,⟨(R Z2556 u117 117),(R Z6780 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3805⟩,⟨⟨(R Z754 u80 80),Z5352,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1845 99),(R (R Z5820 u109 109) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2939 57),(R Z7188 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z1044,(R Z5461 u120 120),Z1044,Z1044⟩,⟨Z2067,Z6060,Z2067,Z2067⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7535,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5052 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z5496 u120 120),Z1105,Z1105⟩,⟨(R Z2131 u109 109),(R Z6236 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3380⟩,⟨⟨Z294,(R Z5141 u84 84),Z294,Z294⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5628 u109 109) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z6520,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3610⟩,⟨⟨(R u12 Z551 12),Z5249,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5751 u120 120) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6818,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z4055⟩,⟨⟨(R u65 Z856 65),(R (R Z5396 u109 109) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R Z5852 u127 127),Z1873,Z1873⟩,⟨(R u121 Z2964 121),Z7278,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4609 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5069 u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z5515 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2216,(R Z6308 u80 80),Z2216,Z2216⟩,Z3454⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R (R Z5169 u84 84) u109 109) u120 120),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R u92 Z1372 92),(R (R Z5651 u120 120) u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2426,Z6672,Z2426,Z2426⟩,Z3707⟩,⟨⟨Z625,(R (R Z5288 u109 109) u117 117),Z625,Z625⟩,⟨Z1749,Z5781,Z1749,Z1749⟩,⟨(R (R Z2743 u54 54) u61 61),Z6903,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4211⟩,⟨⟨(R Z912 u84 84),(R Z5421 u93 93),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1931,(R (R Z5871 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u121 Z3047 121),(R Z7402 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5091 u84 84),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1172 71),(R (R Z5558 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2249 12),Z6382,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3519⟩,⟨⟨(R u71 Z367 71),(R (R Z5190 u84 84) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5683 u109 109) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6751,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3763⟩,⟨⟨(R u7 Z713 7),Z5321,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1805 99),Z5805,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2842,Z6955,Z2842,Z2842⟩,Z4308⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5438,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z6012,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z3217 64),(R Z7457 u80 80),(R u64 Z3217 64),(R u64 Z3217 64)⟩,Z4925⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5582 u93 93) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2273,Z6446,Z2273,Z2273⟩,Z3566⟩,⟨⟨(R u74 Z485 74),Z5213,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5715,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6787 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3823⟩,⟨⟨Z774,Z5358,Z774,Z774⟩,⟨(R u99 Z1849 99),(R (R Z5829 u109 109) u120 120),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u57 Z2946 57),(R Z7197 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4416 u93 93)⟩,⟨⟨Z1050,(R Z5472 u127 127),Z1050,Z1050⟩,⟨(R (R Z2077 u103 103) u120 120),Z6092,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3318,Z7563,Z3318,Z3318⟩,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5056 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z5501,Z1112,Z1112⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6252,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z298,(R Z5146 u84 84),Z298,Z298⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5634 u117 117),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z6572,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z5261,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1724,(R Z5758 u120 120),Z1724,Z1724⟩,⟨(R u116 Z2694 116),Z6834,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4091 u109 109)⟩,⟨⟨Z877,Z5403,Z877,Z877⟩,⟨Z1888,(R (R Z5857 u117 117) u120 120),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7293 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5073 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2223 99),(R Z6332 u80 80),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R Z5173 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5660 u120 120),Z1384,Z1384⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6708,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3713⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5294 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1755,(R (R Z5785 u117 117) u127 127),Z1755,Z1755⟩,⟨(R u126 Z2818 126),Z6911,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4231⟩,⟨⟨(R Z916 u84 84),(R Z5425 u93 93),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1954,Z5968,Z1954,Z1954⟩,⟨(R u121 Z3060 121),(R Z7407 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z5096 u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1182,(R (R Z5564 u93 93) u109 109),Z1182,Z1182⟩,⟨Z2253,Z6398,Z2253,Z2253⟩,Z3527⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5194 u93 93),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1557,(R Z5690 u120 120),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6760,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩,⟨⟨(R u7 Z722 7),(R Z5335 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),(R Z5810 u127 127),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6978,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4315 u93 93)⟩,⟨⟨Z982,Z5443,Z982,Z982⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z7479 u80 80),Z3231,Z3231⟩,Z4941⟩⟩,⟨⟨⟨Z262,(R (R Z5123 u84 84) u117 117),Z262,Z262⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5586 u93 93) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2280,Z6460,Z2280,Z2280⟩,Z3572⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z5221 u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u64 Z1615 64),Z5723,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2590 116),Z6793,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3835⟩,⟨⟨Z811,Z5367,Z811,Z811⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z5835 u109 109) u120 120),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u121 Z2950 121),Z7204,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4459 u120 120)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5478 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6178,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3322,Z7608,Z3322,Z3322⟩,(R Z5008 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5034 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z5488,Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z6200,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3331,Z7639,Z3331,Z3331⟩⟩,⟨⟨Z270,(R Z5129 u84 84),Z270,Z270⟩,⟨(R u121 Z1265 121),Z5603,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,Z6484,Z2310,Z2310⟩,Z3593⟩,⟨⟨Z519,(R Z5233 u93 93),Z519,Z519⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨Z2605,Z6802,Z2605,Z2605⟩,Z3859⟩,⟨⟨(R u65 Z843 65),(R Z5379 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,(R Z5842 u127 127),Z1859,Z1859⟩,⟨(R u121 Z2956 121),Z7234,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4531⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5061 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1123 u94 94),(R (R Z5507 u120 120) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u74 Z2171 74),Z6280,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3433⟩,⟨⟨(R u7 Z317 7),(R (R Z5156 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5642 u127 127),Z1341,Z1341⟩,⟨Z2407,Z6600,Z2407,Z2407⟩,Z3663⟩,⟨⟨Z606,(R Z5274 u120 120),Z606,Z606⟩,⟨Z1736,(R Z5771 u120 120),Z1736,Z1736⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6859,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R Z4124 u84 84)⟩,⟨⟨Z895,(R (R Z5412 u117 117) u120 120),Z895,Z895⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5863 u117 117) u120 120),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z3029 57),Z7311,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4667⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5081 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1158 71),(R Z5540 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2233 99),Z6350,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3498⟩,⟨⟨(R u7 Z342 7),(R (R Z5180 u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1433 92),(R Z5669 u120 120),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u64 Z2462 64),Z6723,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3735⟩,⟨⟨(R u74 Z683 74),Z5301,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1760,(R (R Z5793 u109 109) u120 120),Z1760,Z1760⟩,⟨Z2828,(R Z6932 u80 80),Z2828,Z2828⟩,(R Z4260 u93 93)⟩,⟨⟨Z940,(R (R Z5430 u93 93) u127 127),Z940,Z940⟩,⟨Z1966,Z5980,Z1966,Z1966⟩,⟨(R u116 (R u92 Z3117 92) 116),(R Z7417 u80 80),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩,(R Z4729 u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5101 u84 84) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1200,(R Z5572 u93 93),Z1200,Z1200⟩,⟨(R u12 Z2258 12),Z6416,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3534⟩,⟨⟨(R u65 Z427 65),Z5202,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1577,(R Z5699 u120 120),Z1577,Z1577⟩,⟨(R u121 Z2542 121),Z6770,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R u71 Z748 71),(R Z5348 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,(R Z5816 u127 127),Z1833,Z1833⟩,⟨(R u64 Z2887 64),Z7174,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4371 u93 93)⟩,⟨⟨Z1032,Z5454,Z1032,Z1032⟩,⟨Z2047,Z6048,Z2047,Z2047⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7508,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5048 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5492,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7729,Z3373,Z3373⟩⟩,⟨⟨Z290,(R (R Z5137 u84 84) u127 127),Z290,Z290⟩,⟨(R u121 Z1277 121),(R Z5616 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6512,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3606⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5244 u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1694 65),Z5745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6813,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3868⟩,⟨⟨(R u65 Z851 65),Z5385,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1863 116),(R (R Z5849 u117 117) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2961 121),Z7267,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5066 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),(R Z5512 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z6296 u80 80),Z2189,Z2189⟩,Z3445⟩,⟨⟨(R u71 Z324 71),(R (R Z5164 u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5647 u117 117) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2417,Z6656,Z2417,Z2417⟩,Z3671⟩,⟨⟨Z620,Z5280,Z620,Z620⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨Z2735,Z6874,Z2735,Z2735⟩,(R Z4184 u84 84)⟩,⟨⟨Z909,(R Z5417 u127 127),Z909,Z909⟩,⟨Z1924,(R Z5868 u127 127),Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7384,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5087 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5550 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,Z6360,Z2244,Z2244⟩,Z3509⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 (R (R Z1446 u76 76) u84 84) 92),(R Z5677 u120 120),(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u92 (R (R Z1446 u76 76) u84 84) 92)⟩,⟨Z2485,Z6748,Z2485,Z2485⟩,Z3741⟩,⟨⟨Z705,(R Z5310 u120 120),Z705,Z705⟩,⟨Z1764,(R Z5798 u117 117),Z1764,Z1764⟩,⟨Z2836,(R Z6941 u80 80),Z2836,Z2836⟩,(R Z4283 u109 109)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5435 u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1975,Z5996,Z1975,Z1975⟩,⟨(R u126 Z3205 126),(R Z7435 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,(R (R Z5578 u93 93) u120 120),Z1207,Z1207⟩,⟨Z2269,Z6432,Z2269,Z2269⟩,Z3550⟩,⟨⟨(R u74 Z476 74),(R Z5207 u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1585,(R (R Z5706 u120 120) u127 127),Z1585,Z1585⟩,⟨Z2560,(R Z6782 u80 80),Z2560,Z2560⟩,Z3806⟩,⟨⟨(R u12 Z759 12),Z5353,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u99 Z1846 99),(R (R Z5822 u109 109) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u57 Z2940 57),(R Z7189 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z1046,(R Z5463 u127 127),Z1046,Z1046⟩,⟨Z2069,Z6068,Z2069,Z2069⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7542,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R Z4983 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5053 u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R Z5498 u127 127),Z1106,Z1106⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,Z3382⟩,⟨⟨Z295,(R Z5142 u84 84),Z295,Z295⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5629 u109 109) u120 120),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),Z6524,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3611⟩,⟨⟨(R u12 Z553 12),(R Z5255 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5752 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2646 116),Z6825,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4067 u93 93)⟩,⟨⟨Z859,Z5397,Z859,Z859⟩,⟨Z1876,(R Z5853 u117 117),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7279,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4611 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5070 u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5516 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 Z2217 99),(R Z6316 u80 80),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3456⟩,⟨⟨Z334,(R (R Z5170 u84 84) u109 109),Z334,Z334⟩,⟨(R u92 Z1373 92),(R Z5652 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2427,Z6680,Z2427,Z2427⟩,Z3708⟩,⟨⟨(R Z646 u93 93),(R (R Z5289 u109 109) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1750,(R Z5782 u127 127),Z1750,Z1750⟩,⟨(R (R Z2744 u54 54) u61 61),Z6905,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4219⟩,⟨⟨(R Z913 u84 84),(R Z5422 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R (R Z5872 u120 120) u127 127),Z1937,Z1937⟩,⟨(R u121 Z3048 121),(R Z7403 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5092 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1174 71),(R (R Z5559 u93 93) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,Z6384,Z2250,Z2250⟩,Z3521⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5686 u109 109) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6753,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5323 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),(R Z5806 u127 127),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨Z2848,Z6965,Z2848,Z2848⟩,(R Z4311 u127 127)⟩,⟨⟨Z971,(R Z5439 u117 117),Z971,Z971⟩,⟨(R u7 Z1987 7),Z6014,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z3219 64),(R Z7460 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5119 u84 84) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2274,Z6448,Z2274,Z2274⟩,Z3568⟩,⟨⟨(R u74 Z486 74),Z5216,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5718,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6788 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u12 Z775 12),(R Z5360 u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z5830 u109 109),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u57 Z2947 57),(R Z7198 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R Z1070 u93 93),Z5474,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2078 u103 103),Z6100,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3319,Z7582,Z3319,Z3319⟩,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5057 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5502 u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6260,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u7 Z304 7),(R Z5148 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 Z1316 92),(R Z5635 u120 120),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,Z3633⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R Z5265 u120 120),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨(R u116 Z2695 116),Z6835,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4092 u109 109)⟩,⟨⟨Z879,(R Z5405 u120 120),Z879,Z879⟩,⟨Z1893,(R (R Z5859 u117 117) u127 127),Z1893,Z1893⟩,⟨(R u57 Z3019 57),(R Z7294 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4639 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5075 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1145 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2224 99),(R Z6334 u80 80),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3472⟩,⟨⟨(R u7 Z338 7),(R (R Z5174 u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,Z5661,Z1393,Z1393⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z6716 u80 80),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3715⟩,⟨⟨Z652,(R Z5295 u120 120),Z652,Z652⟩,⟨Z1756,(R Z5786 u120 120),Z1756,Z1756⟩,⟨(R (R Z2821 u117 117) u120 120),Z6912,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4239 u117 117)⟩,⟨⟨Z917,(R Z5426 u93 93),Z917,Z917⟩,⟨Z1957,(R Z5972 u80 80),Z1957,Z1957⟩,⟨(R Z3069 u127 127),(R Z7408 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5097 u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1183,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1183,Z1183⟩,⟨Z2254,Z6400,Z2254,Z2254⟩,Z3528⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5195,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1560,Z5691,Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6763,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782⟩,⟨⟨(R u7 Z725 7),(R (R Z5336 u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5812 u117 117),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6983,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5447,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2030,Z6028,Z2030,Z2030⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7485 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4955⟩⟩,⟨⟨⟨Z265,(R (R Z5124 u84 84) u120 120),Z265,Z265⟩,⟨Z1235,(R Z5595 u120 120),Z1235,Z1235⟩,⟨Z2282,Z6464,Z2282,Z2282⟩,Z3574⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5222 u93 93),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u64 Z1616 64),(R (R Z5731 u109 109) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2596,Z6794,Z2596,Z2596⟩,Z3837⟩,⟨⟨(R u1 Z814 1),Z5368,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,(R (R (R Z5836 u109 109) u120 120) u127 127),Z1855,Z1855⟩,⟨(R u121 Z2951 121),Z7207,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4467 u127 127)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5479,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,⟨Z3323,Z7623,Z3323,Z3323⟩,(R Z5009 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5035 u109 109) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,Z5489,Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z6212,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z7707,Z3351,Z3351⟩⟩,⟨⟨Z287,(R Z5132 u84 84),Z287,Z287⟩,⟨(R u121 Z1270 121),(R Z5605 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,Z6492,Z2313,Z2313⟩,Z3594⟩,⟨⟨Z531,(R (R Z5234 u93 93) u127 127),Z531,Z531⟩,⟨(R u1 Z1666 1),(R Z5740 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6805,Z2611,Z2611⟩,Z3861⟩,⟨⟨(R u65 Z845 65),(R Z5382 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1860 116),(R Z5843 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2958 121),Z7244,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5062 u84 84),Z35,Z35⟩,⟨(R Z1124 u94 94),(R Z5508 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u74 Z2177 74),Z6284,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3439⟩,⟨⟨(R u71 Z318 71),(R Z5158 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5643 u117 117),Z1358,Z1358⟩,⟨Z2412,Z6608,Z2412,Z2412⟩,Z3665⟩,⟨⟨Z609,(R Z5276 u127 127),Z609,Z609⟩,⟨Z1738,Z5772,Z1738,Z1738⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6862,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4147 u84 84)⟩,⟨⟨Z897,(R (R Z5414 u117 117) u127 127),Z897,Z897⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5864 u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3030 57),Z7316,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5084 u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R (R Z5541 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,Z3501⟩,⟨⟨(R u7 Z343 7),(R Z5181 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),Z5670,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩,⟨Z2463,Z6725,Z2463,Z2463⟩,Z3737⟩,⟨⟨(R u74 Z685 74),(R Z5302 u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1761,(R Z5794 u109 109),Z1761,Z1761⟩,⟨Z2829,(R Z6933 u80 80),Z2829,Z2829⟩,Z4264⟩,⟨⟨Z942,Z5432,Z942,Z942⟩,⟨Z1969,Z5984,Z1969,Z1969⟩,⟨(R u126 Z3197 126),(R Z7419 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5102 u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R (R Z5574 u93 93) u120 120),Z1203,Z1203⟩,⟨(R u12 Z2260 12),Z6420,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3545⟩,⟨⟨(R u65 Z428 65),Z5203,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1578,(R (R Z5702 u117 117) u120 120),Z1578,Z1578⟩,⟨(R u121 Z2547 121),Z6775,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R u71 Z749 71),(R Z5349 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,(R Z5817 u109 109),Z1836,Z1836⟩,⟨Z2888,Z7179,Z2888,Z2888⟩,(R Z4383 u93 93)⟩,⟨⟨Z1038,Z5458,Z1038,Z1038⟩,⟨Z2052,Z6052,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7513,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5049,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5493 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,Z7804,Z3376,Z3376⟩⟩,⟨⟨Z292,(R Z5138 u84 84),Z292,Z292⟩,⟨(R Z1282 u93 93),(R Z5624 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6514,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3608⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5246 u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1695 65),(R Z5746 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6814,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R Z5389 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1864 116),(R Z5850 u120 120),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2962 121),Z7268,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5067 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5513 u93 93) u109 109),Z1129,Z1129⟩,⟨Z2196,(R Z6300 u80 80),Z2196,Z2196⟩,Z3446⟩,⟨⟨(R u71 Z325 71),(R (R Z5165 u84 84) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1368 92),(R (R Z5649 u117 117) u127 127),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2423,Z6660,Z2423,Z2423⟩,Z3677⟩,⟨⟨Z621,(R Z5282 u120 120),Z621,Z621⟩,⟨Z1744,(R Z5779 u117 117),Z1744,Z1744⟩,⟨(R (R Z2740 u54 54) u61 61),Z6878,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z910,(R Z5418 u93 93),Z910,Z910⟩,⟨Z1925,(R (R Z5869 u117 117) u120 120),Z1925,Z1925⟩,⟨(R u57 Z3034 57),(R Z7398 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5088 u84 84) u93 93),Z141,Z141⟩,⟨(R u71 Z1169 71),(R (R Z5555 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z6368,Z2245,Z2245⟩,Z3512⟩,⟨⟨(R u71 Z364 71),(R (R Z5188 u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,Z5678,Z1461,Z1461⟩,⟨(R Z2501 u128 128),(R Z6749 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3754⟩,⟨⟨(R u7 Z707 7),(R (R Z5311 u120 120) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1793 99),Z5800,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2837,(R Z6942 u80 80),Z2837,Z2837⟩,Z4296⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5436,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1976,Z6008,Z1976,Z1976⟩,⟨(R u126 Z3207 126),(R Z7440 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4918 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z5579 u93 93),Z1210,Z1210⟩,⟨Z2270,Z6436,Z2270,Z2270⟩,Z3563⟩,⟨⟨(R u74 Z483 74),(R Z5208 u93 93),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5707 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6784 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R u12 Z770 12),Z5356,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z5825 u109 109) u120 120),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u57 Z2941 57),(R Z7193 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z1047,Z5468,Z1047,Z1047⟩,⟨Z2071,Z6080,Z2071,Z2071⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7557,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5054 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R Z5499 u117 117),Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),Z6244,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z296,(R (R Z5144 u84 84) u117 117),Z296,Z296⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5631 u109 109) u127 127),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u126 Z2391 126),Z6530,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R u12 Z555 12),(R Z5257 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1712,Z5754,Z1712,Z1712⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6830,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z4069⟩,⟨⟨Z864,(R Z5400 u120 120),Z864,Z864⟩,⟨Z1879,(R Z5854 u120 120),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7283,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5071 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1139 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2220 99),(R Z6320 u80 80),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3469⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 Z1375 92),Z5653,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2434,Z6688,Z2434,Z2434⟩,Z3710⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5290 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1752,(R (R Z5783 u117 117) u120 120),Z1752,Z1752⟩,⟨(R u126 Z2815 126),Z6906,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4221 u109 109)⟩,⟨⟨(R Z914 u84 84),(R (R Z5423 u93 93) u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5956,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3058 121),(R Z7405 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5094 u84 84) u109 109),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1175 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2251 12),Z6388,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3522⟩,⟨⟨Z387,(R (R Z5192 u84 84) u127 127),Z387,Z387⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨(R (R Z2506 u80 80) u128 128),Z6755,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R Z5324 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z5808 u120 120),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2850,Z6967,Z2850,Z2850⟩,(R Z4312 u127 127)⟩,⟨⟨Z973,(R Z5440 u120 120),Z973,Z973⟩,⟨(R u7 Z1992 7),Z6016,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3220 64),(R Z7464 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4935⟩⟩,⟨⟨⟨Z247,(R Z5120 u84 84),Z247,Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5584 u93 93) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2276,Z6450,Z2276,Z2276⟩,Z3569⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z5218 u117 117),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1606,Z5720,Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6789 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u12 Z777 12),(R Z5362 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u99 Z1851 99),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7201 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4448⟩,⟨⟨(R Z1072 u117 117),Z5476,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6172,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3320,Z7584,Z3320,Z3320⟩,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5058 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R (R Z5503 u117 117) u120 120),Z1115,Z1115⟩,⟨(R u74 Z2166 74),Z6264,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3425⟩,⟨⟨(R u7 Z305 7),(R Z5151 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 (R u74 Z1317 74) 92),(R Z5637 u127 127),(R u92 (R u74 Z1317 74) 92),(R u92 (R u74 Z1317 74) 92)⟩,⟨Z2402,Z6584,Z2402,Z2402⟩,Z3635⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z5266,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨Z1729,(R Z5760 u127 127),Z1729,Z1729⟩,⟨(R u116 Z2700 116),Z6852,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4116⟩,⟨⟨Z882,Z5406,Z882,Z882⟩,⟨Z1894,(R Z5860 u120 120),Z1894,Z1894⟩,⟨(R u57 Z3020 57),(R Z7296 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5076 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2226 99),(R Z6336 u80 80),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3473⟩,⟨⟨(R u7 Z339 7),(R (R Z5175 u84 84) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1421 92),(R Z5662 u127 127),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2454,Z6717,Z2454,Z2454⟩,Z3719⟩,⟨⟨Z654,Z5298,Z654,Z654⟩,⟨Z1757,(R (R Z5787 u120 120) u127 127),Z1757,Z1757⟩,⟨Z2825,Z6913,Z2825,Z2825⟩,(R Z4243 u120 120)⟩,⟨⟨Z926,(R (R Z5427 u93 93) u117 117),Z926,Z926⟩,⟨Z1960,Z5974,Z1960,Z1960⟩,⟨Z3071,(R Z7410 u80 80),Z3071,Z3071⟩,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5098 u84 84) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1193,(R (R Z5568 u93 93) u117 117),Z1193,Z1193⟩,⟨(R u12 Z2255 12),Z6404,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3530⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5196,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1564,(R Z5692 u127 127),Z1564,Z1564⟩,⟨(R u57 Z2518 57),(R Z6764 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩,⟨⟨(R u71 Z742 71),(R (R Z5339 u93 93) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R (R Z5813 u117 117) u127 127),Z1818,Z1818⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6988,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,Z4319⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5450 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2041,Z6036,Z2041,Z2041⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7497,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,(R Z4958 u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z5126 u84 84) u127 127),Z267,Z267⟩,⟨(R u57 Z1239 57),(R Z5597 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,Z6472,Z2285,Z2285⟩,Z3575⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R Z5227 u93 93) u109 109),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u64 Z1626 64),Z5732,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u116 Z2598 116),Z6795,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3840⟩,⟨⟨(R u1 Z817 1),Z5375,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1856 116),(R (R Z5837 u109 109) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2952 121),Z7211,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4488⟩,⟨⟨Z1076,(R Z5480 u127 127),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6184,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3324,Z7627,Z3324,Z3324⟩,Z5010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26824 ok26824)
