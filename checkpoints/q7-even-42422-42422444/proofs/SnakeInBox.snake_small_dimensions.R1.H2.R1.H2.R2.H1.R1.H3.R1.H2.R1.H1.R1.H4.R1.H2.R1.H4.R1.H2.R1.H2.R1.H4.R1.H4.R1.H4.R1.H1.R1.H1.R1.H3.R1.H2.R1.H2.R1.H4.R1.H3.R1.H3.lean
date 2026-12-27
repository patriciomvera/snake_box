import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s32324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 9371783753541599313964) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 1103472078054785036) (lf 12685107373) (lf 12685107373)) (node (lf 7047258149) (lf 7674593220167616217120) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188989885118226438) (lf 9060614155) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12282355879) (lf 98963563380788) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545760) (lf 1103512762401538096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826438291503) (lf 1071984267011932264) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940557) (lf 6711476235) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 1144016568389795898) (lf 1433647) (lf 1433647)) (node (lf 14832722117) (lf 7231916385199915925512) (lf 14832722117) (lf 14832722117)) (lf 140753864720572)) (node (node (lf 1319049) (lf 819740902141902876) (lf 1319049) (lf 1319049)) (node (lf 103915996995733) (lf 119854284357716) (lf 103915996995733) (lf 103915996995733)) (node (lf 14967005383) (lf 828747003763834900) (lf 14967005383) (lf 14967005383)) (lf 3375389))) (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 981879283209945132) (lf 10805829789) (lf 10805829789)) (node (lf 69823216672815) (lf 1103496267847827476) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777063) (lf 828753601907441700) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652990688889487364) (lf 94567328809004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879620745) (lf 1035926877858742324) (lf 11879620745) (lf 11879620745)) (node (lf 15235375299) (lf 1103503967784779846) (lf 15235375299) (lf 15235375299)) (lf 62129856913457)) (node (node (lf 14161191059) (lf 119856096378970) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 1144016568390123578) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 8560181037701221892104) (lf 5302214727) (lf 5302214727)) (lf 1153061708313116862)) (node (node (lf 102815008776339) (lf 85767544700956) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091763) (lf 119853479100506) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410684874907) (lf 7305604289999667413014) (lf 120410684874907) (lf 120410684874907)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 6863008549512073887796) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866551) (lf 1103489671583268896) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908841) (lf 891813892429758502) (lf 1908841) (lf 1908841))) (node (node (lf 647199) (lf 98962757812231) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 100062269603894) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007486173379) (lf 5682263782215928414216) (lf 127007486173379) (lf 127007486173379)) (lf 2007219)) (node (node (lf 10182981059645083369476) (lf 126453166243942) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751783085) (lf 105561170116672) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 7453151215494289850380) (lf 1712209) (lf 1712209)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 981870488727535644) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288719541) (lf 8053981280) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451359) (lf 7305793441184017317910) (lf 69825364451359) (lf 69825364451359)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 9371783757939645825076) (lf 11611185315) (lf 11611185315)) (node (lf 175926222913568) (lf 1103489671985922086) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040681643) (lf 7674737340853250474026) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 102261292744711) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 100063075139638) (lf 3020251173) (lf 3020251173)) (node (lf 12101532530700077006856) (lf 8559964864919107715080) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 17114783975)) (node (node (lf 12282224791) (lf 7084360458003596869660) (lf 12282224791) (lf 12282224791)) (node (lf 12550840499) (lf 119854284357704) (lf 12550840499) (lf 12550840499)) (node (lf 1794259) (lf 828752500785184780) (lf 1794259) (lf 1794259)) (lf 3260687)) (node (node (lf 1302559) (lf 810742496564248620) (lf 1302559) (lf 1302559)) (node (lf 11584834533905444192282) (lf 1103466580228128776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556703776) (lf 828755800259641370) (lf 193520556703776) (lf 193520556703776)) (lf 3408193)))) (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 864785693166534700) (lf 14966841503) (lf 14966841503)) (node (lf 12953559197) (lf 1103490769752735756) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 7674638256163890004000) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 981870486713761803) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 981883681524891700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 134704134553680) (lf 1597507) (lf 1597507)) (node (lf 110621361578709332299202606) (lf 7453376422963449479230) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 7516782603) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 102262635135034) (lf 7449485359) (lf 7449485359)) (node (lf 14832771213) (lf 891813890416492552) (lf 14832771213) (lf 14832771213)) (lf 1720444884563640382)) (node (node (lf 1269787) (lf 8043618171436002656284) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 7516979284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577716375) (lf 828750302298767380) (lf 16577716375) (lf 16577716375)) (lf 3522845))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 94564711661612) (lf 12953329821) (lf 12953329821)) (node (lf 96114251522628260181950494) (lf 1103473178237517846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143526567) (lf 8560081973902582349860) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10537279629) (lf 94567328907308) (lf 10537279629) (lf 10537279629)) (node (lf 15637717129) (lf 1144013269855305780) (lf 15637717129) (lf 15637717129)) (node (lf 55531042054213) (lf 1103512764146368586) (lf 55531042054213) (lf 55531042054213)) (lf 7583965233)) (node (node (lf 12013756563) (lf 9328951392) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 105560633049152) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 8781587002582412951560) (lf 7449731143) (lf 7449731143)) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 85769960620060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107859607) (lf 119854821310554) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 7674566193072293806102) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 819754094939258932) (lf 15235080355) (lf 15235080355)) (node (lf 140200551833759) (lf 1103478676735262756) (lf 140200551833759) (lf 140200551833759)) (node (lf 66528037642343) (lf 1044936279760633894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 98963563118603) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 981884780365381686) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 7674512142180183867400) (lf 44535120453701) (lf 44535120453701)) (lf 1859795)) (node (node (lf 10537312389) (lf 8053981195) (lf 10537312389) (lf 10537312389)) (node (lf 106114751766673) (lf 1144019866924908608) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 8781316788803793485836) (lf 62128917192777) (lf 62128917192777)) (lf 3227913)) (node (node (lf 103914654638235) (lf 85769960816668) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526455) (lf 126451891093604) (lf 12953526455) (lf 12953526455)) (node (lf 14967070927) (lf 8560181045397803286550) (lf 14967070927) (lf 14967070927)) (lf 3424567))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 864790092018352180) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389105) (lf 1103509463195516966) (lf 106115691389105) (lf 106115691389105)) (node (lf 15973564586) (lf 7674737344151785357360) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731789) (lf 102263910432826) (lf 2214731789) (lf 2214731789)) (node (lf 3020201997) (lf 9371981917422762115126) (lf 3020201997) (lf 3020201997)) (node (lf 12175256455500754599946) (lf 7305604282303086018568) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781943)) (node (node (lf 1237141) (lf 810733701276532764) (lf 1237141) (lf 1237141)) (node (lf 12282388643) (lf 7516979272) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7305676342096147333132) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 6375612447) (lf 9371756731943835041836) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 1103478674856214536) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913024067) (lf 1044936278955327514) (lf 6913024067) (lf 6913024067)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 53330676293663) (lf 9371810775139363586092) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 1103512759985618956) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7305766425083811184672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 85771235917852) (lf 614411) (lf 614411)) (node (lf 15637733541) (lf 98962758172724) (lf 15637733541) (lf 15637733541)) (node (lf 5570617411) (lf 1103489673596534846) (lf 5570617411) (lf 5570617411)) (node (lf 17114718415) (lf 7674737355146901635140) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 6443139083) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 981886981401952314) (lf 4228243495) (lf 4228243495)) (node (lf 120960239353996) (lf 7305766411889671651336) (lf 120960239353996) (lf 120960239353996)) (lf 141304358887615)) (node (node (lf 85231410240267290920763402) (lf 9371783744745506291740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 7517012052) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 828753600833699860) (lf 52232909840411) (lf 52232909840411)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 94566053871660) (lf 1335331) (lf 1335331)) (node (lf 140200686117051) (lf 1103496267982045206) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143297191) (lf 8560226089090658467876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11610988677) (lf 94567329038380) (lf 11610988677) (lf 11610988677)) (node (lf 15637880969) (lf 837769593765707830) (lf 15637880969) (lf 15637880969)) (node (lf 1630279) (lf 1103512766159634536) (lf 1630279) (lf 1630279)) (lf 974899)) (node (node (lf 29139004465171) (lf 126453166162020) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446957) (lf 105560633147456) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 6051198665889813790732) (lf 14966989007) (lf 14966989007)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 85768618541084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322663) (lf 1144034160576168026) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810589) (lf 828753600967917590) (lf 1810589) (lf 1810589)) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 7084387492795500675124) (lf 1351717) (lf 1351717)) (node (lf 9371810785588751483038) (lf 1103490771363348516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129454227529) (lf 7453376409769309945894) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302667) (lf 837769590141796363) (lf 1302667) (lf 1302667)) (node (lf 12550791339) (lf 100063611879478) (lf 12550791339) (lf 12550791339)) (node (lf 44535120453641) (lf 6124994647185017716744) (lf 44535120453641) (lf 44535120453641)) (lf 2007221)) (node (node (lf 810733704834072708) (lf 6715389547731715719196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 119852807913544) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078771728) (lf 7010456379322219577356) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3178765)) (node (node (lf 88521223348365) (lf 85769960849436) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515701) (lf 139646433427556) (lf 1515701) (lf 1515701)) (node (lf 140202699612319) (lf 828750302701420570) (lf 140202699612319) (lf 140202699612319)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 98962489540660) (lf 30239724199971) (lf 30239724199971)) (node (lf 141300197744817) (lf 1103509463463952426) (lf 141300197744817) (lf 141300197744817)) (node (lf 925741) (lf 909834889216999492) (lf 925741) (lf 925741))) (node (node (lf 3288473609) (lf 105562176880704) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059277) (lf 864793387868880954) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663171) (lf 7674566185375712411656) (lf 1663171) (lf 1663171)) (lf 25233924214)) (node (node (lf 12416376969) (lf 810733702887145500) (lf 12416376969) (lf 12416376969)) (node (lf 6863008549520194945170) (lf 139646433263688) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 891813890684928012) (lf 186922681532436) (lf 186922681532436)) (lf 3277079)) (node (node (lf 4228112407) (lf 819749697698054188) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 1103490769484300296) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 7674737332057157451802) (lf 15504007331) (lf 15504007331)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 94564711563308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 134702523645972) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777123) (lf 7674737335355692335136) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 837764092583575563) (lf 1663115) (lf 1663115)) (node (lf 12416508041) (lf 1035926877187637300) (lf 12416508041) (lf 12416508041)) (node (lf 15235326147) (lf 1103503967650562116) (lf 15235326147) (lf 15235326147)) (node (lf 1144045712428351662) (lf 8560199086184591867974) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812127763) (lf 9060614228) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 102262098395194) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 7674728314962298044424) (lf 5436465227) (lf 5436465227)) (lf 140203773386943)) (node (node (lf 120407194837147) (lf 8486367050803601473564) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578662) (lf 126451891093588) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 7674728321559367811092) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 9371981911925203976236) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117039) (lf 1103472079396962336) (lf 140200686117039) (lf 140200686117039)) (node (lf 8781695141208057757862) (lf 828759099599880230) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 837768490630152203) (lf 385041) (lf 385041)) (node (lf 1044936279761125512) (lf 864791190724673590) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736542807803314182) (lf 5903588682303826657288) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1666396739890462770)) (node (node (lf 46732801187861) (lf 9329115236) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 981890279399964736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 828743704692031500) (lf 16040714443) (lf 16040714443)) (lf 3326211)) (node (node (lf 15944730714125) (lf 1144000075715477532) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 8053882976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034719) (lf 7305703369191469744150) (lf 53332690034719) (lf 53332690034719)) (lf 3260721))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 837768493448773684) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738356162593) (lf 1103509463061299236) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282196226605860044872) (lf 7305703380186586021930) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1433735) (lf 100063074762763) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 100062269800502) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 7305586267904576503816) (lf 57729259970569) (lf 57729259970569)) (lf 8121147447)) (node (node (lf 1252030384766599174) (lf 774704905331245084) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3959873587) (lf 8053751880) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 7010483400919983849484) (lf 6107603027) (lf 6107603027)) (lf 3326221)) (node (node (lf 8117414157133615939732) (lf 1144000075715706908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 32439015923739) (lf 139646433427568) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 828752501724708890) (lf 53332689952801) (lf 53332689952801)) (lf 3277119))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 1144013269854912564) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197695665) (lf 1103490772168654896) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856897103) (lf 999907981276201030) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436219409) (lf 5637734411) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 864793391090106426) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698504387) (lf 7674593206973476683784) (lf 14698504387) (lf 14698504387)) (lf 2105533)) (node (node (lf 1319061) (lf 819740899725983772) (lf 1319061) (lf 1319061)) (node (lf 169328347856916) (lf 139646433361992) (lf 169328347856916) (lf 169328347856916)) (node (lf 2023647) (lf 7305766414088694906892) (lf 2023647) (lf 2023647)) (lf 3195163)) (node (node (lf 10805829783) (lf 8043618180232095678508) (lf 10805829783) (lf 10805829783)) (node (lf 846779546229620890) (lf 1103509461182251016) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 57731139264549) (lf 7674584212968361459744) (lf 57731139264549) (lf 57731139264549)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 864785691287486508) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 1103473177566429196) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 828755800662294560) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731907717) (lf 774704900767711243) (lf 9731907717) (lf 9731907717)) (node (lf 15503581351) (lf 98964100251700) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 134702926594110) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13503584177088541540398) (lf 7305793463174249873470) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10805715081) (lf 9328951368) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 102261024522298) (lf 3288719403) (lf 3288719403)) (node (lf 13624713357) (lf 7305703361494888349704) (lf 13624713357) (lf 13624713357)) (lf 2089087)) (node (node (lf 1515681) (lf 9371765730346996776988) (lf 1515681) (lf 1515681)) (node (lf 99517816152213) (lf 119854821228628) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161600663) (lf 7010456383720266088468) (lf 14161600663) (lf 14161600663)) (lf 3391773))) (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 981879283478380588) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823216672799) (lf 1103509461987557396) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805324288199) (lf 7305658340891777351716) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887652997286160605194) (lf 981879282806915083) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15637815461) (lf 1035926878395613236) (lf 15637815461) (lf 15637815461)) (node (lf 8338874188302428700867) (lf 1103509465343000646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856716849)) (node (node (lf 10403111059) (lf 119855828041818) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 1144016568390189114) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 8781541966586139164680) (lf 6375989323) (lf 6375989323)) (lf 1148553160883421374)) (node (node (lf 120407194820755) (lf 85768350007324) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957927) (lf 119854284406874) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867210) (lf 7674539171474529533974) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 7084369478396991160372) (lf 15235063971) (lf 15235063971)) (node (lf 140200551866543) (lf 1103496268653133856) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 909828290939273254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647215) (lf 98962757812235) (lf 647215) (lf 647215)) (node (lf 10994466657705893576714) (lf 100063074910262) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503777987) (lf 5903624711100845686792) (lf 15503777987) (lf 15503777987)) (lf 2023651)) (node (node (lf 10537312403) (lf 126453166309478) (lf 10537312403) (lf 10537312403)) (node (lf 12953460911) (lf 1035933474257403968) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412361) (lf 7674512144379207122956) (lf 53331750412361) (lf 53331750412361)) (lf 3383707)) (node (node (lf 1279039888305586188) (lf 9371927859933582409756) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416639157) (lf 139646433362016) (lf 12416639157) (lf 12416639157)) (node (lf 12913153249393756454942) (lf 7674728322658879438870) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056227) (lf 864790090139303988) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421881) (lf 1103490771497566246) (lf 106115691421881) (lf 106115691421881)) (node (lf 15235375275) (lf 8560181056392919564330) (lf 15235375275) (lf 15235375275))) (node (node (lf 7600842271574581133446) (lf 102261292744715) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 100063612010550) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 5903651732698609958920) (lf 1663051) (lf 1663051)) (lf 2089207)) (node (node (lf 1302679) (lf 810733699665920028) (lf 1302679) (lf 1302679)) (node (lf 12148170915) (lf 119854821228616) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 828753600296828940) (lf 1728707) (lf 1728707)) (lf 3293455)) (node (node (lf 2214846491) (lf 8043591158634331406380) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 1103469878763061256) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 828759098794573850) (lf 1859683) (lf 1859683)) (lf 3440961)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 8191210140627843104918) (lf 8486367059599694495788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 1103496267310956556) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616135) (lf 855785095008075808) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 106507) (lf 85770967449628) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 981883682330198068) (lf 11879637157) (lf 11879637157)) (node (lf 4765294659) (lf 134705074077790) (lf 4765294659) (lf 4765294659)) (node (lf 17114718439) (lf 7674737351848366751806) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 9329049672) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 1144016568389894202) (lf 3154468903) (lf 3154468903)) (node (lf 14832672909) (lf 936849886690279432) (lf 14832672909) (lf 14832672909)) (lf 1720444884563509310)) (node (node (lf 32437673631771) (lf 837755299309240348) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 8053850196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568218308758) (lf 7010483405318030360596) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 94565516967980) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405495) (lf 1103478675795738646) (lf 106115691405495) (lf 106115691405495)) (node (lf 127008828350631) (lf 1044936279626416164) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11611021453) (lf 94564711235595) (lf 11611021453) (lf 11611021453)) (node (lf 12416589961) (lf 837769591081353270) (lf 12416589961) (lf 12416589961)) (node (lf 11953868501719538221060) (lf 1103509466014089296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 62129454063665)) (node (node (lf 14161240211) (lf 9060614240) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 105561169920064) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 5534689831825006821388) (lf 7449862223) (lf 7449862223)) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 1144000075715379228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669479) (lf 1144034160576069722) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 7305649325995941199894) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 819754095744565300) (lf 12013887651) (lf 12013887651)) (node (lf 7084410014100092207262) (lf 134702523777060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 62129454243913) (lf 1071957877524906022) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302673) (lf 98965375549492) (lf 1302673) (lf 1302673)) (node (lf 11611234467) (lf 100062001266742) (lf 11611234467) (lf 11611234467)) (node (lf 57729259987013) (lf 5682272789415183171592) (lf 57729259987013) (lf 57729259987013)) (lf 1859763)) (node (node (lf 12147990677) (lf 9329115248) (lf 12147990677) (lf 12147990677)) (node (lf 12953460881) (lf 105561170247744) (lf 12953460881) (lf 12953460881)) (node (lf 53331750363153) (lf 7305586270103599759372) (lf 53331750363153) (lf 53331750363153)) (lf 3260681)) (node (node (lf 121506572230805) (lf 1144000075715575836) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515703) (lf 1144040757645852772) (lf 1515703) (lf 1515703)) (node (lf 17114587355) (lf 7674755344256643710998) (lf 17114587355) (lf 17114587355)) (lf 3522871))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 864790092555223092) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389089) (lf 1103512761730449446) (lf 106115691389089) (lf 106115691389089)) (node (lf 15168258218) (lf 1044939579503476798) (lf 15168258218) (lf 15168258218))) (node (node (lf 3288473613) (lf 105562176749632) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 100063612108854) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 7674539163777948139528) (lf 14698537163) (lf 14698537163)) (lf 2023607)) (node (node (lf 10805764233) (lf 810733701544968220) (lf 10805764233) (lf 10805764233)) (node (lf 12282388627) (lf 126450683117640) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647172) (lf 8560054939110678544396) (lf 186922681647172) (lf 186922681647172)) (lf 3162391)) (node (node (lf 2080595991) (lf 6863008545114027376684) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 134702523547656) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913024035) (lf 7305793443383040573466) (lf 6913024035) (lf 6913024035)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 35736342732817) (lf 94563637723180) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356244535) (lf 1103464382010146836) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 7305793446681575456800) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 85771236016156) (lf 1155211) (lf 1155211)) (node (lf 12416589991) (lf 98963563479092) (lf 12416589991) (lf 12416589991)) (node (lf 13356277955) (lf 1103509464806129726) (lf 13356277955) (lf 13356277955)) (node (lf 17114718383) (lf 8191246189211708604484) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 6711574535) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 102261293056058) (lf 7449468967) (lf 7449468967)) (node (lf 120959836651660) (lf 7674701293364533772296) (lf 120959836651660) (lf 120959836651660)) (lf 141304358756543)) (node (node (lf 85232590831888008332066826) (lf 864776895194464284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 8053882964) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 936849887495585812) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1144008871808630828) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372719) (lf 1103509462121775126) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805189808295) (lf 8560289139485441769508) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11611119757) (lf 94567329103916) (lf 11611119757) (lf 11611119757)) (node (lf 828759099600830600) (lf 837769594302578742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56629748359235) (lf 5460866824533992112136) (lf 56629748359235) (lf 56629748359235)) (lf 811091)) (node (node (lf 46732801122323) (lf 7517011979) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446929) (lf 105561170018368) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040730831) (lf 6124985642184786214924) (lf 16040730831) (lf 16040730831)) (lf 3260675)) (node (node (lf 1286173) (lf 1035913683047972892) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 1144034160576233562) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 7305658333195195957270) (lf 1826911) (lf 1826911)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 837768492375031860) (lf 29140078338083) (lf 29140078338083)) (node (lf 9371810785588483047582) (lf 1103492970386636836) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66527500738633) (lf 7674737338654227218470) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 100064618610742) (lf 1433739) (lf 1433739)) (node (lf 12550758563) (lf 1144014369366638646) (lf 12550758563) (lf 12550758563)) (node (lf 57729259986953) (lf 6272568599774962565128) (lf 57729259986953) (lf 57729259986953)) (lf 2023543)) (node (node (lf 1237015) (lf 7084324429206577840156) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 6443139144) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 7231817308207136849932) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195149)) (node (node (lf 103914654638221) (lf 1144000075715608604) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581241) (lf 126451891175526) (lf 1581241) (lf 1581241)) (node (lf 17114587343) (lf 7010483408616565243930) (lf 17114587343) (lf 17114587343)) (lf 3506491))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 98962757976116) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744801) (lf 134702523875376) (lf 141300197744801) (lf 141300197744801)) (node (lf 827437) (lf 936856486981271620) (lf 827437) (lf 827437))) (node (node (lf 5435957257) (lf 105560632983563) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 864793388674187322) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794251) (lf 828753600028393480) (lf 1794251) (lf 1794251)) (lf 25233924200)) (node (node (lf 1237129) (lf 9371756723147742019612) (lf 1237129) (lf 1237129)) (node (lf 1482805) (lf 126451354222664) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 909828289194442764) (lf 1827027) (lf 1827027)) (lf 3293463)) (node (node (lf 6375596055) (lf 9371765739143089799212) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 1103492968507588616) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859779) (lf 8560181047596826542106) (lf 1859779) (lf 1859779)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 1035922479140995116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356211759) (lf 1103486372243030036) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108608643271) (lf 8560181050895361425440) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 837764098019508268) (lf 1155085) (lf 1155085)) (node (lf 15637880999) (lf 98963563511860) (lf 15637880999) (lf 15637880999)) (node (lf 13624729795) (lf 1103509465208782916) (lf 13624729795) (lf 13624729795)) (node (lf 7584211049) (lf 8560226107782356140102) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 139646433132551) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 102262635266106) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 8560172030501967134728) (lf 5436465223) (lf 5436465223)) (lf 1153061708850118878)) (node (node (lf 102814874558611) (lf 864776897878818844) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437512784544503578646) (lf 8053981268) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 8560172037099036901396) (lf 122610379350171) (lf 122610379350171)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 94566053969964) (lf 3422871587) (lf 3422871587)) (node (lf 140200686117023) (lf 1103473178908606496) (lf 140200686117023) (lf 140200686117023)) (node (lf 9076843046387410583718) (lf 7305703377987562766374) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 98961684070411) (lf 647185) (lf 647185)) (node (lf 1044936280432230536) (lf 864791191529979958) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736546106405347334) (lf 7231754255613330292744) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2023669)) (node (node (lf 46732801122309) (lf 139646433263623) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333678096) (lf 981890279936835648) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972615) (lf 7010429357724455305228) (lf 14966972615) (lf 14966972615)) (lf 3350935)) (node (node (lf 18143888187405) (lf 981870487116922908) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 139646433263712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 7674638250666331865110) (lf 69825498701903) (lf 69825498701903)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 8486340042399976734772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028272) (lf 1103512761596231716) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908966) (lf 999900283755282474) (lf 1908966) (lf 1908966))) (node (node (lf 1695879) (lf 102260219002891) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 100063075106870) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 7453160220494521352200) (lf 57729796874249) (lf 57729796874249)) (lf 8523800679)) (node (node (lf 1252030385236402182) (lf 9371720694350722990108) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 3959840803) (lf 139646433132616) (lf 3959840803) (lf 3959840803)) (node (lf 5704933443) (lf 7231844329804901122060) (lf 5704933443) (lf 5704933443)) (lf 3162383)) (node (node (lf 8117414157133615939724) (lf 1144000075715772444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814629418) (lf 1103458883646619656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556818512) (lf 8560027925209495666714) (lf 193520556818512) (lf 193520556818512)) (lf 3309887))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 981883680853753908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197630113) (lf 1103496269726875696) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826572574799) (lf 1044943977549987910) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731940489) (lf 119852807815179) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580123788) (lf 102261292859450) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027415749) (lf 7231889363602151653384) (lf 14027415749) (lf 14027415749)) (lf 2007261)) (node (node (lf 12416360585) (lf 819740900531290140) (lf 12416360585) (lf 12416360585)) (node (lf 1387137825643986964) (lf 139646433427528) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826967) (lf 7674737324360576057356) (lf 1826967) (lf 1826967)) (lf 3244315)) (node (node (lf 12819112095) (lf 837764095133827116) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 1103512759717183496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806341) (lf 8560027928508030550048) (lf 6778806341) (lf 6778806341)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 864785692092792876) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 134702523580428) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 7305676353091263610912) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122437) (lf 837755296490422283) (lf 1122437) (lf 1122437)) (node (lf 15503646887) (lf 1144013269855010868) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933327044768) (lf 134703329247300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13503521126143398363182) (lf 7674728344649111994430) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 7516782599) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 102261292957754) (lf 3288719399) (lf 3288719399)) (node (lf 14832722061) (lf 7674638242969750470664) (lf 14832722061) (lf 14832722061)) (lf 69826438225983)) (node (node (lf 1515657) (lf 7084387479601361141788) (lf 1515657) (lf 1515657)) (node (lf 103915996881045) (lf 1144034160575987796) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577716423) (lf 7231817312605183361044) (lf 16577716423) (lf 16577716423)) (lf 3440925))) (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 12953329823) (lf 981879284283686956) (lf 12953329823) (lf 12953329823)) (node (lf 96111964126363120197550110) (lf 1103469879702585366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608413863) (lf 828755800930730020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731940485) (lf 981879286095626284) (lf 9731940485) (lf 9731940485)) (node (lf 12416491657) (lf 98964100481076) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 1103512763877933126) (lf 1613893) (lf 1613893)) (lf 7584161873)) (node (node (lf 12013723795) (lf 119856096477274) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 105559827742784) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8191291192222633558024) (lf 7449731147) (lf 7449731147)) (lf 17249067201)) (node (node (lf 120409073901723) (lf 85768618442780) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 119854821277786) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867162) (lf 828750302432985110) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 819754093865517108) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866527) (lf 1103509462792863776) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 936849888703545382) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 98965375451188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994520702000933650442) (lf 100063611781174) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503843527) (lf 7231790284410349322248) (lf 15503843527) (lf 15503843527)) (lf 2023635)) (node (node (lf 12147925139) (lf 8053981191) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 105560633278528) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 8191020978444014092300) (lf 62127843434569) (lf 62127843434569)) (lf 3178761)) (node (node (lf 88521223397525) (lf 85768618639388) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416639157) (lf 139646433427552) (lf 12416639157) (lf 12416639157)) (node (lf 12913288357932668928030) (lf 7453376400973216923670) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 8043645206227906461748) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 1103496269055787046) (lf 106115691421873) (lf 106115691421873)) (node (lf 15973761226) (lf 1044936280431722544) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187857) (lf 102262098051079) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 1144014369366769718) (lf 3288703013) (lf 3288703013)) (node (lf 1486230763019452426) (lf 828747002958528520) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 17114783927)) (node (node (lf 1499287) (lf 810733700471226396) (lf 1499287) (lf 1499287)) (node (lf 12148170899) (lf 1144034160575987784) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 7305658327697637818380) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 2214846487) (lf 810742497637990444) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 1103472077786349576) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 7305703371390492999706) (lf 6913040483) (lf 6913040483)) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 864785693971841068) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 1103503963892465676) (lf 12685058205) (lf 12685058205)) (node (lf 61029942616103) (lf 891813892027105312) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 221195) (lf 85768618082311) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 981883682867068980) (lf 12416508069) (lf 12416508069)) (node (lf 5033730115) (lf 134705745166440) (lf 5033730115) (lf 5033730115)) (node (lf 16040911055) (lf 8560181067388035842110) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 119852807913483) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 981886980059775034) (lf 4228243499) (lf 4228243499)) (node (lf 120960239354052) (lf 1044936277747367944) (lf 120960239354052) (lf 120960239354052)) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 837755300114546716) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 139646433230932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 7231844334202947633172) (lf 1794139) (lf 1794139)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 1144008871808598060) (lf 12953329809) (lf 12953329809)) (node (lf 106115691405487) (lf 134702523662358) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726941383) (lf 7674737337554715590692) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 94565516541959) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637881009) (lf 837769591886659638) (lf 15637881009) (lf 15637881009)) (node (lf 11953940559313576148996) (lf 1103512764549021776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 974947)) (node (node (lf 7748434236364146507923) (lf 9060679776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1144019866924679232) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 5682263784414951669772) (lf 14027448523) (lf 14027448523)) (lf 3195139)) (node (node (lf 8043618172539944263818) (lf 981870486714220572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642841255) (lf 1035947768579670106) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810651) (lf 7674584207470803320854) (lf 1810651) (lf 1810651)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 819754096281436212) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588751548590) (lf 1103486373316771876) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 66527500755017) (lf 7305766428382346068006) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 1144013269854748679) (lf 1433745) (lf 1433745)) (node (lf 12550774955) (lf 100062269702198) (lf 12550774955) (lf 12550774955)) (node (lf 40136939708425) (lf 5903633718300100444168) (lf 40136939708425) (lf 40136939708425)) (lf 1728691)) (node (node (lf 12147925125) (lf 139647037456496) (lf 12147925125) (lf 12147925125)) (node (lf 864788446912544912) (lf 1144019866925006912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 7674521151578461880332) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293449)) (node (node (lf 103914386186381) (lf 1035913683048103964) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 8053981284) (lf 12953526453) (lf 12953526453)) (node (lf 14967070879) (lf 8191291199919214952470) (lf 14967070879) (lf 14967070879)) (lf 3359035))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 810742502000967812) (lf 9371810779537410097204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197744825) (lf 134702523826218) (lf 141300197744825) (lf 141300197744825)) (node (lf 130857051963562) (lf 1071961177267748926) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 105559827677191) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 1144014369366868022) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 7231844327605877866504) (lf 1695947) (lf 1695947)) (lf 206716307161192)) (node (node (lf 12416458903) (lf 8486313007608072929308) (lf 12416458903) (lf 12416458903)) (node (lf 12550824099) (lf 7517012040) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647124) (lf 828759097855049740) (lf 186922681647124) (lf 186922681647124)) (lf 3211543)) (node (node (lf 4228112411) (lf 7084369473998944649260) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 1103486371437723656) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 8560172040397571784730) (lf 1892579) (lf 1892579)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 94564711465004) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244527) (lf 1103473178103300116) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798886) (lf 7674728328156437577760) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 810742494416699403) (lf 1269899) (lf 1269899)) (node (lf 11879637129) (lf 98964100350004) (lf 11879637129) (lf 11879637129)) (node (lf 13624713411) (lf 1103490773510832196) (lf 13624713411) (lf 13624713411)) (node (lf 140203773452495) (lf 8560181070686570725444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812111379) (lf 6711574539) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 102262098362426) (lf 7449600047) (lf 7449600047)) (node (lf 120960239304844) (lf 8560145008904202862600) (lf 120960239304844) (lf 120960239304844)) (lf 140204310388959)) (node (node (lf 85232590957989897410068490) (lf 8043645193033766928412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 139646433263700) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 999900282278887444) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1035922479812231212) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372703) (lf 134702523695130) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266394310) (lf 8781695104366632828964) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 1144008871808172039) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936280432230564) (lf 864791188845625398) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027628456416746422278) (lf 5534653800828964536328) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 811059)) (node (node (lf 29139004465157) (lf 9329049700) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 1144019866924777536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 6272559594774731063308) (lf 13893198023) (lf 13893198023)) (lf 3293443)) (node (node (lf 18143888236565) (lf 85769423847452) (lf 18143888236565) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 126450683117664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034767) (lf 7674593214670058078230) (lf 53332690034767) (lf 53332690034767)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 8043618184630142189620) (lf 55528894275619) (lf 55528894275619)) (node (lf 9371806279240076607646) (lf 1103496268921569316) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66528037642313) (lf 8560181054193896308774) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695883) (lf 100062269456395) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 981884781036519478) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 6493929528659879837704) (lf 57729796874309) (lf 57729796874309)) (lf 8523817079)) (node (node (lf 10256632915856606773254) (lf 774704904257503260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187619) (lf 6711574600) (lf 3557187619) (lf 3557187619)) (node (lf 14027440272) (lf 7305604284502109274124) (lf 14027440272) (lf 14027440272)) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 1035913683719208988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1531963) (lf 1144040757645934694) (lf 1531963) (lf 1531963)) (node (lf 17114587295) (lf 7231844337501482516506) (lf 17114587295) (lf 17114587295)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 98963563282484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557171377) (lf 1103486374122078256) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 1044942878038360132) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 1144019866924613643) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 864793389747929146) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 7231871349203642138632) (lf 13893198019) (lf 13893198019)) (lf 2105589)) (node (node (lf 1515671) (lf 6863008536317934354460) (lf 1515671) (lf 1515671)) (node (lf 29140480991253) (lf 126451891093576) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 936849886958714892) (lf 1728711) (lf 1728711)) (lf 3326231)) (node (node (lf 6375858207) (lf 7084387488397454164012) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221082) (lf 1103496267042521096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859747) (lf 828752502127362080) (lf 1859747) (lf 1859747)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 87046201075363972919820304) (lf 94565516869676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956087) (lf 1103489670777962516) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726957799) (lf 7674755349754201849888) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 94563637493767) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637733513) (lf 98964100382772) (lf 15637733513) (lf 15637733513)) (node (lf 14161600707) (lf 1103512763743715396) (lf 14161600707) (lf 14161600707)) (lf 7584210993)) (node (node (lf 10403094675) (lf 139646433132555) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1144016568390025274) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 7674737322161552801800) (lf 6376005711) (lf 6376005711)) (lf 1153061708850118846)) (node (node (lf 120407060603027) (lf 864776898415689756) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512780695877238806) (lf 139646433362004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 7674737328758622568468) (lf 121510733373595) (lf 121510733373595)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1144008871808729132) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 1103478676466827296) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266164902) (lf 855785095410728998) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253963) (lf 981883680853491723) (lf 253963) (lf 253963)) (node (lf 1044936280432214152) (lf 864791192066850870) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736546106338197510) (lf 7305541231908302716936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007267)) (node (node (lf 10182836931262867980292) (lf 139646433263627) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124835161333661712) (lf 105559827939392) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714439) (lf 7231790286609372577804) (lf 16040714439) (lf 16040714439)) (lf 3449251)) (node (node (lf 1279039888305635348) (lf 981870487385358364) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076653869361651826838) (lf 126451354222688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 891813891356016662) (lf 69825498701855) (lf 69825498701855)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 837768494254080052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028256) (lf 1103478676869480486) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040878283) (lf 1044936280029069354) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433759) (lf 981886979388424203) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 100063611977782) (lf 3288703019) (lf 3288703019)) (node (lf 12101532530700077023300) (lf 7674521149379438624776) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 8523800631)) (node (node (lf 12282159251) (lf 6715425576528734748700) (lf 12282159251) (lf 12282159251)) (node (lf 3959840787) (lf 119853479051336) (lf 3959840787) (lf 3959840787)) (node (lf 5704933395) (lf 7305631306099873546252) (lf 5704933395) (lf 5704933395)) (lf 3211535)) (node (node (lf 8117414155484147122316) (lf 6715425585324827770924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814629402) (lf 1103463281693196296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818464) (lf 828753601236353050) (lf 193520556818464) (lf 193520556818464)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 105562176487435) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 98962489638964) (lf 12282290339) (lf 12282290339)) (node (lf 7121298999747529801888) (lf 1103503966308384816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826572574767) (lf 1044946176573243466) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715085) (lf 6711476231) (lf 10805715085) (lf 10805715085)) (node (lf 846771849111306380) (lf 102262098165818) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832771275) (lf 7305676339897124077576) (lf 14832771275) (lf 14832771275)) (lf 2007229)) (node (node (lf 1220745) (lf 819740900799725596) (lf 1220745) (lf 1220745)) (node (lf 169328347742228) (lf 119853210615892) (lf 169328347742228) (lf 169328347742228)) (node (lf 2023623) (lf 8560181039900245147660) (lf 2023623) (lf 2023623)) (lf 3277083)) (node (node (lf 14966595743) (lf 837764095402262572) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 1103463281961631756) (lf 12953559227) (lf 12953559227)) (node (lf 6778806309) (lf 828753601639006240) (lf 6778806309) (lf 6778806309)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 864785692898099244) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 1103486371706159116) (lf 12953559213) (lf 12953559213)) (node (lf 13134550210374361710628) (lf 7305703374689027883040) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187977) (lf 981870486713761799) (lf 1187977) (lf 1187977)) (node (lf 127005875364007) (lf 981883681256456244) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445602263833815416992) (lf 134703463465030) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13503584177088541343790) (lf 8560172060188781084734) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14026940553) (lf 9060614216) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 102262098264122) (lf 4228259887) (lf 4228259887)) (node (lf 14027366541) (lf 882806691161735176) (lf 14027366541) (lf 14027366541)) (lf 1720444884563640414)) (node (node (lf 828750302433935496) (lf 837755298235498524) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9002857885867424759972) (lf 6711672916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966907031) (lf 7305604288900155785236) (lf 14966907031) (lf 14966907031)) (lf 3490077))) (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 9371927868729675431980) (lf 10805813393) (lf 10805813393)) (node (lf 96114251527134608588390430) (lf 1103472078725873686) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407143526599) (lf 828759099465662500) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 94567060471852) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637880997) (lf 1144013269855240244) (lf 15637880997) (lf 15637880997)) (node (lf 46734143692867) (lf 1103509465611436106) (lf 46734143692867) (lf 46734143692867)) (lf 7584161841)) (node (node (lf 14161207443) (lf 1144034160575987723) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 1035933474257174592) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 8560226073697495678984) (lf 6375989319) (lf 6375989319)) (lf 17249059008)) (node (node (lf 120409073868947) (lf 85769423749148) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 119854284439642) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253801626) (lf 7305631311597431685142) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 819754094670823476) (lf 12013854883) (lf 12013854883)) (node (lf 140200551833775) (lf 1103473179177041956) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273498697) (lf 999900283486847014) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187979) (lf 98963563118599) (lf 1187979) (lf 1187979)) (node (lf 11745468587) (lf 1144014369366540342) (lf 11745468587) (lf 11745468587)) (node (lf 1035941177349128326) (lf 7305577260705321746440) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023603)) (node (node (lf 99516339626131) (lf 9060679792) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 105561170149440) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 8559955859918876213260) (lf 62128917192783) (lf 62128917192783)) (lf 3211529)) (node (node (lf 88521223397517) (lf 85769423945756) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 126451354222692) (lf 12953526455) (lf 12953526455)) (node (lf 12913288357382577569822) (lf 7674737329858134196246) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359031))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 864790091213045812) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 1103503965637296166) (lf 106115691421857) (lf 106115691421857)) (node (lf 15973761194) (lf 7305766433879904206896) (lf 15973761194) (lf 15973761194))) (node (node (lf 1140957193) (lf 102262098051083) (lf 1140957193) (lf 1140957193)) (node (lf 3288702989) (lf 1035927977370370102) (lf 3288702989) (lf 3288702989)) (node (lf 1486237360290619402) (lf 7231817306008113594376) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2023655)) (node (node (lf 12282224791) (lf 8043591149838238384156) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 6711672904) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 828755799320117260) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 4228128799) (lf 810742498443296812) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648923) (lf 1103473177297993736) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778806339) (lf 891813891624452122) (lf 6778806339) (lf 6778806339)) (lf 3522881)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 35736342749213) (lf 864785694508711980) (lf 35736342749213) (lf 35736342749213)) (node (lf 12684992669) (lf 1103509461450686476) (lf 12684992669) (lf 12684992669)) (node (lf 57731273252903) (lf 1044936279357980704) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 85768618082315) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 9371927873127721943092) (lf 11208532105) (lf 11208532105)) (node (lf 5033746499) (lf 134706147819630) (lf 5033746499) (lf 5033746499)) (node (lf 16040911023) (lf 8560226103384309628990) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252833928) (lf 6443139079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 981886980865081402) (lf 7449468971) (lf 7449468971)) (node (lf 114362766885004) (lf 7231979435594699227144) (lf 114362766885004) (lf 114362766885004)) (lf 141304358887647)) (node (node (lf 50031738740763) (lf 837755300651417628) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 126450683117652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909905947) (lf 7305631310497920057364) (lf 52232909905947) (lf 52232909905947)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 864779649745649808) (lf 94565517000748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691405471) (lf 1103489670912180246) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805726941351) (lf 8560181053094384680996) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537246853) (lf 94565516541963) (lf 10537246853) (lf 10537246853)) (node (lf 15637815433) (lf 837769592960401462) (lf 15637815433) (lf 15637815433)) (node (lf 13222035588) (lf 1103509466953613406) (lf 13222035588) (lf 13222035588)) (lf 974931)) (node (node (lf 1220629) (lf 126450683117579) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 105559827841088) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448519) (lf 5903624713299868942348) (lf 14027448519) (lf 14027448519)) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 85768350105628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015642742935) (lf 119854821408858) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 8560027923010472411158) (lf 14832853149) (lf 14832853149)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 9371765743541136310324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371810785588751548574) (lf 1103489671851704356) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 66528037642341) (lf 7305793449980110340134) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695889) (lf 1144013269854748683) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 100063075008566) (lf 11745452195) (lf 11745452195)) (node (lf 57729796874311) (lf 6051207670890045292552) (lf 57729796874311) (lf 57729796874311)) (lf 1108019663920054450)) (node (node (lf 99516339626117) (lf 6641602571436743295004) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 1144019866925072448) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 828747003226963980) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326217)) (node (node (lf 121506572230797) (lf 85769423978524) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 139646433362020) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612367) (lf 8560226081394077073430) (lf 140202699612367) (lf 140202699612367)) (lf 3391803))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 981883680853655604) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 1103496269324222506) (lf 106115691323553) (lf 106115691323553)) (node (lf 925797) (lf 891820490707484740) (lf 925797) (lf 925797))) (node (node (lf 2214731785) (lf 105559827677195) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 1144014369366933558) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 7305631303900850290696) (lf 14698504387) (lf 14698504387)) (lf 206716307161192)) (node (node (lf 1319063) (lf 810733702350274588) (lf 1319063) (lf 1319063)) (node (lf 12550824083) (lf 8053882952) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 7305703363693911605260) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 6375596059) (lf 819749696892747820) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1103489669972656136) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 7453376403172240179226) (lf 15504007363) (lf 15504007363)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 53330676293649) (lf 94565516771372) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244511) (lf 1103478675661520916) (lf 35738356244511) (lf 35738356244511)) (node (lf 108203214755541699262988326) (lf 7453376406470775062560) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1400971) (lf 819749699509993516) (lf 1400971) (lf 1400971)) (node (lf 15637815463) (lf 1144013269855109172) (lf 15637815463) (lf 15637815463)) (node (lf 14161584323) (lf 1103496271069052996) (lf 14161584323) (lf 14161584323)) (node (lf 140203773452463) (lf 8560226106682844512324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570207763) (lf 7516880903) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 102262635233338) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 7305793433487435923464) (lf 1695823) (lf 1695823)) (lf 140204310388927)) (node (node (lf 102815008792731) (lf 864776897073512476) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579116744491030) (lf 126451354222676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224209946) (lf 7305793440084505690132) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1035922480349102124) (lf 6644080675) (lf 6644080675)) (node (lf 140200686117047) (lf 1103509462390210586) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076870068535266394278) (lf 828755801064947750) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 819754091852234763) (lf 253969) (lf 253969)) (node (lf 1044931881714614408) (lf 864791189650931766) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217785703672605851654) (lf 5682227753418909384712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987)) (node (node (lf 46731190509573) (lf 8053882891) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124835161333678124) (lf 981890278594658368) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 18143888236557) (lf 85769960718364) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 7517012064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 7305676347593705472022) (lf 69825498701915) (lf 69825498701915)) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 837768493180338228) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 1103503965503078436) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 828759099868315690) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1302663) (lf 100064618741814) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 981884782378696758) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 7231799291609604079624) (lf 44535120437257) (lf 44535120437257)) (lf 8121147495)) (node (node (lf 1252017190627065862) (lf 774704904525938716) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187603) (lf 7516880968) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 828750301761896460) (lf 1728595) (lf 1728595)) (lf 3260685)) (node (node (lf 8117288054694580748428) (lf 85769960947740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 34638576050203) (lf 1144040757646000230) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530023070) (lf 7305631313796454940698) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 98964100153396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557105825) (lf 1103489672657010736) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826572574823) (lf 936857586492899398) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 5637734407) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123812) (lf 864793390553235514) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698537163) (lf 7305658325498614562824) (lf 14698537163) (lf 14698537163)) (lf 2105565)) (node (node (lf 10805747849) (lf 7084369465202851627036) (lf 10805747849) (lf 10805747849)) (node (lf 169328347856932) (lf 8053981256) (lf 169328347856932) (lf 169328347856932)) (node (lf 1827015) (lf 1044936278015803404) (lf 1827015) (lf 1827015)) (lf 3162395)) (node (node (lf 10805829787) (lf 837764094328520748) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 1103503963624030216) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7047258211) (lf 7305649331493499338784) (lf 7047258211) (lf 7047258211)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225552) (lf 1144008871808499756) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216705591) (lf 1103490770289606676) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 8560226086891635212320) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887580933094851559428) (lf 94563637493771) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416589989) (lf 1144013269855141940) (lf 12416589989) (lf 12416589989)) (node (lf 15235342531) (lf 1103496271203270726) (lf 15235342531) (lf 15235342531)) (lf 62129856913489)) (node (node (lf 12013707411) (lf 119853479051275) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 102262635364410) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 8191246156226359771144) (lf 7449747535) (lf 7449747535)) (lf 1153061708849987774)) (node (node (lf 120409073885339) (lf 9371810766343270563868) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512784544503480342) (lf 139646433427540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245001371) (lf 828747003898052630) (lf 122610245001371) (lf 122610245001371)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 1144008871808794668) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 134702523744288) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870067985174806694) (lf 882806693175001126) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 98965106982964) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 100061195862070) (lf 1400875) (lf 1400875)) (node (lf 13893165251) (lf 7674476113383164837896) (lf 13893165251) (lf 13893165251)) (lf 2007251)) (node (node (lf 10182981046450943836164) (lf 126451354222603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702701) (lf 105560633245760) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 7305577262904345001996) (lf 16040845519) (lf 16040845519)) (lf 3514795)) (node (node (lf 1279039888305635340) (lf 981870488190664732) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653868811560468630) (lf 1144040757645852768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 7674701301061115166742) (lf 69825364451407) (lf 69825364451407)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 837768494790950964) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1441187619047604256) (lf 134702523793446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040878251) (lf 7453376411968333201450) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 102263641866298) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 1035927976699265078) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532526851584983048) (lf 8191029983444245594120) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 7986798647)) (node (node (lf 1237139) (lf 6862999529118679597084) (lf 1237139) (lf 1237139)) (node (lf 12282405043) (lf 1035947767908483144) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 7674566187574735667212) (lf 6107586627) (lf 6107586627)) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 6862999537914772619308) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414162721943142426) (lf 1103464381204840456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 7305658335394219212826) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375425))) (node (node (node (lf 1188989884648439812) (lf 9060483083) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15503515811) (lf 98962758074420) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 1103509463866605616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438291535) (lf 1044949475108126800) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 9060515912) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580074636) (lf 102262635036730) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027415693) (lf 7674611221371986198536) (lf 14027415693) (lf 14027415693)) (lf 1810621)) (node (node (lf 1515669) (lf 819740901605031964) (lf 1515669) (lf 1515669)) (node (lf 103915996995749) (lf 119853479051348) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 8560199054298754662412) (lf 1630359) (lf 1630359)) (lf 3326235)) (node (node (lf 10671579287) (lf 837764096207568940) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 1103469879031496716) (lf 12685107381) (lf 12685107381)) (node (lf 7047258181) (lf 7305658338692754096160) (lf 7047258181) (lf 7047258181)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p32324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c18b80e280fb019c062875b10d61d1403e80071ecd1fde033900c8ebf03143ad875f10d6216c3a287f7201b403425a5011818a1d6c4359010a04701cc18c80e2a043135c2a6501d83da023480e501f872a3dba80ec119072a3e1a80dc03d014140667da87aca02f03c42909004a0271464033848f20254056033901389a212da808c80b0a9d403e06f80cb0aa94036004807a8ecb1d94062500b8e0a10a2804c06702ad3b262ec8ec8a00f3ed4407500589a61cc60338730a0071d6c0624f5f9ebe0cea7b3cf6704ed214e43788530d713fe60338ff8a0033ed43db40819f0202027ffc0ef1ffb019c0404ffb82fe07627fcc04100f13fde07783051edd3fd60338f829f97019c7e54ff388b20cea7f8c5d90aa53dbe0338f95105a1e9413a8013000e3dba7cac0670e9a1dcc7ca4f899f1209e23ecc8490fb13dd60628f75043d3fbe3b7877a9ef700640628f7b0e591ebe41687ae8fdf216c3f747fd8fba1ff27adcf5b01891d763ae80c49d9303142a98ec90eb53fb67ec84609fd73edc10c4fe980ce039c04e807b1fcf3ed43aa4fe5823205527f1c31b08a10b0604782c09fc3106422d47cf90de1f3a7efc06701de079410c81551fbb1dbc3c74759902a1f743ac4fdb8daa16dc3e54fa7812603fc1798fa69fb321843f147378e6e205239ac82d0e693f5e0b7858a9ebb03147ae807a9e9f15647a7473f8e7e207277acef50bb93f5636a86ee9e3721d4411c86f10451f3678d87cc90c3218c43047638ec6031240cc86f10313ba61a983788f531ea477483349fa7116c791cf230f993f4679a83769f9f0d4c1bb4fcd840211527e5c4d9008601f27e4c7c50fd23f1e4348ea29f8b1f143f488690de107460e884869f870d6420f83dc83a303f40e8487190e621c479c4fc186a63efe1ee87cd10e621743774fbd8a66038a7ddc53f0bad014607d80509f670d4c7d947ab858603147bd87aa9f7321ac3d447a190b61e827dbc78f1f6b216c3a44fa980d63ea27c3c0691f0d3ece1bb8f1107b93ec643987cc9f5f037c22a4fad86ee3eae79a86ee9f1f1eac7c783389f5300fc03c4f379e6e1bba3a9c86d0ea53d867b083388e871d0c438870a9f4f016405a4f99811e01ac11c8f9905863e963cf8fa390da1eaa7c4cf890f413e860358f989eb71d6c43587508f3b03ac171833880a3024c02880b48e771ff439bc0c50e761d92395c79d0f4a1cac39b87450ff63d6a7cfc75f01891cc6062875b0ebe1cac39887450fee3d6e7ad807c9f3b216c3fb4f9b8f760ce27ccc23904ed3e5e24784bc9f2b01e400281549f27027419a8f918ea63e3e43687b49f1b02647c5c52d01c53e1e7c380c48edf216c3b74f8990b61d7a7c3c7611dbe05523ddc7370f753d6e00484b683a3024c0e88f5a8ed721ac3b54f7380d23dca7c2c069008203bc7c1c0791f0303147aecf5d0e891df6424877c9ed73dac3ce4f7f83d605527bec86b0f391de643687788fe721ac3f94f7b90da1d727bcc46f08a13dde3c5821a9eeb3d743c541ad812a06b27b9c1191ee303143af87310ede055a3b8c77110921e8a7b7c15500f23db63b58f6b90d61d123b4c86d0ed13da639b87a49ecf1e9406287370ec506c604a81b09ecb08e413a41b1824606c27b1c3351ec303147afc7b31ebb21ac3ad4f5b80ae02d27acc0cb019a11527abcea90dd93ab604a81b0889f1b54756444d889e03742264ef98dd60f240b2836907711f2e2a486551df11d063a087ca9eab0de4788cf110f993d4e12382490d9d3bfe20485b11dfd3d462a485da9e9f15b47a6c81d0de21cfe39f88669e973cc478e4f498daa3ce4798cf3110e13d1e1ee86b70b293d160b283ba9e8702a428a4f41894a1452517c655145d3cfe36b864d0dd93cf60c681bc9e7720741a9873f0f860de279cc6d50e153c1e78387cc9e6f0de479ac85f0f7f21bc3df4f3390be1bc2796c6d11e591cf6430873d0fc6116a798c74310ba1bc2797c32b08b53cb61af83889e5721c43a187bd06f13ca635b83789e4f1b543784f25842a1772791c7430fbd3c8640d856c9e3f15642ca4f1d8dba1c2a78dc7430fbe117278cc45d07361f7c3e3c8730f8d3c5e2ed881910de20ca78ac21508b91f063e0845d0e7a1f8a789c8711e2321cc3de4f0f86a20de2786c5ad0e01215642a86b89037218c40d4f0b825604a43674f09902e208643988209e0f21cc42e4f058e7a1f241cd4f038f0a3c0643187c09dff08ac05481da9d6f1af475b4efd86420b5277dc5ad09e6143277cc6ed1def176c77ac86110c620d2779c6dd083a0e62778c241047e0fe2777c43107e93bb636883cd080a0e1a775c79d1dd321ac3d94ee788020fe2772c725080e1c02771c0750dce131a770c7f91dbf21243b84edd898e186c31186ce9db70ffc1b083869db307f437185d69daf035406d80388487090412186ce9dab14fc0714ed38a321542507ca0f08022be2768c5310aa93b3e06e822e9d9b11dc765c10906993b26435880a9d8f0c7434c4ec58a62155406585d69d8714bc760c0750926131a75fc52f0aa93af635f8ebb8b62103c3804eb98d7e3ade2048eb58b621c02759c24505a920f6437883c9d6318c474e4eaf824204ac0ec4ead8dde3aae3848ea990ba3a9e43988709d4b04ac0d54ea38db21bc2750c6b106ed3a7e1ac841307b53a76122831f0511) (ReplayFast.packedGroup 6 0x77c28a820d0a821782884c4f30b45441e7ec845ca20b2184751510382720702880c41108b943fe27986bd0cc943f67d88780a1f70b34333493f8cde24fa87cc2cd07e543de1a983dea1eb0d1423f50f3811a022c878c215037d43be43086f0a1db0d6420f83e0a1d715642cc4fcd86420fbc7e650e98dc61c8a873c06b0ff63e747b48f9f001e09da872c0910a4a20e2871c09301fa038a870c6ff0a19437e2d685a8a1bb123c26984b6a1b707f40859042a1b301a44318ee102a9435e3b58750a1ab06ec04e4425860e116421250d3808603c426c807aa1a317b433250cf860e11643b187db0849433607580491fe512de25b9033a06601ea865c5c90ac2168a864c1ff024606a2863c69f0c161a1203cc45903ce01e280ac1f1072a05521c9d015061608e4033808f007e075c08987450e8e1ca47be8fb90ed23d947d082c50dbe0e4c1ca85e91f660f740a087d10ab62112862c1a9035a04ac2d150c385b208d47c7505b8bea416a860c6270c5a1b3a85fc31b069942f624f849d0d9d3dae20683868f373dac13b425b84b61e6c3b9447788f611dc38050bb8a5e131a85cc5590b2542de1198ff91ed609d285ac35f070d42ce28e8838a16301c410280e288eb11d438050af80f642b67f3809ea1570c741a650a988d2112a7bbc76b1eed429622884530806429283dc30b0472023c0358f9f0ec61e843d7907aa113039c84450a78e4a1c72852c36707f110be21780e2a1470c6c1049044a143082476a4f93846a0b0c7c9825ca13f1a6484ec5ed0cd5426e24584b48f1b086c04f87530f19426624b84aea12314fc8484ed586523b5284bc5ed0c7542563b882788d73156435c5093a00e15327dbcfb70435424638c9082a11f0d4c1ed508d9f9e3c441ed508b8722112a844c03d2055421e1bb87bf0fc2116a399c1571dbe1cca842c8391eed1ae63ea86b8a1070ca434c508182ae3fbc0c9507f905a1a1a838d071089541f633585f504d941ee13a82c5072241e61ea844aa0ef0f540c850759f6a01ea839c53d1d8141c6194871aa0df1b8c38d506d8a7a038a7c7c3031f1e0b0a835c40903b141a6405854ca0cf1c641948452a0cb012c831c66f04b9413e3b58f7ea0930f5422b844aa083027481dd0030ea940c60039002a04f078c0da803f00f1408624984ae8f53023c16c82350f5112667b6902a892f126424b86cea03b07bc41c501ba0563db47bf501786521c44229501581e20c0c02082d9046a0b0c804c7ad20073ed48154f938f321eb21dec0eb008e0b8c7c943b5876a1b1c1de4ff783de3dca3d4c3030f513e4e0458f929fe7022c8204f6780d63d9a7c4c06b1f113f0636c8fc09dbb01d476e4ff181f240ea7f4c091202d3e6629090308e5701b43954f8583ca3e127cbc0f3204121ce28e8ff090df0c1c7f9486d8122409a435c3112039218e2918f9690b7022c7f4485983ca413a42bc075209121560f29008909f07947fb484d8a364052425c08b203521261858f9880ff019c03f407b80ce01ea0c8c08d032109d603582748143022c05042c3811e0b0a0c9c08d032506560468194897301b425c44b780da12da04ec08b0139139604884e4896b01b425a44bd80da12f225dc06d097509ee035827a84f301ac13c415780d2055a0acc06902b1056e034815a82ab01a40aa44e78122139a04fc08b013d028e04580a2858b023c16244e9812213a2422c86310a91f2643187c88f0721bc3c1472f90b61cba420c85b10811e6642d8798907321ac801472990d61ca2401c86b10891fa643588028fcf1fa43f347d58fd21f523e2c7e90f891e263f48788906f20e441b48279072209a40ec83910391e1e41c8786907f213c41f4801909e200239cc8730e711f763ee884c905f1f7441748158fba2052416c82d1095210e41688428f3720b43cd482b909220aa3c8c8490f211cb6436872c8fdb21b43f6479790da1e5a35cc8590d71214642b86b88e73214435c40198e720062399c73300311cbe39780188e5b1cb400c47298e52006203cc0ef00ce01e2830c3d703da0c342124f6580d63d927bfc11900d23dfa82ec1e320b93bf604b8efca0bf041c75f4feb82163b421c5c6d107150e36368838c9d6301cc758428980e60a2216ac09705a93ace04b8eb2898f01d426340b5812602d21c4c6d107110e3e368838e870f1b441c34ea5812a3a920d5c095035506a604a81a8835f02540d74edb8da23b6a74ec0731d391ea63d482c280f33fac03c505d811a04540da8190a0b717cc01c4fa98e4e1c023a4c74910b61edc19a86710675075e0788fa883ab075c37f81d4a0b30c1c07a845906693f960f6806b072a3f9282bc76f0fad41562eb90538ac216a2828cf950fb720b43ed44858dee1bfc23f447d890a1be423e48098fba20223bbc86b0eed1e9604580eb05c6011c04e473580321cd43d2504f82260552826c09504064112825c15d02593d7e0bd81d8818b03143518f5e84ef01ac13b47618ec20312824c10d208f14bc0715045821a410e29880e2a0833d6c050503f92ea10744c2503d8686038a81dc4d120731a8c2a7503788b2086281ac08f1f0d40ce3f98744a063019c048873b202540be3bc87f4a05b0014815c06700f140a63a28ffc9fbb3f7410f5027891e13a27c4cf8901893d961858f64a04b04343ad500d8fea201643688048eb7)) (q (ReplayFast.packedGroup 6 0x167c28849199232375c0dc8d5c923306ec0da8d5491e31dac0aa455d8aba135c20d854b00ea01c4015801b02fe12bc4838dc1030600fc0898e1311af126442a48818daa1c1a39dc4f30cc915762a4841b00de01d468f88810a86152c0bf8183198e33bc037807500e233640f2811300e633dc06d80d901ae3dc4189830b06220c146918cfd1a22340c38c84690bae11442c683ef210233a22adc0b30a29106e2a1854b0a92133c26884c9128e1bcc42f885d10ce206475387c7106e24642b8856b0bba04bc35786b70aba156c2ac820d124648e420d888100e601c4037806519be33442e5894d0e161c1c0f383110c221cec25e441b910207947b881570eea1ff425e83d3079623c446b8273083548e6038806f030d476e11992289ee73bd43794ce388323ce2661c1eb1ee533063df83769973476c3794cb7996e330c65981b7198132de65b8cb90372338a65bc1bb036a32da478c8eb0a9223c225bc017000e12da670c07500e201bc67084cf19b133162019238920f01d448384d109ae365a483c07500de331c2648cc491ff23fc3378906a48f134426b8e6ea48b1d143f984b4a10f0d448435243a0020ce2920c27b0ee2055291fc41d1e3a48f622d923b8fce21ea8a3c40f228d48e62d7819f03b148de3df8378a46b044c7b84eb5881a3ad2919c43107fa120a918c5af0e01106e20d8398a45f036c06485548fef1d2c3fc84d10fed48b633086630c6910960f38424a4573db40ad5229860a3d9a395c72b04ed3c660f581ed1e31489e36486cd049d4896094811f03b1488e20083f4a44308cc90fc31304ed41d62a69075101d48763f78806a4373b5c26352198a7a131a90bc5ed0cd94856372871ca4271cbc3d682c2a423100c75a520f8b220652906c08f011a33fc1f78ceaa01707d418a900aa41701a40f987628943158c25086cea4130c2c13d520783e20552902c5ad240713ac865508183d604640da9080a3a347443425201a20e1bca8fed1fd0fa547fe345871ca3fb209c2ca51fb87fa1c028fcc6e10e3547de36b86eca3eb1bac36751f382ca1bac8f951c78d5e1ac48e3514f878a453a8dec6e5086e46f28f9c5610b4644c42c551f183f6459a8f7c4f30a2547b62db8592a3d7103c05982faa3d302a428851e7883a11728f2c099012e42728f1ccf31c7e133472051b9912e024c04b834504ca0be2474c265071d1e6e3cd807a916739746bb82db1cc9225e4748897237222ca8f0c405070d477e1718d66a36f46dc28751dd813202542d785a6a36f03540638554a35f03540638099012646ba428c851103a15aa494c67312513c162d88510914b217c7514897a36e225a450c6750e11225e44b88a106b21b644524d819b1236040db8d38914b026404b86f110be3c1404c80950aae156486f88a4a3b7217c3df8ee8a3b3026404a85570ab216a445251d7827247567e283789f933f241bc51d38d1247464168762a39f3f2477451cd883e113a8e5c85f0f7e3f3a8e4c5590ad9471e2b691c586f2470e3e2881ea383024c04b82faa37f024c04b82fca37b1c9438f4d59881635628ddc4070126025c8d951b98ce2252a8dbc6710ce624d286ec52121b946d604b80930dfe46ce1a282fa9ab3099417e4d519ab235428d2c09701320354069909e9b171b648d94d59a34a362c0dc8d589e0b214c2f1866a9ba73c1443b4d519aa2374a8d8d1b1073546ce1cd86f123631d0443451af8aaa14428d6c5b70b2946ae01e807b1fce212a8d4c6750cd1469e39f856ca13f427c3344845908a21da89fc407227d360e37f848691d3226c33888e89aa3360c0dd8d50a34b06d40db8d3aa3473db40aa42e98f7e0ba41be51a184960934367519f811e0c0c3b1519d8a7e1c6434c519b80d608cc39451998a4a123c30884bca32f02442918838a32b0c440fa8f9ea32705341c751918402463e1f781a8a31b1b6c384518b821246260fd80e2a30f04248c2c1fd01c50bae18b82eb230708fc16a43d987b2214a8c0c6530c9e2dca8bfc6490c9a19145b6517d8ce628ea438c87110b945ee2b18585093e1b3a888c561222145e68b380e3012a0fe28bbd1071d4545d681984b48033202400c5173821603f46a151718a3613441cfd03309750e5e1cb86b1073d45be35190c28f631f743d8516d8c620a223abc77d0eae027a8b5c1eb023206428b4d0070a9d459e04b832101c5459608981191a59458e0948eaca2c31cb43a34f7180d23dc28afc1eb03223fbc0ab5019a0320b028aec2db22b708e4160515980c200e28abc5ef0dd21b3a8aac349080e02ac17d5153860608d416c82c2a2a302847c88338a26314d4898514f86be10341c4514d84020fbc190844aa2970fbc77e51499e021f8a7a5c41f1e95451e2d880b303bd451629f8ec6a28708342ee51418bba21e641b8878a27f0d14243513d82960e2289dc265070d44e636a8f4ea26f15842d25135823a06a2899c32108a544c624d84c6a25f02cc17f512d8b6e1772895c36107f144a640c856aa24f0f3c1c7512582ca448e375858aa2431bac1dc511f86a210741cd511d8fa23c04774511b8dd605941dc5119859a3b9a88bc5b30b4944562d69108a22716bc888c19f0b493c862ac8f21104924fe1908450906b20cc41a881910c215b435786f0925f24fc497510f86f2443635886f0a21715b42b5812f094a) (ReplayFast.packedGroup 6 0x384a1f2c07300ea37fc1f282a71bed0f9616b823320c500ae03a80711b4e044c0398dff03ae1d143a387690ea603c401f813f005638641f28e1309b2129c70d809f1aba0a9c6fb919b012213fc70b43e580ea141c04f8d5c805701d4015801b0a82135c2578e14832332f403a8071245e06441f2887f03ca371c26b8cc71b8121fe65e890700ea01cc038887f1ca6371c73481132492075a43fccbd120e03bc01f841b1f6d0f960c88cbd01de241c01f807500e221fc20d88a707ca36f2453c87f083632f426d8191120e03bc01f83e500ea01c41568dc890ff48bc65e890700e201d46e38545822603bc01f88d68727044c9244191a45e32f448380ef01ae032403a807300e2009c00d81b3037606d40c88e531b8e35ec6f881e5016a06a416b83d507263e9c1768e2d1cc23fe4119830b20310e4e01380d703520f5403880751b8e01cc7298e6911be075c80f87451d163ee48c8915b1cc1064648381bb036632f40778075019201cc03880650036135c26d88a7032236f46d98d4b1b82372405a850305ae0ab46e28db911be024428c81d70e8a1d3441c87bb041e0cd20c8c0270366035c4838cbd09ae136c45381a90376064403a80c900e6006c1c98e411aca393c72a80b5055a140c71d8e51012214642a28cf107de388c72683071f09151615682a705ed0e4e0f289070366009c65e84d709b6229c0da81bb01de01d42a28d711afa0ab46b788df203e35e48c883931ad11dde2d685108a8b035c01381ab197a01bc483812f019201c400d80b50a8a3e9c176818709b6135c03a88d311d6140c156887f1c5e398c048877691d7136c26b8075055a3a52469c0750a3a146443f85030b3e3a4a43fc075055a3a622a2c54511be035c01381ab09ae01d4281859f1d26176428e887f11a5151646f80d7004e07940d480ef00ea23ac46985430a8a24aa475c08f0122397c1f7901f1d11237e03a8027060a0c441858e6723223962469c1e501de00fc0328f82914f06d4077807500e601c403289191bbe379c6d08deb1be607942818def055a024428c8de503ae0c147c0477786163e121f2c1e51f6d06469178cbd120e03bc01f80d901ae01d40398d0307ca064404d81bb114e33dc20d8e531be20f4c1e5902b20361d141ca87771d1641e48b548bf8836222a0c8d22f1a060f9465e890701de00fc06c80d700ea01cc038806520561d143a5876b0eee1e4467e81911ca6371c6f88859036a45ac8138fe507220f5422b844b1d15064665e890701de00fc81587450eee01d403884db08360f4c1e883cb11d622fc469892d06a2237c6d08d8b03c604540da84130321237e077803f20561d143b580c900ea01cc00d811303ca3edc0d981b5016a377c20090151f82237a67ed22f1a060f9465e890701de01d445389191af6079420d821a87cb32f4077807500e633bc45381e519fa35ec6b284db1afa0ab46b7884f07220f4c1f28305203e35e21f2c0d901ae0f942254d03920e04bc91c4cfd920e06ec67788a703ca32f4077803f01ae01d4039802719ee106c7298cfd03520fa41f28e611d160c2c80f4cfd80e601d472981e501de036406b80290806103c20482d51cc20c2c80f8f6f21163a2a67bc1e501de3eda453c90700ea01c46de8dc71a96106c4534cef81ae0324013801b039a495c05a48a781b201d403880290376222c201840f05aa229c6db82db05be36e414f8daa99d300fc8014cd99fce075a65ec06f00ea01c466c89071a12060c67781e50226055c3b7878f245e347407b841b043606cc0dd8ce91979106e2ec841a99d303dc037807500e233640f2811302ae1dcc3dd8edf00e633dc0648065003602d416b8ce919fa341417685490a8a340c43f83050ec133a607b806f00ea01c466c81e50226055c3b7878f0eda3e8c0398cf701ae009c047830b04723dc4160854307aa086c0d481b519d13416064801b016a0b5c039807500de33dc1768d03060a03d419c4cdf8376337a678c0c900360bbc05a472d811e08e43964cdf81d2027a3c6c1bb0f19241e06d80c90aaa337c663807500de241c6848d070992342a483ccc719be241a676c07500de33b467884c919dd33e603a806f19f2345c68e84d51a4133e66648d1b0992349a65fc4c919f132ee65f84c91975340668084c91a09365e038806f19ae132466e4cc9899e375a483c17f00de241c6644cdfa45e365c26b8cdf00ea39dc0bf8d9ca4d30e544274fb79f6e40aa737c7452055366617180a09b2f01d46638cdf1cde05fc6cb4cdf89a2331c06d80c900ea36642aa8cde9b33331c26684d102fe48bc6cc52678b8620bc3ba47f58fea11e640284e488eb11e423a47378e6e154239fc73f0de5499633b841d2319498e20181aaa4c3207c3e2837ca4bf08542f0525d81e20c14816c8391ee21d14816525b84723d9a7d0c30b1f4149660f8901e90e321c47ea5257880206a292ac2e31ec1494e36c92519f563c3a927c19f06ce0fd27e2cfc51dd1385670984d11c29493620788a6a497217c3df8f0ea4933db442a503b8dda1ce442e4eb58ff23e7476f8f9f001a055a6ebc4cb1a3135563688eb49a470c4480f463d8f7e0df231cc63d0d8618e268fc03d1f05337e73b84cd1ce5331e015801b095d157600884bc883701d4037802b0036106c2ae8d09095e491a4a6d003100d251e81d809e9247))) (q (q (ReplayFast.packedGroup 6 0x335e2a08cd699a3024c6684d99808e3662664c4d31991365e0f7920e9afb16b48f74d7b8c8a46026bcc0ed013d35c618d918a9adf04648af4d69808a4352439c0f710e521be07a886e90db1484436486380da218a42dc03d10b532ee28c8cba91af080c46b4545840615126b2c40d2279036e07f80da99bf011466f455b8b62156a6afc32722d9357620e8f1c9a9b08248334d4b8b5e444242cc06910b1212e073884a9a530ff47774cf78e4a33da67ac36119e934960a5914e9a330c7c7594d0580b209b2681ccfd11c5340630884b699ff067c2d286cd07f133f6046808f21ed33ee36383f299f30d9c1db4cf7886e485267ac3ff07e533c63af8003002245d2677c6e3214d33b6365863a99d703c425b4ce99eda01ea395c2d920b112de25b872a99cf14fc10487190bad338611c920899bb172c89b4cdb80ba054266cc33f04d9192e328864b0caa2f2266bc4d107c933565398b55027226925bac6430ca2193c5ba4cd396de45fc5b54907807a241a668c06f01f63b52667c77102b53336119831104e9332e1019134998f17c401c4cbf8daa3d5c3834cbb891a13a265ac45508a60ff41fc492b8c3e4862483c0e72081235e29b859f0bad22fe2f984f10cc91e6610284528e2708f41444509859a0bda138c22908121c9424041d79fde065206dc2ed013b016c05a40658c8a40ea015c611243d006e038806f04e2235c015801b00ca060c666406581b603242aa84d100e2060c6d4401b803601c413888d70056241c039809d007e13442698065245e36d46e78d4d055a337c66c8dba80cb019428585091975019606d80c90aaa13343cc80ef09a6134403880db01ae01cc0328cbb1b6a373c28182ad0e02372c6dd80910a42123c18281d70e8a1fa441c84e903ce07a42c68dbf1b9a1c4c2eb441b8b62077a04ec06f04e201c446b922f19ba338420d82ad19aa1aa4495401b84e200ac06d80c90036129426685551b2d006e46b818300e201bc138802b120e02746668cd70036337428384fb196a336c0228521091e337c445c75109671fa4272401b80de09c4038807319a2235c01589070a36338420d80f7054e333c0258233055a335418284b3196a33bc00d8ccb081e06d444544b38836241c0dd82e3249a22fa04ec18300e200fc26884d3245e373c1538dad1b5203bc7fc87450e8e1d4c65f8f7d00e201cc6da8233060a09dc259809d1a9a33bc6d1808d022a466a04ec1bb01391e660388cc7185d0fa61828f8281b31d543cc825c80370364064807100de019400d8cef016a332c28181d3022a336c666848f03c63dea06cc0d900e201bc014808f011602346698cb519960bc41f482d4997f0ab46dd4cbb80e2365c26684d11b8524b635f86bb0b1521f62ac856a8f1b1564894472d9e621c1a30cc0450f1909c666382708ae71cf437945458b3e06aa1d0c1e501ea3dc2138d22f005615140378cbf1a02235c0c18ced01ea0794483811304e20e8420d8ce9043d0e864968305030633b407a81e50226035c0378027074240541ca87730ede1f6c3c7842504320f540d981b5035233aa1d0c06f1a3201342458cf9030633b44968d1307a60794089806f00ca21f467482190c320e8467f872d0eb909c60378545197e00ac6808cf911ae060c676845708b209c428d83a11a2509c60378545197e00ac68088d7030633b422c8271197624b418280f503ca241c06b80c900ca009c00d85730992106c6878cf1043606cc0da80b519ce0b5c0d4919107aa33ec11c82c10f5e467a678c1e5022633a230ec391229915ce0c18ced08b224b418280f503ca01bc6898573246918660378027036606d48c88cea8ae7115c06c80d700de48341e5844a84e300ac2a2892d00de32fc68088d7030633b407a81e519f2241c0898065037633a410d82190836115c22c8d191a26122c13883a180de2fd406c80d70a52149c6948d25233a419c30e8619074215cc3674ce98f1e1dbc0ab4cbf8a8a235c91782ad19f124b6039806f197e33d22a2d22f0056241c46b81830a8a24b265ed2491ff124b626684d109a600fc089807500e638547008e1f197a357c153892d1bf132f665e82a71bf132f60398e01007e01941198503055a38747048091091e45840eb492d8466022c0738ff90e8a1dac7be919b02ae12cc05f827691af01bc46b922f1a1600ac2648cc71a0d09c6022808b0226079466f80e90eaa1d443b7872f107209c40aa48eb891e139246bccc711ad237e0f9815691af00ac26684d1245e39ca015c0db019201d465e802b198e491c2aa8e76813b0b8c04e48d3860a03c492c402b830600aa43fc33108c10f961f284d709b23a6a1f2ce9109b63a520c8c4d9192900ae65e890700ea0644706802b1c0e0f9403a887f055a386a1f2c075007e357407383e511a61d5404f48d380ea35740738ce887cb01d46ae80e700e2369c0398dff007e06cc48c83e51c22229e0f88d2287cb009c06b81a907aa01d48c88e0507ca0b7c14f8df687cb01cc03a8dff04720c2c0739009058100ae483807500e206446d3811300e637fc7068cbd01ae009c0eb83050e8a3ee43b590151c2200ac0d983e51aba24648c881a91c0a0f548ae43e5920e32f40c880751c1a00ac0d980731bfe075c3a687bb0e8e1e5c18280f1007e032400d80b505ae0ce41f28e1b10ff136c26c8e190a0e) (ReplayFast.packedGroup 6 0x4bb69768b4ea62b00e40cd91eea627158c251531186ce3d1293bc6eb24ed4c3e0fd9132a61b0b6422d530b8d621c2a984c2d9211d38263738e08a60f025404b83f8a3bf1be40ef4e259cae477c71252f381324bca982c20907e94c0e20e841913d54c0620c83dca56f067495b51f58ac247d297fd0550b4d4bf618b831d0ccd4bee18b82d4a5f310442274d79809235e297bc36107114bd61008eaca5e7125401c52f18226055a977c7cf10a6163c1ee511f8dba447a976cb2308262bba975cead03b14ba620c845ca5cf06642d251b18daa46c47934b418dd24b5c3674af996822be2972c3190c6d2aae20c8aaaa5c7124c96e52e18776049c3674d09899e136c68452df8dd638220a3c14700714b761b1836500714b5e1b492d6a5b74b6c0c381631d594b6e0af8186a5b3158495e52d786d600e2755c6d51d551cb636a872ca4bb01ac92e4af995f2107c55e52d58dd615941b586cea5a716cc65f4f458dd63d12968cb0b1f9e2a12967c0b31e094b360b283b4a597052c1c752c98d9a0eda963c41907b533c60368cf0a58b2bcc20f8ab69683107420c8ab296772cec2db8b40a587047c09086ce9cb3089c72c52c183f6114295fc5b10a254af62d785a2a5773f3c20c8e4ca573472c7ea52b78ad21692217c42d085d4ad6327841d089d4ace3738636a5631b5436c8aeca55f19143278aa0a55b067c2d452ab8d461cda954c65b056d4a9e06680cb08a54a9613e83baa5472a943288a768c8f191c5e952a195d21bb294fc31b08a54a769468386a537107422d52998eb2154294bca3b04ae2a9294ac403088a065c1fa518b8886462c1f947438b661d0a949c60510f9331e37386cf0bde331a948c19f07e94a3e1e98480a51b098c1348038a4d71bac9354f1b8b6e46b478d8f1ca5171d642a652898ba61c6a943c3091ec13cce36c8f32a4eb49d43de5285a2e2038a941c0af08354a060c481d8a2834504385527f9aba3c4c833527d829202bc0ee527b895221f2836c07520d93aae75586f0a4f3158c7f64f4f8db204bc7a74d65879e359293bc5630d9d49d64108594a4e7016c0ee513387f244cc1fa4ffb83063fea938c4111b9149be18b83f28c2b219441f8614a4db15042d985daa2bf06248af526b87963d12930c7290fd612b292cc3c92235495e2ca924d8b661c7a925c35107353d3636c8f4d10f93bde77b86f0a48f015415b51ad8ab246b291ec5cb1a9548e6114847ca45f0d4436c8398a43f2e942ac8b8a804b025401291eea41f46741f9520d82163d0a574c6d50db21b5c574520983f607628fbca710caa2a4a8f7c3f507ee025c8ce51c5812a025c1fb519d86da0dbc01c519b812a024c0ee4d299a5246028cac431090146360808554a3170c8c38e51818e4a10c438f4f299e5216528b8c22b090545b61a78376a2d7397c20e923ca2c306242cc515f841a07627c0c36708820fca5d9cf8106f92b5e56b8b3b083a2eca8aec6e90be21b3a8adc05701fe02d26fcc2151bf1453e36583f29deb3bd4378514986ce10f41f9513d81ea476a39ec73d0ddd44d61b383faa10f10748435075865641d27a1c5b11e8544a6254856aa22301842574f3386a2214c7994cf9850a33e23e0c2150f81442e07e80b4a1df1aec35e8634a1b347142b850d586a21b7c39c4f2f88223cba863c6e90775429e12b8fd19fa23a8a83ac20d08c1419e1a8837699ff16bc2018cfe99f31ba467c506382723872820c52b1ec140ee19582f6a04f19148fb4e1da38e38723e0c41d0f81117e3c487e7042a100477383f303121044878845f01360cac17d501f8272471c7094d298d8e34a280cc6e50e3d4026794856e99f733ec38f500386ce10fc1f946db8daa1b6c5e44ff187e608040d54fd186a23f427f7c0b105f523d622c870511e93fb637186ce9fcb3ba41bc8351155d37962038de49f6f06344d24e139c261bc27ccc69d08b53e0679a86f29ef7193c3298a749eaf193c32989a69e97037c2294f318fa21b548774eef8a92178276ac41322ed3ace10a8e99883a45da74ac18d21ed3a4e11491469d23062487b4e898166103c734ce530de5399e35b85989cc7158c01c4e619fda1bc272fc6dd083a1c2272cc22101c539560c481dc9c9f11047274e538b62217c4338819106e442a728c7250e35393e37287229c9b3c448474e3b88323f54783908e9c5f3ba479a8fd49c5b3c3c78987089c4719dc324844e9c3f07fc09181aa9c3b1bc46dbc85f0f7e20646db456d8d6e15b270dc10b0aa938667e886f28f831f047874e1790c21bca70ac6db0cee1c1a709c63d10bd38462ac91ec9c0b04e47024e0d80720dbc704c5650d9d381e2db88709c0b08547878e01a29211826ffc0f9202137e62308fd90ddd20c641088309bef3c044124df38d761c026f8cf4d0ae137be1a482fe9bd7178435484609bcf106458d4de5868a0bfa6efc0610a29375e9258ea29b9f0d4409c8fc89b9b1a6c3844dcb93ae04e45cd4dc98cee46326e3c1f701c537163e78e9e9b870f241da4d959352193c4d34d939b2636242ec8d949b8304e493085709b7f08540de4dbd83ee08ba6ddc52b1fe536e61a382fe9b6f3ca42b64db58daa1b645274db381e641d26d6c6dd1e95186607486188fef03cc3fb4dab80d646526d4c0f322e1369e0f990d89b4714a48634da18a3e3fc26cec0f31f31)) (q (ReplayFast.packedGroup 6 0x19143278940a873034c06884552365356e6ad8d5ca86f02640498510a5ff03540688099012a4bfa8dcd12b2371485e04c8097242d50d636386cb0c6950ce4a5866f1271427e1e991b301aa034c04c8093012e0254204822903b61bdc243942d213d0f9632084d307c950c604b8095285f0d9c7734d8781a6031c1a649199232361aa16c431068a225a676c6c719d944d604b8095088244d2274c77f101213a2a15c099012e19aa8d9c093012e50a444b8407236550a604b8095284943d620390f4a84f025c04a840107ed50961fe83f6a257025c04a83ff225540be431902f1b2d250e8f289431272190c4a55423a26242ec2885421806e00d41b8541f84ca4b2a9cec0350ace4a1686f939d0b4526664cd899f1b9226628f7c40105da0c6c1fc820101c50b262079284834f10040d382c9241d069e01c81a723dd41be2e5906ea83b10649ac92e8a8370a540c3540d97f2503465554199fce212a9fec4d109ae4ff2a0bc4d118a150562d99114a82713b43325411850a196aa07c63f0cb54ff69fe8ca2a81b1344651540ba55e2a643248a9aa813044c46f4cc1907a330435a8606a80f03cc0788c7aa80b408c31b423b846608ec1bb4fab8db23eac833528586824a129e8d3d11539500e3378b96a80319bc5cd53ff8cde2e729fecc9b27f7018481053f986260c1464053f784662d4e182827693472d4c09c89a2a7eb2d5c3378b54a7e72fe49f8c2a717d54fbe3a9809ea7db1b4454e813913a14fae14482b2a7d307c497853e7971219bc5c353e581e64d0a9f1c6c10dfa034c983844aa7c31b6488353df80aa40829eecb6f27b719bc5bb53d98ce228c29ebcb550c9e2d5a9eacb93173619445ac4b9997262e6c3218b98979319bc5e453d3a7a619243278b8ea7a72e443228b96a7a319bc55240c581f203129e7c5ed0ccd34a60fe81f71a514f362f6868b0ccd40ee2098e9f08b60afc81d53cb89c64342846c35321194f263928407086e43d29e3c43108fd332e86f8ccb0b454f160788ff8a7871a2c67b5327a64e00e2999c53f26654f0637185d50e3d4c161019304a77f1b8434586368fff13743ff887ca77b16b42d14f518e3e16cc7a8435586aa0de2505ca1114163724506421d8bb208729ddc06701e24ee61818760877b116418383bca76f00dc01780290042100c9075001a0023fe29dac64f139922062db8880a7671bfc17d521d891a139490e84aca763107c1ac83daa16b0b341fb83f30d9604a42a2866a9aaf4ecc9d88d5687870f0c85a53b38376355a13cc31104f14b2636292c89a0314a4680523b81ce01ea7e9ce9f08263f4a6eac72526621c7a6add23b23cd354e6a981b9036a356a6a9cd53037637526c3cd871a7d425e84b86989b0f363c0db8d869aaf355c0da8d4ea76306e46e840d9808e0b8c06c8d988f731e443dc53af8232055a9d6c11903254eae20481daa753468416a53a784020fbc86253a5a3423bf2800d00106693dd61838f74a74719c43378a14a7430d641ee539f93ce3ba44ff539d840606a2062c30901891ea669b8d310f5234d29cdc037006a0dc424b4fdd83ca3f740aa40178022005c7b353998ce21a121cec06900d60e729cbc76f25e14e5633d85bb0e0d490e078924300f54e4e1938712a72318047e845f99e6617e47e8538fa70e4b5c7a2538d80c209b29c5d2dd007205141c4538987fe0e329c3c5ef098618ea422c8450e154e1633b864923994e0e2aa84ed0a254e0615f908ea6ff089421a847ca6e710149b9537d868a14229bdc4f90b454de63398954a6ef271433789c6a4730f2491c537587823cb29b9c3c121694dc603092f299d70c146754dd38dba374c78e4f8b83ee02540858f8a9ef307ec7bc4f5d80ce3d729b7c6251d81410e083806f0412410a9b6c521091e12d29b5c11503c6064a126c2d5049a1992239c1230a89119e23984670e014da60f98154a6b34d643f0524da49a17723ffc8190ffd4d9e208924ca6cb03c403d53638bda43ea835c22920d54d863e787e125d14d7e2099352a6bb03e4230535b89c619929acc7cf26a54d5e27990dea6ab04e4787535386a60f729a8c6750e593a5e0c48fc291ff133474b401b803623fa9a7c1390ae14d3636586c307751ce61a98738a34f469c376534b86b2104c1cc50f9880243e29a4c2cd19e94d1e87d82cd229d1cd6119873519991fde28d87f6a32b1c948ca52bf81664afa965c40d25954ab62d792ac99a308246684509880214226ccc0eb1b3135a60748d68a56f16bc95b52f787fe4bda78cc1e31e31433e0f390ce9fef02347fb4eb580d23ad29a2c1e525e14d0e26b804300f54d063d1874b2056001c13b533f8fee134476f8855002a00148ba533d811a330a700ce011dd10d061a4834101c544ee205913a8d2f1b8434b871ca677094415f82f8a67304e477453379e7a3c0e7818ee8a20f441c377533589d6168a999c31d230d4cc621d843901c546561fe9194a65f16dc78e4def814e37ba996c05b00be0752995c6671a3218fa994c0930132144a1dfc3b9051a0efa993d2d725bd4c960ae83baa14b1b14363812c804b100c04a809701a2034c8528024a19716bc86553238d961b0c1dc532184fa093a98fc3bb07720a04228531d8ef21d1a98dc62f0d9d4af60bf817d0575432e95e85a92196080c07153198dd218ea98bc36b1d59) (q (ReplayFast.packedGroup 6 0x522c69f40d7a0a207ec06b8d2ea3e353046595051a98247c40468d2d03ee414469751f1996634ec18a90511a5e07dc0fe8d2d1a8a14aca6780411a620a2c8f880f11a6d533e0fe8d450a560c5403481e11f0603c482cd4d11a6d41463d48f95a8e2351a06bd4c10412351429582011a5a32cc07780d726791ea6a6887a88f6f3dfc69647a98f6e352465980ef1a76078406f80dd1a6e0c1c22c90dd072241447ca87030fb61eec212905907aa0b5c68c86991a6a18c41eb8d3f0f5234b4a6782031a8943766598d3b08b20c1c07794751a62010480082d91a6a3ac474e8d3f0c12198486e8d408f6f32cc0778d3b29a234dc350886f0f6e51d47da94d39ff234c2a68c2931a714146077845920a2109aa67c0ef03c2134c2938cf1060e0a2c69b54cb8d420cea8f8c08d03c2532c7fa40d781be032c06b830f062a0c2469a8d3b1a6e47c41028293030d39be7b380079072001c73754cd8626145c29d852f0a6a1a246a28d431a82136c0798da30b7a154a2c2c0f31eb9091e1878d49060634dc2c28246a2eb134c06180b90602123ca6686090e2634c40209174a99b02e486e94cb808252d2a64c307062a34dc6a4810d0a66408aa63c519091a1392a62c2971a6d530e14a829d1a6e21046a354c1853234e2a5fc2ad1a71425684a815aa97b1364a5dc4c7092634f2a53cd490d46147c07c8609060215fc695806903e209ec699831f1a6a467c41686890e0a522e2bb8d4484f707c4034839524823e7c7c387a1002609ea920c00d001e4902775c6a301f20c0419283211a6634d4a3b8d311f423baca4550b7811e08e49144dff86020c6418d8d331a7608e41ca827b0ee23dfa6d4c6a31bfd161e69583af1a75161604786311a7e01b43108d4701ca033c06580cd018e16146598107020652c46a18d2f1a6e146c355830305b2529c7b045858c6234fc3108d4701ca0104269807b0e8a3ee42c291531a6d16160868d430b0a146c28f8d3f0c6235222c2c10d1a86010430485851b5234fa2c2c1091a5e0394033808f0c6235241878f85107234ac0f48586849308d41858276848f04146598041021234bc0868d4301ca03340f290b71a66091c2c294ba848f03940828cb3021a350c0848d2f216e34cc0f28041019a092469f824729770a241c8922b205509260848d2f020a32cc0868d4301ca4cfa123c0e5020a32cc0868d43021234bc85b8d33048e09245fe945e8b0b2ff428d851d1a7e16146a250b7811e079418590b71f0a348c1c8851d0a3e34e469d8d451a9252e62348d4ca0930c0c16c900120920b020b5c1f303d234ac697816b293a32caa5bc32517fa00cc09494b70d9e4b7c3738288a96f00cc1928629290a0a222c3c5871a893b2628e8ec8a15342a469c54b59a720a346985399a73234c23fdc7f90ff63b7c7b481572967004c13b54b180de041407154af87aa06cc0d454ad83ce0c1c41c54ab811e0c347cf416d82da34e2812c305061634dc8128d34a2b3125c8ac54a99a720ea469554a783ca527aa52c3af1a65528e26794a1a8da351aa4fc1731a555276a478d3701f2010403d87450fe651cc6a4853926da3502a4dc16f1a55526616c8d34a92f040c8b98cb3291e52560209492a087149c8218d44a92703cc03d5491855634e2a47c4d1291b0604659548b85b20ce23d8c30f05861ec4342548983ee34baa43c161077152161d28d38a4b7023c92d54839a6a4534696548183d207946a2857b1a5551dea3e9476a8ff061469c547d81f20c4c2688d00a087148428d8d411a860264821547b89f634f28e8c6a10c1a0c148e8800f04ee1e9c3ee8684a3a30c1403591d0a8f320b4342547799664e661528d388f37000c007879a9b47024428c807c8e1f3ff4659447383c22ff48488d3b03da07c46968d2b0b3e11cc0918ead24221c3c46b4847a8de34aa420c6a3061203e46d183390c16146c420884727312106351830901f2368c19c860b099e210433986569b470c246d187b2a8e734dc18480f909a23404699947328eb0a3469c54739a6e51cc6a384d1061203e4698804100f61d146d1c8031b4551ce18480f909a234046999471853634e2a37c1751a7151161948719288951b61588d38a8d724c434f86a11a8634dc18d8856a8d3184424585290979447688e935287c70f8c2078efca8cf103c05381de9b03355c6c04de79bce2d1aa32cb2f08322c12a30d30328c219cca31cae51692104c58e54618ce62bd6a308ab9083e2bd2a30c41d08322abaa2fc57d0aea1b3a981d30313da27d420f8a10a6074c0c4f98413140116162c085851ea5517638982bca5db2be4976545b9d462b92773c0ef043114062008ee688eb140423a499d9666267409c8a6aa8b34b5c89052e78b5e4b9aa2bc5b10a1936266ab8d88a8ab03d486154539962328c3088c68a357039c8d5545180ae0542a27c05f02a15136189807c994b5134306860f19495136635860b18c51d663ac854ea897016c81054499ee23ad4a23c01509693b9e773820107e55116365865f1969510e2eb92ff01c5510609481a895571074555543f95a62c2c2098b349a3713442648d1aa87b008401b84aea877085479e49438fce3f824a0c14b233524d604c8097012a0fdc1fd86ff0d9a16a2498d1e51286250449a8649126125064a089429e0f3a8c7838e9e9ab3024c04b8d589283) (ReplayFast.packedGroup 6 0x51bc69581250222055c76f93411a6618c48288d48a9471d143b58156a14751bc6958027005a01f48515241806a490426350a3a146043469d9023072a34caa4fc3ef1a694e660928e9d1a6a023c7ae5241a8de34ac09281110a2e14ec29a852f1a8a35046a181f301221ea47b85095a12a14ec6a2946f1a56145c0f9852f1a861ea408881250a6a35040488f86a12b51bc6958125006a01f426386092482350c9cc8cb30302365c69781e5050642546995399a73234dc01a8565098e51bc69581110aee35140f981551dbe1edc304946f1a5604945fe93411a660d2431881291a9234b4295933ca73349046a18035098e009c016807d021a3ad43ad93cea483522c3d48035098e18242b2946f1a5604940888bfd03e614747c3808d248234b4699812906914dbe9b78d4699c31dc4670531ba9a234ca970c53b0a6a35142c88d40a5bf1dec3d08239208f0e5413a50258f6e18448ed93989d93523c6808cb29013009c016807d01ca1ea407185331a851dfe0b78d2e8e6314a4a618cb328e6134414b87310c16351a1a4c62b0c661b3a093c2911a6104960198bfd06020d243bf8d491d920a244048d2b024a049c1d94809817e04440ab802d0602009c03e877f1a9200cc1a48ec905121a3407186211a8e18244048d3f018602e43ba8edf0ffa1d2c7a98fdd899e12ea7a9cd43020e32cc2698ffc9d930d24a688d37060e5352404c34917fa20246a08ec90efe3522764c0331abe197496a477f8efe0d22404c349101253541b58bfd062a0c346a48d350cbe4b7a6cbc027005a041c823480989c60d2418080330512357c868477f86124162314cd971a8116260aa8ee126d913a626894a319650ece314931a869334cc1858d35062234ec1a483ef006a00b4013801f233a0c4c6a4803317fa197c1d98d450aca38342c4812c876734cc1858d35062635243308d41062234ec1a483ef1a5a0f5406181110b22365c3bf880909cd0d2669983051a6e01f4016830107660c4469d802701c60c2c69a83131a9200cc5fe8efd0cbe0d2496a844a8767009c69985f11a860c2c69a83051a6e0c4469d83131a9202e4180811100fa2ff429f8d451d9213a422a8f7908a20e441b58d2f08ae11a432f85d925c20ecc7ee8d2a89d30c4c6a485391a8214f469f848f0a7e35141858d35062234ec061811107aa0fbc696859109d2365a764c3130d2235222f8c3131a9201f429990248b071c6c3618664849307a476442438c1a0c4c13b87a7102a1f74a6640298be2182433a8bfd0f5200a469585830dce46841218f53256634d46988d33055e32cca50824880531824014827f1a6500a601487a9046200bc03e8313293e023c0488d351a820c5c11f85351a6252c4659827729433df43a28ff8a93f0c4c28f87a904623d9a014c02f005207cc0f281f11a8a34bc69d853b1ae11f5e034806b294a34aa213c7031a5e07941c880e5018e34dc03e8077021e34e41d28d3b2992116421387d71f6a0a34a69544d83e201a43d48745001a20e4188830720b234ca426c6090c62213469f534380823ef61458d309d6b0c747de4ccf9d6a12d20fcc395199e09e206bcf6919c101f6674807d201e350c3d481f91a7e035c69980df09ae136c69e8d471d8215dc304861f0afe35146a48d2b299e0c4c13d933d1a760804696407da01e350c03e851d1a8a07e480ac5771a7d01f603e8ce9a8fe32ca03ed00f1a861ea406b8d3300fa0234001800d1a5a07fc1008d2b1a7633a480a407da94234bc8078d430f5201f46a394cb1a8a3ff43a7881521271a94439407da94234bc8078d430f5207e469f80d71a66037ca268d490c3e3b0469e807d062234ec1048d4526861764849407da01e350c3d4949f01ae34cc0f0807ca89b403c6a187a9293e035c69981e1289952868078d430f52527c06b8d3303c206040fb81fb196634b469d808d062201f23d4c0f301ee1ea2a4fc60903f234fc80780df098e44c4249850e90d7023c048948d1a6907e68078d4310d634ac0fc8d2f01ee146c0ff8d2d011a078406b8d3300d6081469d83111072202c1038d450bb2527c65984d10a99527e435949ea923132484d486ba01e350c4358d2f01ee146ca508d3b040234b499e80d71a660c1469b900f1a8621ac697851b01ee4cfca4854a1a01e350c4358d2f0a3603dc99f8cb301ae34cc188827b0c1e5282435d00f1a86146c06b8d33030207dc0fd8cb31a5a34ec079886aa923524465954cf8a4e533c69f546da8da32caa6ccedf10a9535e0218f82a99f14ac2918d491a82126c49554cb81ae34cc0f08207041234ac6918d3aa91b19846a05489a262350206bd05901ae1ede07a80f10f53523469740d78f6e078469c829905360a346598d471a62019c06b94cf0e9a35143dd94891a760c1c8cb8d410f5234ac0fc8d2f08b21cac3898d350cc235223d4cd390532522414d8d47299e35143db876b0f5234bc0fb916511bd52263db876b03c208141008d2b22ca055a3dbc74501ae47c2389c3092995035e06b8d47052e0a4469b93c51a61035e82c87b701ba03c47fe8ff909a634c469f87130c6235242bf80d71a551edea3a8d3120b253046598041072203c481587450ed61edc69c829b0752351c695901b0f52522469647b7840a08043db8d2aa9ab521469d54cf840e08240fe8d2b0f5234ba828c5290a56))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c6a346299a7618a41528d3f022251bc695855d26d21dd43fe876f09fa34cc0f980071a5a04a4034812500663e1ca5580111a6a12f418f860922420a22314c55d054a34fc088946f1a564da43ba87fd09fa34cc0f98125052618a469b84b50f6e00447c3455d89fa34cca378d2b03e60a9469f81250722534469b8d390f6e0a641468629196634c4020807b0e9e4e647ae87fd0c121572314c29b0532351c2698cb289fb13f469786291a6e0a9469f8cb51a921844a378d2b024a34e43fd80ef0e611fee0f9801689fb18a469b82a51a7e32d46a4861110c651bc695807d0ff613f46748391072a42a469d4863a8de34ac0888317063634d469d839519c24da23fdccb51a9218a469b946f1a5604441ea87fb063634ec1ca900b20ae4da23fdc2a51a7e32d46a4861128de34ac0f980071a5a049401384fd0f52350c7c58d410ff6218a65ac6291a6e51bc69581f3024a044418e880910d63dc2398c2ab19651c4630880168c531edc27ed46f1a5607cc1528d3f024a005c3088d4910d6118ea378d2b024a07cc015c1111ee1005e87380170979001e01580071a9251bc695808d054a34fc0928027005a01f418e880908c6038c0868d430a36330a231c0071a9251bc69581eb011a0a9469f8069024a145c29c85330eca35046a187fd091e13a425a402b9a6e1edca378d2b03d6049404680691bfe1d94417875d1f461cc46998d971a720e5469d83910056001c6a48189214a00d400f8027005a01f45fe8f0b1a8a18a469a8cb50e6234cc11c946f1a56001c6a481eb024a01f45fe87030e22171c2e285911a820b141ea844b08d6118c69787010bb213f46a14629a8de34ac5fe807d031242940038d491a6e00ac6cb83910e6234cc1ca8d3b1e1635143db81eb024a02340348dff0eca20bc3ae8779022218a438185c70b225232314c07d08aa19841ea86289e1700b40138035003e00cc38c94451c1a11526ffd46f1a561cc46998d97072a34ec1c88d370056001c6a48189054a34fc01a801f004e00b403e85270a4235146a087190cc232d622a919d1969365e69b802b0e6234cc1528d3f28de34ac013802d00fa365c69d8dff0a2e146c82180e322e632cc4278d2e9bff34dc3db91d09b4f42446a24d9780561edc3988d3323a20a9469f946f1a56009c016807d0a2e146c0718d43020e45cc65992691a5d00ae3db80071a921cc4699946f1a5607ac1528d3f024a044403e8329064634ec69a839507ae4b7c8e881950a4e16346a286931f75001e3988d3328de34ac0f582a51a7e04943088529000e00ac69b87b71e160e546cb8d3a8057001c1528d3f0e6234cc308946f1a560c5c6ff8d34800f0a9469f87311a661844a378d2b0222009c016807d1b4e001c07287a90f6e33a40718d431a6e0e54298852d1a7634e46a28d4108d241e48174007854a34fc29487311a6651bc69581eb011a01a409287631ed23d4c69b90250056001c6594f53a8de34ac3988d331a720a9469f852903d6049404680690ec63da4308829f244234c2785c2a51a7e14a4a378d2b03d6049404687311a6618447c44da7854a34fc29487311a661844a378d2b03d6023409283911f1233a61528d3f28de34ac0888027005a01f407287a901c6350c298852d1a8a369c6a04731854a34fca378d2b0222009c016803300fa1cc467480e50f521edc6a18d370632408c75a9045051214b46a48d4507220a5c6a08d470c16369a674c1890e6233a4a378d2b03d602341528d3f024a3c2c6a48d3905360a646a38cb30c164012785c08d28de34ac0f5812500d206243988ce90ec23b7c0888033064e0a241c8815499d30a9469f946f006614a46a4832705120dac7854731831251bc152873128e233a2398c7311a8606247ca8325212a51bc69581eb054a34fc0888027005a01f431085331a8e038ca518f528e6306247ca8325212a1824a378d2b03d602341528d3f00d2049428d87310eca35243fe86211fba351a84ac2a528de1edc4048d37052e33a27cad0951f294746a378d2b011a07ac08881251f0d42560c482a51a7e51bc6958027005a01f43208ce9064e202484a85170a36038c6a191731ea604340838d2f0e8a34dc3b58f7f0722437284ad46f054a06243208ce9064e2024304946f1a5607ac04682a51a7e049469c8299200a32ca674d0a5286a18d4364812c854b51bc6958069024a2ff484a92410c1233a41528d330c6218946a48d47069234b404681eb23a21d8c3dd882d28d634eca688d370d421c4c20e8688a8d751bc695806919d22ff492082a51a660d2469681eb024a02348e88763105a18946a386311a92182403e946b0d09474692082a51a660a0c013802d00fa03943d480e30a5e350a1a4c12902560d22152d46f1a560a940f9948a854b00d40168027003e51bc6959095072a34ec09292410c1233a46cb839100fa34e41528d3708d2112c8ce88571a861ea492d8d35229a3c2e2b2812c854b51bc69582a519664904304812502221edc9a08edf02ad365e18d83211a6e34d43db925a854b4254a378d2b2982529403e924119d251bc69581811a5e0794a648d971a861ea43048bfd1a720aac15282b11a6e34c46a391db23a202346a48d2d0c5a189c78554c98c120c6c14183211a6e34cc69a87b7216d530669d8395294b53046994ce999d202ec06092410c12) (ReplayFast.packedGroup 6 0x524a014c02908c505b6259874480534c6c014893100fa18343078d491a7e0c748364029a8fe32cc014807300ea109c6998d3f09a634e414f8d310466010403d87450fe63df413b80c3097500a63af8d4912621904a3f807d05d600a4699863904861d6c0718d3502da0c6c0478fa11a761e842bb90511b563512014c2eb0ebe3524498947f196601f481180291a7e0a2c6988427073d00a628b83191262001c03e88570982350c34f803b00523b5a34fd47f19660c64498807d10ae350c26d869f0f5245a4a4942eb85d64c6a1cfd47f1966134c0208517073d0bae3af8d49126251fc659807d0626090c3ad80e31a6a05b47d08f7d0e8a0bac69f852910110baea3f8cb3297a51fc659807b008652ea121c313126251fc659807d01c2145c3fd88091a7e215c29d85351a8635146a0869f09b6368c12181ef03ea08e46968d3b1a6a0fbc17582331a61202626984b68ff751fc2138cb28ebf24c4a3f8cb300fa00ac18e8d4301c61ea426d853d0a7234fc387cd4120261ff43a7947f0e1d13a61848f9e884b10940d443b39a7e34cc2748d310ebe3524a3e8841076513a6182806d0f52145ca3b8d490a7214fc6a08d450122123c27487d71f3e3e7425a47d783d207cca4d8d2e8ebf0c1419585391a8214fc6a284e901221ea428b947f19660104a4e8f5d03d234ba0b5c32b1a9214e46a0853f1a8a024403687a90a2e08f41228d311a6a0c0c0b587630f5e454a314cd370d561edc314823d048a34c48618d348c5314d46a0853b1a8a14f46a482890b0e47c426d86288b0f07cc0fa85868c53019c04883090a2e36a2212c3d5084915766a384631a6e34e425e829b1a660a9c0838cb31a6213f4697855d0c511cc633080911a811c5630f865a8c530c143db81751a563e147fc800d24911576a678d45004e05d469544fd821612f6299855488e7124c4954463a97e351a213c0ef062f34bc0fcc1831a7105b665980ef1a5e05b469587b71a6e0c64699831b1a760c746a4860d016e07e20ebcfb9062e075c69a43178a4a53141228091000e0cac3db831705223a741d787d71a5620e40f58d2d07c746448a583e305fd0c5e3f986090c4a34fc24784bc83af075ca6242a59d5a34b20ebd153024d04960f491968177116410f402b821a3ad2013cd2f196602ec06080c3005601cc0138d331a6e34e40928d3b29720e447b741258176030403980d79a4634ca015c0d700fa00ac18e904481af001c017801d006202644988d411a8e148469f861f2435009e013807d00e601d46998d3f109e49a429083911a76350438c88d708aa459469683d501ad00ae6978cb31a6e009c28b807d01c600ac69981251a760a9421383911a5e116465980270182145c03e8bfd0bae075c696815b0ee61f6c8308d350cbe47d41d18d38854b34ec22c8cb30176030c86e94751a8e34c431090011d3a52620ebc51711ae35042908d3f0c621a62092cd2f196600ac69985170e32049446b8d410a4234fc3189082824b01f438c802722ca34b406b83d5290a1152015c02700fa213c9348d39072234ec38c8d4d08aa11b41ea802b22ca34b406bc0c119ce16340eb885480572ff4673859b23f5009e19383291a6649a469d400797fa0a9469f80071a5a04a409580270a52149c2908d491a8a350432e86cf0e2a235a013c0071a5a51bc69581250222009c016807d08c6351406b83171a9221ac29f80e30056350c8b9904d1a5e0e8469b402b81ae118c6a283171a9221ac27e946f1a560494088802b1a5e07947b8402b81ae118c6a284fd054a34fc0c0948f196600ac3fe874f1ff900ae1528d3f005634cca47802d004e0c5c6a484631a8a4ccc69b8181196633ac304946f1a56049403480d709fa21ac3af936d08e6350218bc0d708c6351401380071a5a0c5c69b904d1a860a9469f802b1a66184427e946f1a56049400b81e51a5e06047644317854a34fc0158d330c22118c6a280d709fa51bc6958125004e00b400b81e51a5e060486d8cb328fa350a06bc02b1a660a9469f946f1a56049406b86291a92184413d8d3b06360c8469b8d351dd63e846a187a70ffa4664a34855c81af03840158d3308c635141528d3f28de34ac08880b70f521edc6a18d3721460c7418b81551a9234d43b9861101ad18a60158d3328de34ac092811106520c8c69d8d3503e20e5481a43b3a8da351a015c3b3063234dc3db946f1a560c9469d81f1063e34d4047802a8767118c6a280071a5a04ac094946f1a560494088803317fa13f43148d49076621ac14483911f0e07c4a5b8d3a8c5318a43988cb3054a34fca6894728e630a94a618d3e8c53118c6a284fd28de34ac013802d00fa350c86d85311a5e038c0f2810719660a9469f946f1a5604940888f7119e20244266855da8f6350227ec027005a01f407287a901c614c46a1446389fa34cc23187b720b1118e0038d2d0b6615743148391006613f4699832505122ff4095812907661cc469a808f08c500ae092802a8e6345347e6872523f118a627e8d330aba0c94a378d2b03e60a9469f80071a5a04ac0948125022200cc5fe93690eea1ff43148f87011e02440088d351a8212f430482890cc60ec43674629854a34fc3db880919d234dc3988d488abb13f469982a51a7e009c016807d0aba18a407287a90f6e350c69b8eb50632352467487318c16)) (q (ReplayFast.packedGroup 6 0x34c4062c23d0012033406480c728fe32cc00382890c1200e497984931a820a4469f8fe91a8d01cea378d2b1a7607c4a3f8cb300ce0024072800f1f0501c6a3f8cb3008601ca007cd3b28de34ac001800f00e234c403987451efa411ca3a8d3280e70024072947f205632ca038c00d28de34ac69d80711a660e5466687a31dbe481a038c009002e01c4697917328fe32cc0478d350022000c0728e9d0c1234e414d8d470d56136c03d87450e9a1fcc40187bb1086213419d86591a921a2474c88d880e351fc659800d28de34ac00480e51979005ea378d2b1a7607c400480e5019251fc65980070722005c6998071011e02440068d351a8209140398d3d26e234c40aa8f6d1ff101ce038800d00060e44a378d2b03e20024072947f196601cc69b810d1a86135c8d1807a80e701c40468d2d001a0e44a378d2b03e20024a3f8cb3000e01f403991731a5e11640aa8fdf0ee606cc3ed842480e70e44a378d2b11e251fc659874527c901c61c8946f1a5607c400480e528fe32cc03388391f3e1d143c5876f00e601c49f28d3c80e751bc69581f100120394a3f8cb300ce001c03e8d4322e604346978d371efe11648678d2d295e3b9a038d46f1a5607c4a3f8cb300ce002407288390e8a033c06480c7000e2ff42a094d1021e34e41d183ab005234c402094971eba34fc26d936e805308f48ac4017a8de34ac69d81f100120394a3f8d231965004e2ec85c48013004c0048d3f00e200242bf8d3e802705ac6a18017001234fc01480731a660c14a3f8cb30f6e004c69e804309ae3d743cd80910c125222009c0c51a6a025c0b58d43002e002469f8075005201cc699830528fe32cc3db806700fa124c0098f9f0122350429a916701c634ec19194a7001234fc0488d410a6a3b02009c0c51a6a025c0b58d43001234fc03a802900fa004c263916701c634ec19194a680271e84a3f8cb300ce00a43db801700e634cc18280091a7e14d46a080910eba1de429d8d45232e1ecc0b58d430a7a3524351833b08ae03840628d3500fa063c69d827b0e06114c49f839107aa0fbc13a8d2d00264b840ca427b805201cc69983050f6e51fc6598067002e002469f85351a8202443b287dd02d6350c29e8d490d461a1a0c7c02900e634cc18287b728fe32cc03380091a7e14d46a0853b1a8a465c3d9816b1a8614f46a486a310de0c5a062c16b1a86005c0048d3f005201cc699830528fe32cc3db806700fa023c11c925b233e3e7c30487af105a3ed49f28d3d092648642638d4901c21a8c06282c50d0e115c20c907b1a7505ae0048d3f28fe32cc01487b7031e18247618d3d008625340048d3f0a5e063c30484c7091205ac6a0801709c9075e0f28d2e831f05ac6a080091a7e14bc03e807504f6075c8b38d3500e634cc11c801700520c140038fa10f3e3e8c40282c507aa139c2c6818f054909ee0b58d41012209ec01480731a660c143db816b1a820244a3f8cb300ce005c0048d3f0c123b0ca6b8d3c84f7005c01480731a660c14a3f8cb30f6e019c73741d79a7607d40f38d451fd634ba0b5c0091a7e44c43048073001234fc014816b1a76005c69983050f6e09ec2bf8d2a82d7002469f852f002e01d401480731a661edc03e91671a6a44c430490b7010315fc038c5771a5607cc6a240178a2e005c6a2851d0aaa350a00bd015001302046a18009290234bc0b78d2b03e63fac6a2400982d601c400b85210012350200bc0811a8600a40398d33060a1edc00b87110c1e15746a440098102350ca3f8cb300fa3e3400484cd28f500260408d43005201cc699830528fe32cc3db8d011a921574191860f1a6a3e843d38f7d0ffa1d1425c800926c905ae0408d43005201cc699830528fe32cc3db8d2b1a7205ac30481d71a92157440485271a8a060c01341d7805201cc69983050f6e14a4388416b805201cc699830528fe32cc3db806702d635243088529125e39ba0b5c0811a8600a40398d33060a51fc659855d0c1e3fa46a086611a6a3e847be874521a651ea040c4b1005201cc699830528fe32cc3db807d28fa0ecc268851b1a9212dc304816b1a6a025c19180e300e234ac0eb87310101075e0f882eb1a7505ae0398d3328fe32cc01483050a361edc26884b70c1251f46a484b1076605ac69d832903ae0bac69590b1012a34b40f1877e85d707cc6d342778b3606aa0ebc0731a66023c28d947f1966134401483050f6e0206033808082d701cc699808f0a3651fc65984d100520c143db8067010207c442341279f72454a039c073063e34d41938d4900521edca388d470d4251d48618d3080e701cc03e816b1a863e346a081d7024e34fa0ebc16b1a8601cc03e852f01c600c44988d470c4a42ea093c16b1a86049c7688d44824f05ac6a1802928fe32cc09384d31a8e15746a487d706121edca3f8cb300ce43943a2829129a5049e290809102d6350c03980290f6e51fc65982771a8e15746a4830903ae3d74020812683af51fc65981f51a76075c8144277805251fc659807d1262038c2998d490c160c243eb8fe882d701cc014832b28fe32cc03e94711a8e24c426d80e304ee18a469f88411a9205ac29f8539051235146a083910b0e52a42c4936d000a1ff43a7824284ef351c13b84c51a7d09de304947f1966136c01487b71082352429c870e805300a469b424389a2) (ReplayFast.packedGroup 6 0x19b62d385a3218a1b1436491811c9e1c8c8a6866c8f43432c27b80e30b9a4b9a3cdc68b21a11dfe33586650ef30c8c34c475f811e1eaa3adc05f095d1d5ea1090bc849f0b4c127474986a60dea398c32505111c4e0c693a08e2317bc38f470f886217bc8c0460f845a183a1cfc411073d1ab639283fd278d1a7e1ac88528d2b16b48f946898b961a1e2b091148d0717f4429464b8bc61ab445086668c8f032431cc6c926ad18be6e9887510f61efc3e787e71dd24ba484093008c53472c793461d8ca2193c5bd460f8696121a306c51b267d182e34a871a8be3191436b8fac8bdf1c94240847f26661c722cecf390b3721d43e788231e8d01d603a92e28b13026c16d8e248b0f017c84c455d80b6426229dc6e10e3d1496838871e89d3104c20f8b2c89cf090c28d92448983076c02b81d88977017402c81dc897340cc9b643e980ce0fa225bc0c701a208ba259c27d1e8904860908e6288cf0f2c14084332599118e08e81aa83ef04740fb81aa88a31b4496e86ce884f2be457744258bba20c42c94017802e192c21286530c9a2f1a212c64b179a192c32340e9806e0b5419188be8093012407481b70eae064a1f1c2cd08020bf2135c14f04d50ee61e383b88787419c7898e5e871b102c96e838c877b101489343b3880a4dcc02e937487630d7c1e2911a875b0f2c966431f863e2e821cfc2bf07b50cee20781d8863f19bc5d143178bde130c31a42eb86be0f147a242c59cd639741eb8de884eb09d45d842a5881609941e1426b84d6003a13dd26307e509e604c8537230909d63378baa848f0d9c98b42458d8a1b341dc41f98bda196a0ebc75110950656185925a831f0434768416b82723cec2b8415581ea3d8206bc2cd0cd50326279866a818b1bdc28685130187040405a40bf8d961b0c1db40bd86524622040c0f509d101f60dd83bc80e70e5442c877104f101c637b91de805303dc8594027880a4dd200bccd31af62dd45bb400d8d3214e433540098126100c0579314800f13b48684005802e34cca6880070722005c699947f196607e400280091a6e043c1848303001a352469a8d3f0aba3a748ba86410c5e48b46a04007802e34cca378d2b28fe32cc0fc800500120394003807d005234dc087830906060c1c0068d491a6a34ec69f855d048a134c7fe80270e8a413c6964029802e34cc002946f1a5600240148d35048e3ef2014c0291a76005c699946f1a5651fc65981f900120394003807d048a009c6969343203500a6004810d1a86005c699946f1a5651fc6598005018602fc072934320561d14a2688f0804f0fbc8c8914b1d5a16bca3340179a7200141888d3b0626352400480c90be2350c1828d3728fe32cc0fc8d2f01ca005c6988ff90e9e20541568d4709b6009ca5c90931a89009e002946f1a5651fc659800901ca005c6988ff90e8a1dac05f839102b5005e0028305053e34da006c005060e34ec1818d35061235241828d33290a3ac2002c009001a009c69f8005005245ca002c00d28fe01cc004810f002e350469780271a7e51bc6958cb3010234cc00287450ed63df489886092966215200bd46f1a5651fc2928523002d001669780811a6651bc695947f196601cc004810f001a009c69f80e5205601c40028d3d1d861824a6c9340810352d4a3f8cb300e634dc040800901ca033403e8ff90e8a1d347dc87bb017a34d439580c51a7502f63a687bb0e8a200c0398d37010200340138d3f0012039474e8eb10c1218946a48d470d421c4c43784571a764a9c381868280e70034004810d00e6350a040c00d018251bc695800901ca51fc659839101023dbc699408187220304a378d2b00120394a3f8cb328ea34c49158ff880e7009c69f80298a3a522a013d46f1a560024a3f851b0a52149c6a19173002f35240138d44801f0d849c4400da8de34ac05e81d7017a063c3a287f31f7251bc69581eb1a5a003c0398d33001a005c69b800701ae0eb41d880811a7e00a469891531a6a09141f14029801245cc06480c728fe32cc0038bfd005234f426b909a81af002405e818f0e8a3ee4a378d2b03d634b400780731a66003400b8d3701ca0334a3f8cb3000e01f406b8d35018a52d206bd19104564532062c235209102f600780731a66003400b8d3728de34ac00480e528fe32cc0338f830076001402180411f0e34f4698839101890036a378d2b00120394066947f1966001c03e8bfd011e024404680bd0006003469a8d411a5a40ac12283ef23221d148a58ead0ed616740aa946708ce422a039c00901ca01cc69b80d708ae1d2400480e528fe32cc815818f000605aa06bc0731a6e003ca378d2b00120334a3f8cb300fa035c0b581eb03e607946968d451a5e45cc0c787451efa020469f947d1a92353438c839108a23d94a4f418f801251bc69581e51a5e45cc0f98d4501ca51fc6598ffd291e40520b5c0731a6e51bc695947f24ba32ca06bd46f1a560024072947f1966023c04680bd1a6a34b430e8f6e80e7003ca378d2b00120394a3f8cb3021234bc0f28f6f1a720e442348017011e0234a414017a8de34ac00481091a5e0794072947f1966019c816400fa8de34ac00480e528fe32cc69d81f101ae416400480e528fe32cca378d2b1a7607c406b801728de34ac69d81f128fe32cc033800901ca003c41c874500e234f4039803b0082))) (q (q (ReplayFast.packedGroup 6 0x1004207840b1312257c7a68fd10c0a34e255ec401081e17f44c384070802102c20785fd15e61be45818525842a0e4475191771d32219c2088abd106e4f043718f250b661492579c98514a204e457945fd8816101c6de85fd1b8619bc6f4813914cd37a620784070f4d370e2fe84071b7a19bc59745fd8622101c2078dbd0816370c6f4899512c215647e88f330bfa265a6f4c13914d1370e2038b311b7b0d6436c82d708263a8c8bb8d8b10be21749a287cf0f8e1db474f83991f46369e18582390585368e53e85b714f535263378ab096cb0634a0e4b5b8cde2c8253ccb5b135629e44c78b649a8711747ec8fd493030afc4c04d3d857e4f3a5a7cabd06f9263e0c68139131d2c8e34790d095f3063493a8ee895df06342ac91fd274116760c6859c92eb29044ba813915592af6530899102722c2a4bbc427207d1ee6130826700710cd607a83350f72087a213c427133e107c4bb4ab78a323fca554c1bd0f0a1e0478088211e512a5e30d8ec0952b11743f087e30f7e21848874a6ba392063440b881d1f62219c88683dc949b3cec8e44a479c3a2bca4edca511f86290a4cec52b061207a41098f6093030cac17c497188324c2c980485988264e823eacf7b2545109e20c841313050c4e10a92e88623100420786ff1a86109c2e68401081e0c4418986eb0dfe101c1e5931f288213cc82947c19e6234ea213c6ff084d1ea6548896b042a299a2e5d4651729109e2b091088627158437f86fd0df2172c8378da31a910c4620084070dfe1be418985cb06223372189c40f0816100420382d70f821ea44b88313082610644c1943f027238742134313948e1ea416b84070802102c20787c106261f5442c8acb133a2e2a42cc40f0f52291c18987d505ae101c200840b0f8208544bc899d136d1f565c6821513710c4e52389710f520b5c20384010816103c3e0858d06261f5409c82151c3a2f123eac35313b6260c70e8d8b1d46420442c4313948e25c43d482d7080e1004205840f0f8215842c686ff149a085410b821106264d4c0c485a50b6618bc7a4898086270b5c20384010816103c3e0897106a61ea43e8886106263c9c4c043138f9e1f843ea887b0fa21f24780911f1de6397c1bc845b25e20c4c34e8da6949b0d4c2c68a4d0c5e16cc0f4913703124d7c3e887d51e021f2443d8379223e397c2958aee949b25ec09c8e1d15b9291e16b84070802102c20787c112e20d4c3d485610b1a1bfc22e87e10fca1efc3e7883706f24d4c0c485a50b6617745238139139618bc4bd4a47971a18bc56549718f520b5c20384010816103c3e08971149e25745238215129a2932507c5611b7a08bc2e685a492e31ea416b84070802102c20787c1082625c48bb899d12e6085454b497188162aa43d482d7080e1004205840f0f820d6437f8a9512e2085442785b3226e06249b093008f53101c20587a914d6102c20387a9148629b416b8401081e1f044cec6dd083e1bfc7a486f10b66217c89b87cf1d2d263e78187fa8f530b5c20384010816103c3e083530f522d3c55e899d15f2263c2d98dc2931f101c207840b133a2af41a986ff226e06247aa93a08f53101c16b84010816103c3e086ff0ac21ea44bb9063156d1ea636c86f11f8a217c42e87a90f9e3a9c20f8fc31a7a3c723e0c7c115e629444c281391c3a283a3e0c7c114c2257c52b8a41083a08548bb8a5e8f8315846f487c10272263c4c847c19c3a2c5c3e08b229bd337a4556498f92ea263c20e94151e911f066f783510dba1f048ea898e9bdf2ab470e8ab29bd32c2c58489871d662c0a6e9cb07131a04e452e462f88260d643178d5c9b873cac78e4dab960a4d544c54da79f361dca188c6e30e3e0804292430d86220c3471b4da38cba168a6cbc1b525d10dee8e1837a9af710647a44d498ac2172c66e86e30e3e3fb410094409a8f265c09c8b2e9a8b273c54d8b9120c62f326a1c57b219244da6a0cb951a7f418c4e94af595ea518a69ec189222d34ee20c93529a732964582898b20c62c6a69bca9b1f922b8269acf57139d1dc69d083db08e21dc47d04d33883e38b2698c129035d28865d186711441202608588089a5f07940ad4d2da85a46ca68dc4cf1a3534ae277939c9a47100485a4d1f881245c2680c08f277533c60788ffc99d710246f74ce989b65252670c10d0979334e28d9490862f1b9c18b4ccd821a42aa661c3d1283d32f606893e2996b0f1c9e44cb38bda4efa5ccd3d317312ff601e923a978f0c6c7bc4bab8dce4e1a5d0c1b526d507de1e4937e804b00c401241c5838a07da0d8c1ff03612dee2019314804b00740124b758b6249f259ac36922b92bbe93392f09337517415d447183d64eba13bc0eb24a9072e101811d039609da232c46508e21c02382c1f50e0a474a4a6d2e912873f6479348f18bb6164c2a084e328ad23662d885a9039b07343bb48a18bca17ac930486b878e1c42431c5ad1dc9216642f87cf27411c46392871090ab0fc47f7919c909f08546ad484d8ab247242ca812f2501211e4a1886890830a146e1483188264e840da9176901314cc05e48038e623a741f947fb827206f23ebcbb1031a27623dbc08b00ce039c68f47ab8f3e1d4c6cc43c5878a4e2c0a68f2c8f532cd409c899e8f4f265c337899a8b0717442c185a70b46080436287228cdb19b42c1c6f70b05) (ReplayFast.packedGroup 6 0x4d603f83110816100420386f9027a04d452b8a5114aa04fc52941418e3e20dc0a0413f842a472441a8f25225a207c2d98a610fce1b8c55e41358622102c03f8135150e29f409f8817239104fe37f840b062201fc09e813502b22a1c53e818d104243ac271813f10be1e0c3c081c082b32a1c53e8559094a15bc40e8867027f47dc3794135827a0c44205840702b2299410a807f14f6253441a8a8f0bc21b8c09f813482b304f4188840b080e01fc37c818d02b2085412d8a6323923c2478f425b842a16cc2db8a6d0dc61c7c2088a6b14c5056679e87850f121e1c40d883b0fca4724531845d0822104c0a08a45203216720a0c5b31e4904fe3528a8a827b0c44207840b12ce25a4200895f080e258416b813d12ba104c1ac8ea322ee362c42f886710d2085c3e788370fce3a7c9d0845b060611c499e87730b6a1eec2ed8547067104f6188840f0816259c4b4840112be101c4b086eb027e258c0a0813d10ce20dc896813512e50506207840b0ca625aa09fc40b081e258c207840b12ca103c205840707960c444b3840112be01fc8e48817103a3ec44338f3f12da0a143d48f450ca60d3c7ea825d12e504f6207840b1faa25cc205840f1e7e1bb44b686b112de15242f088330f9e0972098c1fb278101fe39f8165081604c43758311081e17f42928401080e0f2c3e0813d041a060409f825f05e206346cf8ce504b6044c0ac803f0f0a1db476f881b0ed21d2c0a0807f09b221f2178ca6f0ca62a2212fc6f310be1e0c12d818d14ca1e54543425b9b3e33940df811302b200fc0738498827f04c4205873f0dd60c4420785fd080e25844b1896912ce165c4b9813f026904f6200840f06221cfc1e587c102ca04c42058525027a096c4b2896312ce15642e2896a84b70b5c6ab81b505e20bd46cf8de11bb2044c0ac804b046a096a09ec73f02ca04bc1e581870802103c18887c1081604c420385fd0a4a0b5c6d28dd1022605643b687690f2e04f42088827031a355c5328a7b14de0bd490081370ca6097c6fa48278262102c203840f12c2258c09f9200827b36940898dd1025e382c1da83d7051e380c6fa82f10096362409e47c19a6206b4100911a8f2b253409a8a8e8f03026c28947678cde25ba2ceca850832368c2ce473f881604c42928a4905f319bc525413182620c44207840705f204e46a389950ab217144c942f9880e04c411bcb2f0cde2cc2108c4191a85064e33789d8826317f41a98311081e0be40988139026608dc39f8419129a35ec79385bb0f82165c108821710be21a40468193110e1f3c3f3877d07b64ee47f0473f9356270c2ac89d30b8b194c39f9128846f103c0988139062208dc4de866f137d08de0988139027604cc2fe83530a4a15642e286f31c32217c3e7881919fa21f43028767094e08dc3c0839f881e25f412ec6f90d1648541cf93ce846f1bcc42f840f05ae1b5c4298237111a1ca43ca825c8f03103c4e64767881e102c66a45c5827e103c2058f5719a904fe2078af282630be42fe8311081e04c44d689a10b2e26e409f86551369165e2db8d7a827f0be437988690fce219c41b885f0f9e17f41a98e190096103c292813112f2268416b859708224d4c1ed845b022a08d4181813f0ece3ee416145978dd6103c37c8f51136904d63798867106e1be490093670bb904c617c83110bfa149437c8215129a04c45648b8516a21bac09a86f32402219c2088837249904d632a8b80826317f417c8215129a04c409a8311081e149420586f905ae063469a8411082a105c2e28827157e23e447b8a790dd61c7c2d985970f02118455b90f0904f08540c68d35082a194c32a88271f9e1f0c3df87870fc243c423080eb22a1209e10a818d1a6a1054208894d06a61be441386f10da620a441985dd0b661c7c5ce48298f9e3e4c1ef4827842a0d4c42f88690f061f3c3f390f107be118411a80d88b8b08541a986f31c32217c43482510f061f3c3f390f107be118404d898085f317f4188840f05f217145be818d135d171620789a3062217f41a9813913761714379885f103221f470c86051389171632989c485f3103c18885fd0a4a1be43e085c508220be409c897b1376272c37585590e3e16cc2ca882510c22c0c37942f98bfa0c44097840f1346171420a84110f82149420086f9135e2b2c5c6813502621bac9e09215035a0be4106845902ca0f2c966941b1bc517163e082d71f664d4c69a87d10fa61f3c4308787104e1f8437986f108b61804357831f01ea16542cc81e90a461714414882f0ea61e4c6b4821b22062e1a17cc2d70622103c5be890f122226bc0c686f90e3e16cc3c08353037e026c17c84610fc21efc3e788231a710be637c871f0b66103c4d7831116fa063417c90f70fa21f4c43088270b2a1abc377868b0d4e19345de42f986560afc17c82511f9e1ef43e2882110d2165435786ef0d4e2e223c0c3530f0a1e0478088211f6234e67e7859507be157c11a9212956f0cac2d9840f13420c445a8818d06a6026c55b85df10661efc3e78fcf26760f7a55bc6a916ad165e10a87e10fca1e0c411883721e2165c2ef80ed156d34d69ac845c96073d5c4d28af38caa34d255ed1010e3d26263378a588bfb1004207840b1ba61004207840b0cde34e2292cabd080e1004205840f0bfa2bcc37c89890272149452b49898622)) (q (ReplayFast.packedGroup 6 0x4d8a4b3c01b25392596053878492c71a2c8fc495f8e3a1b0c39d495d87a611f2488c5ad09e644542d38eb90ad206a20eac19b03a9243e1f781ac828f006c0a78146909b16dc42648ff8312216247bc403249d23a628d84b4906b104c9868e9e8fff103c89740b7816e01ea3e9c66f09591c3e1b092908c2b179430a46338e761b2488a462b8d9a207c307c2d307f1173602f927288a30b3488c83f70d821b2c1b382090e02405c87d43cf8d9e0fc49d4439f87fa10c48e2870e86f74cc4388434987a6183a13bc2771a4e23fc74d42998522503a13fc6650cd60c8c9d4427799ae346c69041d7879e0fea0d0c6750785057e1b5825c80df18c486885770c6618ac042827f0c620a542628835012601bc043828301c6068401c85cd0cce346405982bf09fe0a642b28451053a0a1414793df096205f40c0815f04020d2423e8723191a312c6428c830c062bd20afc56502be04b4105834f08220dec0eb8277073e181473a439f9d02399473f86a311ed09de71a8e291bf636bc7188e331bb603d4184851f1fed075e13b839f03ae29dc5418a5f151a12a40c68dec873f27244db89c113ae26a42a484a90ffd075ea00813903ae366c2548afe86f723a413b87d50cde18042ff89d706f62e6a0ebd08f0fa6075c1cf427793a22a745c98b1b175204e413b908e91d323a447b865519aa364c5b348f7939e2a6c5c881391a6d23a63ea8f570ca6193c8318b568b9b16b42e6483584fe0a0c14a8087010a18ac3198631051e01bc474921701c6068441a8666834301bc01c815f1c1a06840be88f691f302546e348f78d7e1b0409648e98a6a18c4315866491cb35dc0dd8e0e911b1bd437e8486910f2ea42db8bb890770b646b048359a3220ce00582fe8897112c728845486f74d3c09c837a802351240088cce84f709ec756482988020fca413d277264d207e2b485670071206e5758b4b08262c7a3fdc51f0d46154a3f2cb230efd1f5e06b853921f51f463e88b2887570eac36747d196ee2de453a8e3b15f91f3659489a7042a2da23cecba1263a151a3cac5f50596199a3c4ce9d0ccd1e1e03d8bfd007e00123c2c401059a0bea1fdc40b11d109ee13d83fa8f03023480e477384020fb4a20476981e2019c18485291f05109e4bb842713211cfe77d926d22291aa68e586ec8bfb0ff41f945df9d463aa472f45cd8346173489b41d5828607521d7c3af0e611716518866f1475167628f8da88b2f2f5c5ec864317a115be51b8a3b0c8628c22a3c03f01de40aa20bc08f06063e7a1e0c10d0aa90d56436900d26d90c468de8437078217ba178c6c70d9618da04ec511013a143212dc2cb0bea4c820f6c087056504d60c48d3482630dac825407f881e01fa005c40f001604c44eb800b081e04c433789d08263002c188835505e210040988135162d075e40e91c8826b2e2c5d2818d0df204e499c825b0f7a1f0c56e88211f621e1c37581ec82630c4400585250262063400584010269056e09c91c8826b2c6c3378b1e82630bc4098813906aa0854005831108021fec3c28f011036472499c8b1082630d5410a800b062210045c18b09031a100420783110016101c1aa8b09026a0f2c3e0816507220bc437c82d7283a34d46e88d9f173e105c098822f020603f40ad8ce51a9e1dac0eb4135826a2b42292cba9073f19bc5d743558016101c5a58407001619bc5a34339a386472218fc18d10b10bd65328961031a2942178c00b08164f4213bc7d11036472212dcf0f1e2221620f6d3531a7636fc2088bc5174a487c92b413588261f3442c407f93a219bc4eb400b83da096c09a800b00fe32e432a8653080e2d120f6c25b026a002c1a9807f0622103c37c8ee90f7a20847d8827705e207b47178f370d5e1b4c36b831f031a0f7487b85950b32104415f85b309c61c7c84e8bbe83db096c32686550df2103c188807f026a002c13b82f11dd21f1443487bd1f6220841a98fc51e4e1abc369831f031a0f742ca84110b661c7c0f68bbe85e33ba43df87e10f8a21a43e188370f0e3c9c6df8f151f8a1bcc79284110da619542d9871f0fad09de09a807f00163ba43e288690f7a3ec48e7825b06a6103c7938e1d0de63cfc4dc8653073e26ca12dc13500fe002c13b8ee90f861e1c12d8311081e0bc4a1d82f485e301fc09a825b04ee0c442078e1d00160bc44d842f58df2387477487bf0fc21f0c41b89ad042a3c541898e0108222e14371871f0b66177c3548b8085e33ba43e187870cde26d4a1d8b8084ef101c592825f8cde2ca212ec1650796448212dcb67080e19bc59f866f026a002c03f8ee90f8a21a48138bbd026a01fc0058ee90f7a3ec43378311081e271c0f6818d174507b61a9935f1a762b6c12e8bc2838336647c8879c801710040058159962a19bc589400b82b201fc0058134837b19bc583400b881e100470e800b130d0566200813500fe101c523413f8cde2bda005c2150016118473087e10d6248da005c215152a104420086f9027e1a9c0058e1306fa1b4c36a87c3106e3c942d9871f1641002e3538215152a0c1c30081590de21ac41bc87c30f0e20dc0de81c321e63c942f081ed0a3a09dc00580d882b3217c3c187bf03860d5406c413f842a2a54183840105ae1bcc5d9885f10ce1e0c41b81bd03863c942f081ed008e03ac28e86a911ca3fca09ecaab1601) (q (ReplayFast.packedGroup 6 0x217c411881916aa2d742ac91c910fa04bc2528137062f16c433c413d862e0f742f5861d027a4f72188cfb716b904f636a835900ca04f47558dad0de21a6c42f831116c217dc9774317862e4f74032813d158e217c3e783110cde2c2457e8b610e26269a188c065027a2db45928afb15822d74188835913590f761ee8ac0862f2ad430e85eb002e24c43208065027a2b14596813707f644ec0a78eab14aa19d418b4b2d80ca04f409b826516592b165ac8b6f158a2d8c1ac86dd167f15642ff4b2d9d5619d43ff829315e317b4959461d80ca2dc430e8b78958f1bbc7ea86d9158d2ad609b826527ba019409e86f3167e217c434832b0f9e1f9c1ad845b057e2cb455a93b115e12cfe3ff813695570cc494d44e98d1a1a3c071413d827a2ad409e84e915e104f609e841315562b1a595d0bd1db92c8e1e990f4873f1b841cf437b86920dea590c4110b662c0a58bc33f068e038a58ac68b0cb52c4e0668ece96232b04584c66f15852c0e370868b0e452c060cb834095ff174c071460b8dc6174c3054af7a0ce3c3c579c25115b704bc5644acb89e61e6a564d14720ea1ffa53ecd1927990d6e207835a86772bec5b78b6d164a2b0419d8a728bd717ac57f417784024822032c06502ee1b8c1e9839e8c570d2c53e401b803618aa47cc01b11f10dee00d837a903f006c40f439f80360e7a413c01b104d1ee600d87b88f43006c3d048098036202242ac01b10a90e3600d838c84f3006c13c41218036048255fc01b198d2af600d938e8013006c0044ab780363e3254ac01b22b100ae00d802a817b006c05e4a8f80365162546c01b23dd0b2600d82c8834f006c0d34a8780362d02541c01b288529f600d903c94f7006c6ea4a798036483a1a0c01b068129de00d933094d7006c7c54a6580364e2a531c01b16f5297e00d8e5894af006c979442f803610ba52ac01b25b9294e00d92d6948f006c9464a458036467251bc01b230d284e00d91789397006c6b849c78036438a4e1c01b21b5270600d90a09377006c82649b380364112071c01b01c500e600d803882ef05dc9fa49af842a21fa4d1c5f324f105de4d1825f134605dc9ed48a186ce110488d41779346228403289af134e1f348318a7507fe26cc5618f81059a05da4d9d17708224d240bb49af8cde268e450806516de2db45928b67134a418c53983ff06c24e8c1668f8108be3f1c56048f186c20f4489d48a191424f6c4508065247a100c3378b6916c2156447881769143019491e840316de2db45b38b5d0ab22282480c97921f523f613282a5001e3d3c56048f181660b347298f811d462b0a450d3a30166394c1668ea31f022b02435d0c50b4d214600d80b3228e156c95f8f8b03b917fe2fb85ff10a1209622d82bf0fe30cac8f547af90b23a7c3c6c189057e191a2f4c6e50bd11d263378b5680cb1a24032433b88261b641a98f371f821cf49f0812f03120cc4106833b14291c465aa867314251a7e43e84a511e119e620780b3257e077427191608c2717b499545ef857e199a188c671142904de09b81778cde19cc50b4137a7462db2032d3f500ca04dc9ee8017126219042f581770c9e2d8418887d527864e44561431180361b84392840506220f345618711082217bc4d38aef0b66258a2f7c7251aa905de5ae8b6d02ee29cc2f793a28bd3006c2f445ef8e4a101c1a283d3090e0834114898f134905de39293a3079a10141a2826502ed17ae57d864f15f904de09b93db0036019409b89a90c2619bc5b0890b14ea15642f58ac30dca10dc8de85b3079217bc2038409142e269c12b818d027216546fb87488c2726a4202866f16c2242c1888ac30bd71b642ac86ed10be20642ccc69f0bf621f209bc01b00ca2d7457d890316de2db49d18407026e29cc1a9859915821b942f4c43710d5166653986d91e6e04bc7498cd4826f156448187250622355456089a516ce1b640c691a70dda04dc42f8819104621f478f90eb0b6a4872032c06527e90d6e05982fc80cb0d6c4d1835b135219bc5bb8b2900ca190400b85ff19660a147a68ac280cb19bc5bb8673142e15640328ac3054a29d41a986f31c32217c302878c80cb019436c8b730dde1a2c9e7885f057e37121eecac30c9e2b121aecb290c9e2caa1adcb5d15f62dbc5b68b25135e2b041ad8b6b27460d7432083c5850a32ca1aec79b09c615641ae85b30b26385c412435d80361a2c3ca879b09e21b9448189630e461be420883c514e60d4c4d686f286b72d7457d89af15821b945b68b6f0ab2240447e917f0dae0d748d386ed025e217c9d186711032208c1ad887d0cf2013490e85930b3216cc0c4818d0e36269437b86f9016607721aecb6f15f62d7448088fd0cea19c41adc6d70ab2469c376885f10ca1f3c40c883f10fa01341ad86b50bd617a425688a10fe204543d783dd07be1054161435b90a6184c1ae835b091649824d7cb6d16de0d642098671142a3a8c4d6c85f10d21f3c3f383dd07b6116c0c682bf065647ac4d240658dae17941ac80648623006c372831082ef0fec15e8177090d26ae57d89a98cde2bf24d1c66f16c11146200845093430b348a780d69327264c1f79356932b14fc82a499389e6032433485ed2121261e88a8d4b0d9216b427980c9274e169a4c0c01b103e4dec01c497b8d9e25e600d905a92ef05144b349698d16) (ReplayFast.packedGroup 6 0x240e76f92f08ee31dc44f748fd868e021c15e48fb8892521a428c05900ba077a423ca5f03bd0e9615e83a5056d1f5640f85a28f9b16cc9a8478d819e037c11747719e4e21a43f3885f0f9e106431493091fc11d2610691408e1f207c2d546e993ca418c50c424d849a19a230ec1670415180621e843f01c51576286855d0a2117ae4408b7e878b1b542db8ef68237018492340bd802e1ba437580bd0ca624c43208285078e0f145d5811b0c3a17ac3ea86010c511ba637480bd0c9e194c30e8d950f9a193c3298b29050a0bac1e587d52622418c4a68b068dd302f41428d250faa02f4329861d1e4e217c3df860122da49aa341d1bd0a7e33da33cc67312b10eee1b5932485e3106433c42c98a7e0b2205ec01707760a14498864107961a0c9668f45044e0bc4676853d01791a0e14286e9126219040b28abd029202140c346799e4e21a43f38eab0bf71a8422d43bb877619e21e2c42b078e33e21ddc683139e0f1400b83cb19f210442158441168a2f3c4a18f1482370d7c01385fb02360eea34dc43501c50f163208017078a1a0e32a89a5026e0a94539906316a90f1637485ed050a18dc33a9319078a2c645e78eab082210645a2857f108119e65b38655176d17fe3388a328bf7291c9b945f98ce2255a2fbc6711431166e252873e8b332edc3388a28878729f465941a188024d1a007c13d001e0ff40d08931002e0f0c09b442f879a4bdc1b08eed04c609a4368842d8242051455f43e18ac62afa0d0c1a1026d0cce27c80d68343068456180650cf22b1c42f87bf001e04f41f0833314e90f86166915507fa0d8467a8501082210b4509844f09da46a20d0c66f0342003c09e8137002e240c1fe83c3868a0b3428493630bda19ac8aa82670d1a13c41aec42f14f1068609e800f034204dc5398065158e217c3df8ac106670d441bb825f84a24df20d0c0650cf22b1c09e813710ba3a9c5b682cd034233d49388b6a83430b349b1867525f233d200dc5b110a1003e09e8b11001e097c33c801b002e0ccc1ae87d50c9e19cc50b860103424d8a199c01b16da2c94109c6a70d3645aa00dcfd510ba21a475387c70fce006c3378909120a2ca453a89a7083a397c6ae8673223e479c22d852b03e6084c943401b96da006c592425f827a23c409b401b883a3f5422788690cea19dc3f38b6b25364d8c1988a14801f003c2cc8679162204f4032825f06660d7400d8f268667067c2018fd500362ca43388a030666104416683f686673f5442e8ea7089e372433a9363164d006e42e8ea7033e16bc01284031aba16cc88986cd252244cc0fd84c10035097e12f80170c9e1f541ae8673142e02cc1e1425f84be3f5442e87c71d4e1b6420e8e5f1aba14ac1f08b6114de23ec9328fab0e7a447c9178d43066607948ed43e19faa217c36c859b16ae29d42ac83510d063eaa007c13d00ca100c1b083e1027a166433c8b110bee190400b93d70c9e0d745b085f90bbe4bdc0078675051a2bc22fbc13d0b3219e4588825f1faa21747538065004a397c33a813704d70d8413585f68bf304bc89c45f7a232066c48045998cf22c4409e8b250b3217dc53943c3a6c60f8c33a8251078517de5b68671142a166c35380b3210e09441f1459b883a1b64227869d0e79166609e836100ca100c5aa859916ba0f860cf83e08b332db433888fd14290f8638791330412352a1eec41f265e16dc0c6859a873315642cc433b881e0c4605985b103b5065669e908e827b4f749fa8195135604f433c831116120f744d5813d032a19e41888b0906b21b5419d89a714ea04e479b433b827a26ac0ca866f062319e436a8b6d158229cc66a8d330d3638ba0cad3f5135604f433c819506220cec1cc83dd8faa45fc20f83590daa1bc48d8885f10ba1f3c3e38771245d0e662fd8678867704f418881950bee1f543278b610ab217e2188cb09032b04f44d586791582107c18885af067606545b6433b958229cc20f8e2f1f820cec097818920d50c4656089ab16da19e420f85f7032b1a6c755413da7ba0f849eb8311027a17ac30e86d50e920f741ac917f032a0e641e685ff0aae04dc2d684f319960fea3a4c61d07ba107c5b6874910ea37321f0c13d135619e47ea885f0e923f5442f87cf07c22c223a4c7cf07c22b02188c9ab062218748bf83dd002e19040ca8399079a26a21ccc35d0e91065620f83590daa177c7518ed510be21744348dad03d21f3c3e387e70a564ec41cc8fe101ea06523a4c3dd0c3a2db459285df1d461a844234311935604f403283110cde2de456185fb9faa217c3e783e19f861e349d84311881a01945b88b6d0ce23f5442f87cf0b5e240c5b68ac1142a0d6420f9385089e21c45b586750b664f3c3ca92b7057e26041f080ad029e395209ed3dd027a17ec2f5861d07ba4f5c36a83590622193c59f8b608623107c5ae83111e362d9a2fdc13d16221b644d583590cf23f5420f885f0f9e4e84188866f16ae17ec5b0467980ca19e45b8413d827a1d2400b85eb0c3a0f7456283cd0c8226a636e841f06b21bc4755885d0cea1f1c1cc826f05e244ec09b47498bee4f722fdc5fb10e117de0328b110db21bb42fb89a90e92107c33c47498e920d6436c86ed10be1f3c1ed82bf00ca19e48e68dad0cea17ec5b09385279e2d7a2fdc6ed10be206443e85fb25dd19e63378b788bef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd322e2c1ab226513d61a693ea89df1884333447f81ba037c16a834d0cce0af415986210d31101668c82b287670ecc337840488f71a4427a442d8dc61a44944440597662e4a1f0c6cb08aa29521e6cb590b5a4bfc01c43bd958619243278bca87672e6c57589d7175e2bbc58f435f8be62f5c76b869885d714dc33441d78dee11ec9d5414b8b8a19c43398bcc80a70b540064027879a009c0299373051e0baa029c053004e05f40eb4053804e052c14782a100a633bc20282a904c60d7c97b83890d9629545d5898103023bf424387251742420c3334365801e4f721afc17d004d052e0138405177d009e0a58d25004d052e0a58cc3004d052e0138d6506be33bc01383cd080a0d84114814b2596061c24380710af61bdc02c81d914aa4b6c27792d886bf0d7c6b2802686bf33bc1af838306c20d9401383cd080a0d0c1a58229030e058c07192050b624baa1afc3cd2596009a03aca310ca228ea013c075054a009a0e8d1e507c1009e03a83cd0dd60d7c20286d1076642649b98263004e0ef40e8847f085a209a23fc099236d10b62f98966877b3394062437ba35e25e203ac37b079a1014216899b077a44c45848a47071e0e2403a850f00b210141e6838906c6075c32d847e961344c42978ec3174a155437b81010a25291e89883cd080a33e4132826304d2196c810847f818a11fa1dec42d077a266e04b80932256225c9d991ae885f0af431282b2885b0dec1e68405178a10bc216838f07123e9c1b280750a1e126c523442d86f62f1421783bd085910be00e809301324084287442da2620d0c1a2915b085e09a4810850f201e215a1dec37b079a10141de838704c609a468d43bd86f6130c1de8a5486f746e41bd83cd080a10b41c4838700ba098c32d896719da332415d899b10061cc40708b5908fa3b645844cc9880a0f342168387071201744b3913b1992196c4a181369a23196c4a14ced880a0f348dc837b085a0e1c1c4805d0cb6259c131812122761b442c38d170942031423f81d1031e3482216c3cd080a0d841b183bd12ce2d6432d8ced08fe0aec4cd87250e620374070842c99db0d841de84050696335c1e6865b19d910be1e68405071e33e41a1865b1a2110b623e85d716110dee1e6840506f6098c134842d07121b2c52a842f04ca332e074845589e219aa216c6d1070610b21bdc42f0dce0f34202838f23c21b34365836506c605e40a689671a2e2d641bd8ec508aa0d148ad92fb1996348222ac2b308fa0a0c10484549a4313c42874d1d850a0baa68dc6d128be127c5324d1782d2162a688d1e105720d8c1444d0b829a295267cc3cd23c20acc1b1873102f211f2584c17907121b343638fd680eb2c2403a461b8c36517a48cc91919f2133426b8e8a996f3db497849199d0a343c2688e8287c317b41f04005923232dc2668d53000a342c0db8d8487c338241f080389a1736342668d8e9a1300d42574d078152155267ccd110992344a67ac6210565331e6638cf299df44ac44b41d19f4e0742676c9430279339604c84f112cd335e2aa80d50a6622fc4b34ccf8b0a3d740738d749997295c3354cc999c222fa663ce4109a23912006c00d0ccd13d627a866486470c8c16a4bd78cce19a404c8978978b14bc1e04bc3807e00f4002447f85761cc423f43e581de087a13bc3e504ed2efe0be838e971b2e345df84db09aa341a5dfcd0d09ae39d24a1c943177d1eae11987ab16a52efe6868e7f09a239ea5d9c9d116362b8c5778ba8974b0f0470d8486974303847d74b8d9cfe342c26c8e72971334ec6cb8ee8970b0634214439990320e625bec08500c52dee8e48a8a862f472443e812f062d2dc62ac90d496d3104c42c81b527c12d9e4cb9355165d2d8e3a687bb06792d8615f93b096bf156c52b92ce95ff175457f4b5d899a34324f7cae10ce227ba18cc319051125de1b08976885f44ac217426ba25609aa3fdc0f90ff5004e28e8012843b03dc10e460d81de1832487c201121d268620089a096b316b4695485580ca2dc239ac06b0e690f9e1f3885487d303c41f4459d86121672546c09315191e862b087a089cf13442734589865616225aac0f5295900a60f48028802707a40094b5189b64ff25a0c0f1200108760f4821c834f509c0d34a79a38a29e259fce751cf6132473f4b2d8daa1b64958866f15c92ca60558db896231b9c3658b1114a92c9e057806286f7174c1bd4b11898618fa584c26900be0e3a578c3311fc1284e22284431425259e1e88a5512cd2b1e67785d314ed0c5e2528316958b4724896905d2359259e532803312cd0dee39286e306f52b0e5e7864517a925de1e883ff12ee4bda1dec269029a0ef24eac9d50c924ed24eac9d50c8a273a55ec0bd15c219145734a6f94de2b3a55acacd1492418c4be4a6fa0c625fa501c0bd159e193c56649ad8402405a4d5c7e7207526a636c86d715bd1e767e79067155d1c3e2c8879c834b069438742f5834a0bd42d386cd26090bd60d285a8829f0bd44ed4147829e09a41318146829f10347b5838f029e29520a3c40d028e29541c447058a561c121aec3fd06b926961a8813921b126060c0847c87cb0f946648d1709aa34724a1cd091a16134c73b49098daa1c22482c87d1515068e40f81a321bd0d263928b230692182c53b41559d4621a43f385df0a563a6494d81e902a9) (ReplayFast.packedGroup 6 0x14fe0c68a8a894313cc39d85ad01ae1dfc29f80df10d51126a0c9088866b0c1c22c833488170c2c7c9409d89e61cec3bf835f0a6602721ffc1750b150fee13b806487a33d947d28da6876744c490c8668871b13b40714387809a487200cc48f003221b20e8c6930d22038a0a6c72508721a5a0a3cbb913a208545a34005828e34740e88387028e102c002814d071907460e883d107f6052a1c6cce50f35072e33781ca86c70b341ff42a58152144a0a3c14711e20e1a0a3c2a519860a941e88146863f1b9447d43198942144a152c3d103a2009c1c382a5081644ec1fd834f025e356418c896716b20c7c3378bd317362bac5d783630bca1b7c35c431f968e2c6c4e88ba917720c7c87e943a870f07440a5436393ae2c7c40d8aeb0e262eba18fcb1b15c60c7c5d442dd81c62bfc224861c84fb344403242659bce2f42029c27d0502014a0e8c2dd054a099420580051ab20d8c34581d1070e0fec45f8d0a83a30b74152800506c61a2c3ca85ed0dc2356420582650da222fc0e88cb305260bfc058838d258600e20e8c2dd054a00141b1868b0f2a356420582650da20ab414d82ff01622c440e8436385ba0a94205826507a20e1c1fd83630cb60eca2d4c6910cc9160e2c1866c8487010412143b792f2332c01c41ed83da038a1d8c6e5088e0a041db42dd85ba34941d8449f8a7e1dfa23fc0a50cde19cc0c68a2487630b7405e86f310d21f9c013838b0762104422e847f0b320854206c5f9139d0b761e8849f05ba051e20685b11282051a16ec00505ba1b84013868b0bda127c53e86370c821bcc42f87cf0cce0afc1c584f50b523a7c4f742dd804e127c16e45c595c2192456f44f58b8a19bc33989fe85bb17ac27a86f110be21a41c587cf0b521f9c2cc82dd13dd17ae1c585a90b890b762098e9f1daa116c10a82dd12ad17164fe8671163116a6337867308fe27fc76a89f089eb1b5c36c8adf0dae1b643378ae6893f001436883612256268c4bb447f814a0854041438b88fe19c41c5447f941a19bc504444d8b6213cc8f487a0880b1584a0a43ff87f2098c23143e1a40a13cc3bf438b8ce62d121c2cbc917a50e062ff8bce86ff21c422785b30cea18ca1bdc6730cde28f2134c3f308a6098e1f9820107f1072e3398a1c800b0f4400241539a2a3a1c26b8e8e828b043485f926f069904f65188671179903a6058803881a719bc57640c58b32020e339866f1455018e2fa80d2800b0314031837f04d20e14205840d07fe009c36880e9000a426425786c31995001609b9461093e1134041900f01860e246be835f0216041c0d68005014a39b44e689d30cee273a074c37f04d2098c36881d08107072c1f04063828a0e2c1b186cb018a1bfc8d7840b081a0ffc01380e90106018c27a80530cce4bf42024063818a103420586ff235e05141c580e901061b441ff86c70d9a1b2c13f84f31a620d8c1a7802700c5020e028805501060e22031c13d28c21bfc8d7844d00c6016c0a98b1305aa3b341c7866682a735440c38153014a27446c5897c814b19bc33c406389da018c05284ff08fe246407192fd085d05160be80c50702009c37f83ff081a102c0a6814506f646bc4bc82b325fa014c2d480370eb50dee74e837a8b0f13ec332437b8dfe0dec5eb832700190e2637f93830a290e0601380c507fe04f41c0812f089a102c1c486d10b0e04f22d4d15b069a043428a45878bda1b9c2c3945f02fa184c48c8ce1071d034e0698978893f44c44cd849f097e1dfa2b3c4d909b63a1227ac35f215613d419382b28947067c2d7856709f216a224ec0e11e950f8624e83e11d061354745449d9d1a28ec7474147828e0f6e2f98cca818b009c06287271aa90d7e06680cf0d31072e1548918818b0d7c8958977117e03141af912b12ee0d84368917b06be44ac4bb80c5093a072c9de802706be44ac4bb80c50da20d8401a90bd0c5a14f42e280dd0d3106961688454818b072c1af912b12ee009c18c88f1018a1b0c98984a50da61b4497b8037024200d41b08abf0af206949de85c4834b009c1af912b12ee00dc0e592f7025e3b6c12888f10632069445f867507b617ac6f884a30e210f6e1ed8571102e3a9c3268a3f17a11936384870715ae2cec2db8e5f15b90f6e5c583db170616dc5cf45eb8dda217c42e883d10323a9c2b8864d170e17ac5ca464d8ce6181c2f28a1a83970c6467240c5a2564bdc01b812106c21b4425084971a2e0314982913303961c02251c64d0ca62e3a1edcb8b136e2ccc5cf884f15a10ece0be82b8871f33d415e435f804e0d7c13283fb063244ec6ac896706c6291c59486cb0d9a339422a88bf19ae0afc2519021094a19d4097813d07121b1c1a786cd02d2162c2d983b314ca0f6c42f8b2d071e1bb2532c653089e19bc5d88b9d1e9a2bb2251c4a30a1e1c5475882ed05690e2657a92ed0712194c2548571103a219c59686ec87b71f3c40c83db0ae22c121c7c6551d462b821c4d43f258a106420e8aac863309a48c942b9857a0c6415c435f871e09a41318ce50b2e1b2c2f985ed071229940a280d3812e034c1af4a47879a2d640168a648b2f19ac1918664871f0e3c0a683870d9a1b1c36586d119ca09fa1dec3bd0b2d28fe3398a3e9477132474343e1899e132c74240e986c2295407483e09337131c90c913101c209324c0c0dd0196)) (q (ReplayFast.packedGroup 6 0x11f42c591450cd2235c0ec84c102860eda23fc0d30b6210241be86c90bda445457486ef0736217a0ccc5b109e606642d3439b95d2034c5238823103219cc1cd845f8d5219bc302866c86fb19cc1be442788124a3a1cdc9f913f6280442689f686fb19bc27a89f10bde28f21bdc40907a61b4a185c65314c50be633989f684bf0744a094193831a46b2069c00501a5062e252860681a70e64069413f88020b34107868f08aa064a069c66f01a6097c0c5813f1f5609440a786d90dde217c3df86730c39097e337813f0db21bbc42f87cf05f2062c929813904be2cc45b48dd285f3062c09f86d904be1bbc3398fab10be09543e786d90cde1e9c4c68e9f08264f8439e80f51f1d08e6128814e831704fc36c825f0dde21a4069818b0ece19bc33988cb14d2279c166814f08aa2a4c22f819386de1ee20c5c25f027e1d9c36c86ef10be1f3c3378a6914ba1ebc29f8858829f100416683e3016202ac22a8093148a29e41318a1303a213b4334413f85f219bc53740d384be04fc069814f03163eac128820f06f5062e12f813f01a6053c36c825f0dde21743e38351073a19cc43487e71d4e3eac128820f032619bc50688af0315083e20082cd0a120f8c22a80930162291453c849d1231064e33986d90dde21a43f3885d0f8e3a9c4ac8952829f1b6437788690fce2174753814f14b61b6437788690fce21747538a470cde0b5c53488c9118e062e6ae929b1cbe26748f3414f92c225cc4b7929b1cbe4994198867512da4d8c4a740d381a6097c09f82f90c7208e47ea885f10d21efc3f389f1029e19bc09c8ace829f0de41be834f04a2264a09fc25f08fe0b5c0a7830b0db20d4492986ef10be217443487cf1d4e1f1c3f38193027e2da45ad86d9073a4a6c72f91e71aba3bcc07a83050a56083c33788e71ec104fe36c86ef10be21743e39253027e062c3378b4c83171f3c1a886d9083e4ec47e1922f0736369c0c593970f59064e12f86d90dde21a43f3885d0f8e3a9c42f87cf1f560b5c213922f0cf2117422d80f50b063a7c42490c31b92064a2c1c991131a22142c146798db21bbc42e8ea7133e26144ee89988617053c18586391a92034c4e68fd48c7319bc4bf430b84be08e63378aba829f11fc16b825f1b6a1bbc42f885d10d21f3c75387c70fce0be40a786390cf23a7c42c841326960d6478c845d08b601ac11c830b01ea1d7c33d818d0cde2a2a33dc97312de19ec72f46798cde297231cc4f30f5e297453092b5110219e20a7ca6d14a2276c0a785ef031218e223fc25f0ada1bbc42f885d10d21efc3e78ea70f8e1f9c23f86732606254492989df12b24d545b489f692b3256c44189590b0749942c149df942227d450589dd8bda17ba4a8c9f312a227b45c489ea88ff097c2b686ef10d21f9c42f87cf13ba27f40a789df08fe21624fec7cf07161ebc4efca5d13be2aac53049dd9486293c5258a4115e227724f1cefb0a22276605884ae829f053c5364269859a09a24c1c9e124f6278a329c2d314f117fe2d986328adb1b5436c8a3e84bf097c1ccc653001d097e0028a570732101c12f872514fa19bc2b686d914dd15b6203825f0e4a19bc37785ff10be374c3df87cf1f9e09441a28b2313fa0bda12fc9d90ada260c12f8faa93b315b43378b9d2562276409c85fe9307260c3168ad28733295c2038a650e4a0e6453ec43112090e66532866f1502292c52e86d90dde217c1cc8689151529962b68a5b8cde2a9a52bca470ce619bc50e862d12b1291e337867313cd28fe33989f2910319d4868471191021c448f6494189e6035c4d086c9128115b6002856d1faa219c41b885f104620643e787bf14ae28fc337840714763eac7878251068a142417b8b611ba528ee4b78a8b150228ec549456d948e295c2798fd510be20643df866f14b61b2406b85ef14ba374c2b64a5b9faa2174753885f0f9e1b549ab9115031216cc7e1870b197e104433a81a1131a29748318b0694af19bc4bf8a4b0c5a2b3a523c9f1147f3f5442f87bf0ce619bc30e89e693e319cc33789f0947747248d681b52259286e39d91150cea4b4a2f7cfd510be1f3c8e693b10cea17ba347c2cd26c61a3c134424f86da093a4fec4112701273642f88690f7e1f3c3f38b88936f104412ec36704b9268e1b38993a1f23cbc284498782720df4302900892ef17b454345c5857e4b1a2c1cfab06a24ad488f929b083a3574779867b03e644f49f044f78b9e13dc2c142e9817a17120e1c2e903851ed640287b492cf28f48538aec908f0d2c1a18d2d01c5093e2fa824e81a3007c068401b881e006a23dc5f308f506962f981a488ab17cc22a4705a336211a1a4c4070691092618a8704834703dc12440d181a2068a4a0c993130d0f9e04a83e68093078c024491981fe2a322e9c6e30ba63942482c2cd1a4633ea47dc2cd134250940d08539160123c616690fb0a0213a4006486b86124aaa13bc277030a2cfa40dc5e516e1205e40b91248fab295c3ea481795fe1e86223828125991c4e20183670336050c0ae8eaf02591c4633a935a8dbf2e0415f8e948da708a424346b982ca061a215c3670856496233cca6114b64994528466d943a21f4512464d920a2a02316c139238e36dc376461d943a4d544ac45ff9e6e49441a98ab08adb3c3c1bc856d159d17ae5bd8a808b1746849d292fb08f9) (ReplayFast.packedGroup 6 0x1b2c35e86c3058e4d5c4128a9505fd088e1648ee5237608ac11186bd03a21cea0eec1dd057e3a42228c19f059a11423d8c3530de632e470c87b110d126560028a7e86233ba43de8fb106a6103c1ad87ff057e0cac1ef8e01031208341884993882604d22b4c0bd10e106760ce856926ad00660368091003126466e58aa4904b16c496789bb0b4511462288cfe8f6309443f38ada826b04d40978ee90f7a1efc7d887e1104a423a09ac5b10166103c8a381dd041a04d22ddc5bb0f610f9e20390f9059a06844d08d2308aa1b1c1fb91550a7229ec76383e684d709a487c832904d5242e077908491274bb40418af4864f0c9c74e800c9123104420c87af14b11f4643f89e48c87190c54e46158dae185481341d595d6075457041ed8c5607b231ec03914a64a922f8cd81112219bc449443d8dc6394200dcb77087a269c0078d25003510f621e85f116d9181e7268ee88be306cc5bb80d300ca02f45bc8fd510be26445ab443d800a29d200dc06516f21b5405e86ef10be10f400d8b72887b019405e8b790daa1bbc42f8b6d14ea19cc50b890b0bda02cc3e88251257218f457e812f0f5e1f5c3c289cb228d006e5b685e500ca2de453a8673142e02f441e87d104a24ae42f8863d0c0e2bf41a7812f094a43e421e801a8fa302cc032835b07c60afc6f287d0932320643df89868c8b106432282111c7619cc22788710e7a03d40f4830f0cee41024c2cbc32055260e03680910a423e7a4bfcb45139e08545db496d92ae28a410a8a088b03160476e4967847e001413644a188021c9421884e9120902762d684a10139192e88c86cb01ad171635a85c50c9525961e9913e8e23217c42e88231d4e1c424b0c0eb082d256628c8f9687db0fb48b145278ed61fcc293944711bd159e16382fc82a7054c2b38d1309aa343a4a9d30f2445254600f8d08929f14ac2948e78927f07c47ae49238cd224662998698920f1bdc6c148578cde2c1231fc8570c7d23ee72085271c8d236605e844e825b04b44bd48cb927e3f8c17d47498b6e1d22457c5b71e2e4722440c5330efd19e61b5867890f316b42799284832704e479081928c27176c43c8e1489df17b468c84ee86c7274c54f813917290cce2f9833306c5139e3458612821f02ac087436986ce43e43699119087a0da4478834712c90da62f9819b12f21ee405683e283fb123c273416782ce07f4122912284b70da412d4827868a052a321caa50c862a8a40dc409045207e23d7c36721f11d9e6be85fd1a0e3bea369c367088243e212dc26104b51aa688a84f307c11a3e14290c68cf713b412644b386d212ca33cc565209519b601e92428b3715842cd46538d9a209a2b6c055095d13c6257875b2505128e2d880af1bbd127e136823f20f9117e25183da87c3127c332439989e200e2041c39901050df62e684ae85eb48f417a40838c3a034c0d986790e4e020c16b80b31d76194c60289070d1e2faa041c67901a6020c2f6866d05ea0df2041c61d0cf215b439380d30b6219b427983e10ac24b6435e85b30e0223642a08ef701050bd6201845f0d920bd2336c66d001d19e606985b1235e19e420780b30cf61a2c9e6879b0f2a22fc16384ed0e0a050c0a480388cf7196c33d868f830205f48a3467b81660b5c32986388cf3003c344866d8de6217c40c866f0ce6289493d8a1c8ca7060c0bf91468c7334342248d768c3b00140ea44c18ac21cfa0eac39903a912761a2849d098109c611485b101664eac04a84090e4a09c48ca843b1d7a121c2c585ef068117f607084ed0a7e09322f7c5cf2669162e2d885838812106c9d5814325e914fe276853328ad075606981d506f614fa164c5b1237610243928df31dca1b041648eb71d7a02cc8a393ab023a162c2c184828b174bd439d871922290b26392840908624a548c5918105921c721bdc725068a0dea29fc0d30452075429f80d30b1610ec423834b0862225c3928eb704bd162e0ea872506f6034a29fc1d50a7e034a2c1cdf30e3e1c74101831d1366248c756453f88121c9494741d581a608a406981d5016616c49d5853f1f9a0d148f5453f89820752274c8fb0f0913061a2895c893b3f348f5447f820e3d0a236c8bf0cce0b4c01c439b89d20e320fcc1492505075606982290736034c2d8840903aa1b2c35e8eb70bea17b4401847f08da11940fc885104d907e60fc82b488ff102436593070bea17cc0048a6308fe017c20d447f8bea17cc36585b10bfa0024331851288bf13cc95641d58736034c2d8840905ea07540cb81d9025e034c379885f1032208c33785eb12ce19cc50e8a2b109a28920eac3d301a610241cd82f50b621bcc42f88190ce6117c06680cf01523bfc1a580870e0a075423e812f02923f345eb800d001e0e3c4c182510c79117e1cd86730de6217c40c885d01a6427c1e9840905ea0e3433a84e9148e117c23e8411089e28fc5138a391036287a22fcec7005619bc2769457094a19b21c6c6670cca0b441c642f58b6213cc39d8d4b033e0bd44ca439b81a60e6c1be85ed15d21bc442f847f15d219cc27a8a471032117a23fc6c909e644549ab81c71fd61dda1cdc0d30b62102423f8ba106fa1b2435e86c30bda4e9457490830dde19a442f84f307350666279873b033213a43bf447f81a6109c37a94390b62102423f837d0d921b0c2fa85ed07a6))) (q (q (ReplayFast.packedGroup 6 0x2054256866f0a9d090e71c8e2104863f9c6cc459d892a44422beccf30222154c722457582223914001823f1c8203ec67980fd1bfa154e2bd860d1b6108fe2bb80038222391406780cb019a317c723851d000617646fe8103138e04246798d631c720494720823f0afa15d4595423f8492044472280e51c922ff43559168824b391c0928e430196033406781111c8a17646fe89c71ac6022c0818cf300ce042471c851d049208fc16d8e370cc2392c18486a30b3a36842de907f102508fe06580cd019e044472285d91bfa271c6b1810319e609248d54125822239142ec8dfd0196033406789c71ac6040c679851d091e09242728627100d000e723823f1c82000c6b181251bfa0d7e0818622824b022c03681111c8a147412480e5024a00a48344125824a0444722851d0492186c67981051c720c0c71b8737101e3e744d941259c96049471c81050c45068e1248626824b022c03681111c8a092418486a30ff6068c4078dfd1f6a040c4cf4003847e39040368e470492044472280ff01fa38e46fe80031c8602440928e4b06121a8c0d1412581f633cc0888e451c8e09241af81251c7d0d7e28e80431b65049672180fd1bfa07a407f8e3901f633cc0888e450492049471b83031b3a1824032835e824b016c72180fd1bfa03fc71c80fb02223914092824305de259a121ccf304863882092c1e900da0444722851d049203943a2874b0e9e04943c888150aa60cbc10f444b8cc2392a001c1111c8a147412480e50a9a03f46fe80fb19e60444722824901ca1b9c001423f9c8e112c11f8e4311ae358c373c0ff0dcd235e723844b047e390c30d8cf3020a1b9e71c83090606392c3308e368c4f3ed45fe4591902a153211fc1111c8a14741248737101e20347da88050ea608fc71c80ff020a267c6b1423f849204447228c5f060e0c241818e3d1c9638dc46b8d631b32388411f85911c7e01845fe8cf30206189c3738dfc8b2332ec6bc858d0b2206cc4878ddc8c4f033c06384930072131c77186272585235e12480fb19e233ca225c1111c8a391c28e844b1ac603ec07e873719e637f40888e450492039400147378492044472280e50a99000e033880f10163ed4014800300f5112e0888e451c8e147412480e5011615fc6d8806903e6112a311ccf30c3700f40888e450a3a09246d945a789ca390a225c83920d109260888e45019e031c62f88d70492392426d84d519e638fc08280fb0206015424985771c72358c6fe84c70afe15d472386ab0bb207a46d880690b4e0c1c18483031c7a392c71b862721820fac543844a8b4f0444722851d0116039439b444b860e38f43458f588493235c0888e45019e0924239861f1c7e169c898810501f6390c71c8d630cbe1d443f494c68493235c0888e4501ca033c0638c5f1c96147c4b08e47139638fc7608493152e182430d86230afe36c403481f3139a33cc1248e3901fe04246b18dfd0116176447a8d9100be4b0c588844b289e38f40d98315121523d60dd8f772689112e06580cd018e2914529844a849301a47238e4b0222391407280cb019a031c19586a313b6358c02d80fd148a294c6fe844b08fa38f487488f50491276e0888e451c961a8c1848e470a3e03940459479241527360888e450a3e039408280fb1c72358c184808b1eb6197a4e5c9611c8e0444722851f01ca135c679810501f6040c71c8d631bfa1a8c32f85d9253125862bb88d7822239140728cc71c82041407d810300da146c2678e391ac637f4724808b0cbe1d4c0938e4b06121d7410cc1e51049049e0828e390222391428d80fb1ac6197c3a887e9024e23ac7214127820a38e43308e37024e0862412c1731b61197e6cc821985523882088c101020e358c67990890cbe392c0838cf3021637f40808d63021a38e407287450e8e3ed43f487530222209446b8d910432391c4b089991c7e1364724861f125644c42448e43134f148c272499989261d6a4b0ccf300ce00f48f188fb00be258471b899912ce0b5c050421999e600f42bb91e300be36640508e2105ae0b6c4b38e368223042c6fe88250222272c7218219134d272e086810b1bfa041c32f8e4b104a044424d892b057508660858dfd104a03940868e390202358c0838cf311ae36443a587910e8a019c0658125060e0c0c71e8e37139608640d981b71bba04748c749cb821a38e40838cf30202358c196844891af1d1c2a2c75319bd0446720874b0f221d143b5865f1c96041c6798067021637f40808d63021a38e407289cb0a4223ec721857b1b6211c40ab8ddd0222235c2a28719036640dc71e49cb8e8a1fcc7da8961136638da4ddc1691b6126ce9b686611c85269e2bb8e46933f2ff4679499d87de38da4cccd991c41197e0858dfd0cbe20960f481e51c8e1f962bd8db08cbf197c7208529021a38e4184810719e604046b1803d011603947fa46e799be364232fc10d1c720c240838cf30202358c01e808b021637f407285771c8e14ac0f48ff48b4f33cc7228cc709ae3b0471f422398461c020e6c4f30e761aa41f0877f0d7e169c29981cd0e01066627992cf08120bd411192ff059214cc0598d7d033a48c432f80c90efe0b2c3738199152a009c1b8419989e61f9496780b30ffe33ac0eb89bb0331197e36586c30bea197c54a835a859302cc6be819d09e61cec3ca86690d92) (ReplayFast.packedGroup 6 0x27e28d80ed008a123c445809e818f06046fe81731b62079472280491b2215dc72385d90c3100a67228e3f0052132406340299c8a38fc0248d91008a00a4063c0c71c8100a66bc87550fde00a424587d28053146c01440c781da01246c88045017715dc723801527de1db2014c4c9005100560248d910afe50246d840038092364400180bb0aee15fc7238db103e64bc43b68edf0ea61d2c5fe8cf30302040a001c00309f63912001c003019633ca001c1b7002a000c6fe4015809236440dd80c6800739040db80ed00923644022807b0e9e205428d87450fe612d400a80030fee3b7c28d809900923644000860d27d2237c6fe8e3d1c8e09e44e0831b1c9640e471c40cb8a06358c0db8e410a3601246c8818102e637f46d88cdf03ca032c3a841b78a8201246c88cc70a0606046b18dfd02e6337c6d8875503531dbc9a240bb8aee125472381a90ada02ea0d4c53509f6140c7228d6301da14742ba808b00923644000811303e63dc497883010eda23e43a9810399be37f205dccf30092364401f8ddd09f6140c72281031ac603b46d881b90176027a0d1c0491b2205b69a285450ed905a6000855482af4d146d841278092364403e84591ac6087c28184630f1504960c08cf282234f948038958820715fc66340fb97fa039c85640cb8fe61dac25a801502ad031e07b803d215d02ee86b847081430e0c66d4049814238fc0be8cf3008605e46fe80ef02d236c4024807b0e8a1dac05d8d2e8093028471f80010092478c75f8e4481770e441b240a38cde006a050c17d1332390467980a11c8a33cc2838d6309f6390c290848f02da4222050c9991c8205e46fe860d1375012626b817d19e5011e1718448805303b43ac809e800705bc6d840018002358c07d8cf300ce03fc71c81271c8e02846fe81e9022239142ec80bb0a3a000c12480e50196011c71b802905ae3ffc19a87450e961d3c71e8791102a0fb410f88731bba0cbc3c0404780ce07a428e84171f6a3ffa014c0011ac603ec679806701fe38e40938e47014237f40f481111c8a176428e80030d961b1c36680e5019a317c12582d5079e0fac6ee8e3d011a11647ba4001824e391c0508dfd022239142ec851d04920394045854d101a202c40887530f22012410e809f0002011c01e80291c4233cc1508e39065a028a024c0c71b2202846fe80bb019606cc0db8048818f044472281271c8e02846fe85d90a3a0924072804503764a2c04f40a1824e391c00180cf019603344e381091ac638e40638d91024a1dec05082d705b608fc71b8ddd03de092c16a81b9022a41da050c1250eaa032c06680cf138e358c0818cf3007a039405041258196033406789c71ac6040c0d18cf2818f02ec0938e47038a37740f78003018e090406580cd019e271c6b1808b020633cc01e81091c72044472281271c8e14741248bfd199e1d1c18383030ea638f471b83eb05aa0b5c42540c78196033406789c71ac6040c67981091c7209247108bfd05c6506205dc58d024a02ec6ee80c71ac606dc0dc8dfd1b22040c08481a900ba0aca0d4c0030b1a049405d8ddd018e358c0dc8d91023e0d52063c12700061b342c680bb0b56377409281b3018e03f46fe81b51b22047c02b945109f2295205dc1250366044472281271c8e147400180cb02521dcc0d48e3d07e207d471b80bb1ac603ec07f80fd19e638e46fe8d010bb211643c883e48177000c09281b30ee638f409480cb03520fc471b81271c8e07d40888e450a3a039405d8e39020a33cc03381a3295502ee0018125036604a406581a907e238dc04787731c7a0c340938e4703ea044472280e506be33cc0818dfd0bb2153c05d435f822239140938e470a3a092401e8584824b09242568d630aa637f40818cf306be04940b78db10afa4eb42bc8ddc8afb189c3bd4579821238e40818cf3049208fc42d4125824e04947208e4703e615d62bf8db086bf154c6fe84ad1ac6049c1af8e468aa7049c72381e9022239142ec80e50436153e0938e47022239142ec851d049203942c88792895b044472281271c8e147407280fd1bfa17640f485c3105e1e4c10d44639c8602445aa423f80061b2c36386cd019a317c16b82db047d049e0888e45024e146c121c5771c8108fe1e78e36824f000c0888e45048615dc2bd8e411b62049c679823f0fee37f476f84711bba089c3b941279c82000c363824901ca033c0668105020638e46fe81e500220c247258719024e425a1aac1b3000a0542121ce3d018e033c06683551bfa28dc71c83070486358c0818cf3007a022c12480e50af624fc6d843559c7a092407281e706aa33cc0828e39060e15dc2bd8e41002236c21aac111047e3912121c1111c8a03ec07e8cf31bfa08fe2bb85531c8101262318ddc8007000c11f8e410aea358c12184ad1c7e044472281051c7209240248e4b0d46006a024c06d0222391428d83551c7a01246734355820637f40828e39011609240888e4501ca0c1c0f38b5520221d44355865f1c910126124858d009237742cf83551c8501260818dfd009204542a744ad8486000c62f84ac8a9f05f46c844ad80aa15e484c42438aea358c0888e45047e39040018249019e032c06680c719e615f46fe8a37048612b471f859d1c8601942eb858d06a912b60888e450a360924072848b17fa00f43a3874f0fda)) (q (ReplayFast.packedGroup 6 0x19cc4f3800b01b6129432685610d521af478640db950203b42608a3a813729a454092af01061bac550902710be208c40c809b0d121934252867313ce03b406d896e81972a6c7bd86f310be20642f680f7094a19342b08acb019503de5408a9b0de6219c41b885f1032006c89484a90aae1cfc32640ed813e02cc6be8a8a81cf156438840cb94362a9a04dc09b10be1bcc75180bd1495026e54086891516026c40c8823013e032a04dc7030dee1c94549868914d225bc10a88c711922a2c0738391017a1bcc900885f10ce21a43c18819106e1f9c326925f1e4a118425285410a3a03e42dc83070a2a1d8c04d87db170a06fa073c0831535036e10a92010de610440a088668197291c54d40c7833a13cc3bb92cf089a02bc4bc83b7059e0322060c4e301ad02e61e98271017102ee9f38dcf138902e620382290b6202cc24e81da816f16c48cd82c90f9a445204fc559062d01a62ab9114809b1f3c024c5b1081e02cc0ee835a808b02f47ea88690fce3e6446c403f806e008c1364029a816190a00ac41911b1004e2d7845080232b1c21e4003819a0c74a024001809236440098cf3007e000c0008e4501e615dc7238499002900060008ebf000700446fe816f002636c472080031c8601246c88cf3007e00a4022936c805301246c88db10226000c7218e41091e148466380291c8e237c23c876c808b1fe43fe8edf0e9e02dc9784013802206046fe4011802201a404f40118022011472285d901ee000c721852303d202440248d9101723e7c3ae90850ede3e8c0d981b51bba004c06392351b61004e0268e3f0926004c0608db08027000402280131ac6013471f805b016a0b5c04981231c3e432401c81a707aa0fbc11882c11c6d02e605c8db1017615fc063c0451c82031c0b98cc6818f000c721848f1f3a01144748e44817701140098d63009a38fc02d8093002239142ec80f703d216cc0018e4300923644000878f101e086c10f8ed3036606d419780b50a16377471c82ed05e6048c70f87d5244e168a05cc0450026358c0268e3f00b6004472285d901ee07a40248d91000202e471c80bb01821db43b787970f1e086c0d980b501b63e9c16b8e371c4208d483240c180924d146c840bb8092364402280111c8a176407b80031c86148c05d40b98092364400880451c8a176407b80031c86148c05c80bb8aa206a440740b9809236440898011008a39142ec80f703d20cbc10f878f0ede237a026c045002239142ec80f70006390c29181e9012201246c8848d022233cc02684d5099239247208173055e36c471c806910d61c54725404d800a013407b854d101e20443f787910956086c09c8a70813f019c05d8db0808b02e404f801103d2000c72180491b22032c72080451306031c3b780c08197000475f40c7817200440f480031c8601144c18f9d26d903068f1817302ad011604f8e3f0006390c00885230092364407780f519e638e40b982af1b62392408984cb008902e605c80491b22027c71f804d0006390c0608db1018e33cc2bf8e4123c612e2063c8250183000c721809f1c7e12340248d910022148c9a2876d100a000c2d3409f818236c40d1809e8183000c72180110a4607a404880491b2205cc679803f01de03046ee81ff018e16340d88ff5012a000418080e30a66392c18a830f133a38f2063c57f1c8205cc67980491b22000c72185470e8a1fa443640c199e601246c880031c861c3c00840bb82e633ca04fc5071ac5004672380031c8602440248d910aee390403685210022027c7228013198e13242678d63043238fc72482af055205cc71c8e211b62044c05d8e3d19a2392c18483a0817703dc0018e430122049c2a4886f16aa1eca04fce470053000476840118022391a009c0491b2206ec01440118aee39040018e43009236442bd936d019636c2001c0031ac6027c6fe80491b2206ec014852d02d1000e04f8dfd01ce391c0f484ff1c8a027c6fe80e71c8e176406080111c8203dc28280031c7e317c06381b3043e115c05d80150e8a1dd49f2882f19e6004c028870300163ea2073c0110485031e04f8dfd01ee391c06085d9043500460248d91013e37f40088ddd03c6023407680e709fe39140018e3f0132000407d830101c608240638e3c81f7132428d848b00da03dc026883920221fac3e9401181da039c27f8e45000638fc264851b013e37f407b80990002080c07183010af636c40f2801081db13fc72280031c7e132428d809f1bfa03dc72385d90a9a203c7ce8cd281cf13fc72280031c7e132428d809f1bfa03dc0248d910a6e13ac72380c103d2176410d854d036606d44058ddd0a4e387c6d840cb9dc24d12060c0bb0f15027e04f8d6309fe0302063c31508960c32060ce45000638fc05d874527ca049205dc0031c7e1fcc3b58cd31c8215dc00a8e46813f060404d808b000638fc0248d91000233cc073809f0372377405d8535093615dc2bf88f91c8e36c41808015022607cc76f8f710e9614ac7e58e4b1256392205dccf3000638fc0248d911c82478c3c387450fe61dac84d80c111f64bc43f2409f99e6039c0248d91000638fc026809f23c603ea04fc0491b22000c71f804d0175011646f87750ffa426a001c5030006358a014ce4501da01246c880450052251c6794029805239140248d91018e390404f80031c85) (q (ReplayFast.packedGroup 6 0x2cc43388a048943291c4f2867101350be617c8b04893b24a44544499829a1a2c8c193ce892b1af4a07401b80361cca246c01b0c89055600d81548917006c842447980361da2231c01b22790fa600d83e888a3006c5aa408180360202226c01b1fe9112e00d87348867006c7ae44178036476a1d0c01b0741105600d920a87ef006c91443ef80363dc21f6c01b0e510fae00d876487cf006c3b043e580363e7a1eec01b0ec50f3e00d872e8757006c7b343a380363e221ccc01b1f0d0e0e00d8f6086ff006c7c2436580363d8a1b0ce7516ba39ea1afd0ff1e190d569e783848673386c23e432f97a227445dc83dd16350c6e4df906317010c5e5bf906313790c365128673174d0ba6032827485bf10c413cc72516450236218808d12d20f9a10ec0491e462b22101c66f031719c451140ff800a19bc54440c38d6e39a205ace250b120b7c7134091857a0ba41d5408f843a2b8a046c43108121c9425082cd19f6068405383f704060742045c12f0091022688580c3016a438407f848280370c3400d885f026e006c42f830d1d46062a00dc0050636022c186808d04a2024404780890da6006c48e4089811a094418d808f0112115c10fc14f041d023e046825101221f3c45d8cfd11b50236046808f0f7e0cba047c31b01161efc18686d30036087c75088ce811b022c186808f0f9e1efc044808d04f1023e047821e81230244046882321d60c6c045808908ae0c341b28339062e249c00d820e86730c6c0a78365062d09e619c885919fa09e219cc8b920ce2342047c7cf0f7e023404786b107be0ddc45c432f861a020c1af41cf89da14fc332418b861a020c46a408b8f9e0c6c04581cf11b625040c58914839f33f4197418b81160c6c43487e7121a0cbc41187bf011a02441bf82511cce0dda045c31b10d21f9c4118783061a0234048808b011e43ac1c1818b123e00140e7831722060b340418889017a02cc8f58d6b055a359a0c5c2510316001419c418b928213cc3e787bf107a0c341b9837706c20d5404186b5257e02f40c543838122023441190eb06ca247c1bf8005039d0dfe186808906e60c5c4d1808286cb1f3c1868091011613cc4a0800506aa0ce41b0808301661ffc05e8d7f055a35ca19cc30d11860cb6337809a86370c6c196831b0ce60ce4048808d104643ac45187cf0f06022c67e910311320bd4441432d8ce6227a13cc005116d0226186832d04f218740448ea311a909e6186813701130cb442f87cf011209e21b0c7cf0f0602340458cfd06c10d7e46a906711850d5668188c2862f208c3e7808d0122073c1aa8cfd062d0d5641187cf11b633f40e74279861a24cc07d88e719fa09e218bd0eb11b9073e046809106bd022642f87cf065a0c341aa861d062e0d943928005080e02244618cfd11c610c425082cd120a50940e780f686cb217c18b830d0c3a217475387cf0112235449e86d90706238c166837f06ca104405984e886cb1c246e483648707023404790ec86ff223c42f8783011a022c00288c3220624521b2c675279e24ba1b0d10311090c5e186861d062d0d7e45d90eb11790d56196866f10be1f3c00288c319fa10ac4714339800a225219acf231fc10cbe00288ba865b23cc33788ee81af4464166836f07ee1114088406380c6035a18dc8ab0ce224ca18bc67111550c3649b866f129109ae1b0826a85e716c4a2b8515015e0b6a176c4330d3509c613881a285d30adc1d182bc85cf0ddc0f142db81320e6216ac37703450b164988093012e025416288b311350b26392834b1a3d090612086e314f600443498afe85833064380405b895e016c17f40a3949204e44be400f8146003a13cc00503c509c6774815884d32af432782e884973f3c0ac42498cde2cda121d353036a3ba2120c0cf01aa1a44008423f83361154908897914f226b433342358a92184a10fc0bd0ddd087619c8f0e84371b64925416783f6059a08fc3cb0f41028608f80a0843316b42f741ff879612ca068c03301a1078e04d8aa4800f1a3400341dd8796205a031c5ed00c5073609c8559031a2be49b3911c832b10642e24137817a1bca00dc0bd1fa9003e5b7800f1582006c0e68afa8037215436a800f158202f4377885f0f9e006c592802714e64ae47178251025e04dc66a400f8722003a09bc049026d006e00d800f801e2dba00dc00514e6215400d813703ba2bec20c819516dd077600d87af03ba2dba0e6c01b06ce07340eec855017a1b54377885d1d4e10442278dc90cea2dac33893631429073687c8136832b215436a80bd089e1bbc33a867710be2dac3e78194837718b49f341b98c021eba0dbc8191046027a0d4c94d02b1069e200826883472a4c3378a90833b1a2c45f41699df604046be4157a4221af41c6414197b210645a5412985124aa2093cbf9024b328c2668c9a8223074448041038e4a48ca04ec1cd013903ee215861c81ef1c0436083f281db17246a540db8b423a92065c21726ba178205bc18d1e4a085487885b50b721174230841505ce433204dca9301962a0454d8aa1204e217c4338819106e026c09785710b3617aa04dc09b15364abc0418aa1204e219c41b885f1046206433989e7016e32d455340b7801610ac06d84a50c9a15849ab837f016e21e4094841124b1026e54d8aa1204e219c41b885f1046206404d8aa70e4e) (ReplayFast.packedGroup 6 0xb6c1448f05199a041c95440a78b62066c04a8403047e0b4c1f882c5007102661668403014e0bf43c2834704ce02b4325809901ad02b61668403014e0bf41338785068e025406e40a78806024c05380ad01ae03760cd81970221007e34480dd012e020c008801f046e2ae412188a4803f097c06e809701060014207801f038a217c75186f1149209a450191c7000e04bc2d880b30e09071612f80dd012e020c0088005038a1f8c4308ea3049a280a0e2c0830432071212fc0dd012e020c00880050de6217c43487e7038a090c10cc219049b06dc56a4243836e090a10cc7bf15ee06dc54441c58f7e020c11b8acd15ee29fa06ec0dd0c820f0c00b40dd800a004404b8083094213d41c58cb90de60d4c42f885d10d238643e787c70fce012c06e86d913dd037608789ee803f001404b8693019a071407086e30b6222fc1268321059e1c7439186f50df216cc00f83c309ce19042c08371244a03141068f72803f001404b8693019a071412682cf04be165c27186e306421c8c2d9871d0df21bd410c85b1010626a400f82db0aca1b3c912820d04e2037406286b3084909c677a8a2084bf1b8c349824d06421c7437a85b1019a1b2c331855c849b025c04180050d2603340e293cd0cce178c11580dd81ba09a45cc940b0ab23cca06ec08313521bbc25084f510ba1ce42ac80b4803f037400f8ead05e6196c02a932d03060ae210cc4a304d907163ca82c723d6156c1ad806119b1033607080cd0aa9025e04b83cb1141030e0e381c516f9025e008813710d21f9c42f8005012e08dc05a821910ae1efc33780c314fd086609b88690fce217c3df809b160e030e7e78af31dd102d605a8a1d0ce62e4205ac66f0bed025e002809703c6128409b885f036e1a2407f4097826e217c3e787bf000a030c1288097018a05640458270812f001400880c304a204dc43487e710be38740978097081e02cc0db9147159209348df856714be090c2ab8218812f00140088e1d025e030c12885b1026e217c40c83cb04be12942b58279012e024c6c380b523b109e609b885f103212942b5855707961b8c13c831f076209f452f80e3010e1ae213ec6910cf509e609b885f1032129443e86c10d9609fc27982030619097e1ed85b1265217f412f8a53010a2c9a12fc5b126520f2c18f83b114be038c23f86b8849b02f474440c3826e217c3df824b026e217c3df8fcf017a13d41bb840f0166030a124d3e724f62e8a121c249167108ae0c5830c829b299c5248f0714b1043e783883508164d2a081c831082620d44d88135143102d671280b5107635b2044c62d10fa26fa028c0df04bd0046008872500a210c4a14842704560902028c0110b620224028824d112e090411580a90b060b22044c37b0021014609b8867106e46f42d98011086e10243928cb5078e17a424091430939004600882df00a100460288243029a1c942038089020610f42ea85d300220d040878185090d0226121814d0ba60222121c14d0e4a090c7f5810b0e421c6c21c843b0d862adc2d4855484870144081814d045a00420f6c9cf013618b45c8414d80a20d1413e84fd00a232d40f68005029a14f489892191d821b8c28686fb0ead05360f6805104fa005c0a68279080e0194002871708d632341218b3e84fb0144392896484874e6c02dd11100b5040e8da9436811301440f68017080e09343928005078215548e08483020217a420882ff0c3a09444d483590dde3cd41fe4051811201441a58d2d04810146044861d0b3205340f6801701120014032810304860144250424387a61ab2028c61d13521bb442f87bf1fca0f6c4cd83d3128639fc0c080510a9223944e74103811218740f689a9002e1bb443388370a821784106895d049a022430e81ed1352001400b820d02061bb442f87cf0f7e10441ac83fd09ea090c84782e112ad022613e8089086e1a0c1e48338858b125c18c408984fa10dc34181ed029a1c9418e8023058a126c76080890a1d0c760a681ed0d0609f426382c5886e01941e3847d0302250a13ec4371df233dc16281ed029a10ac191831d06921b0436586830046131c67b8ce10cd609f40288055020a0e242f4427d84fa11d41fd4349a37a10dc34186e5040f081c315431d99ee0c7467082c5237a10dc34186e503da053419183db076e0ecc5298207296225441fd4207840e0ee2162ccf7086e053400e80310126026489a82c519c212bc28742c5878e0b120f6c1ed23ca0d220f6c1ed086205341e141ed8e4a1b848ff414d8cb647941a483d3073e053439289630d1619ec24c84ef0baa07b21acca49151225ac52c8359031a3efa1fecfcf1fa22aba126c24d06bf025404b8646849b0ff41af83d30b9e1744315872509e609341168a7703a2257a126c725227e11f421c871904990ff6392835f07fa1c7c21d891087fb1b1488a435f87fa1c941af8431126a1a441e984eb1a524652275c3d30c561ab21d5c233075513060fd929e87df07cc1f7443f826e4a82125c24b03450fd62008b130f1a23e41178953087e0fd225ac13710d21f9c433883710be20643df878304ea4b4425a81a314da29844b988cd097302dc43e44b59f9e2d3a259ce5f1aba14ac20e83510fce1f143a0845b08ba419c77980f503d2105a1eec0f90a3a0f72185c403061512b634586e10e4616cc3e593e68957))))) (q (q (q (ReplayFast.packedGroup 6 0x35e37e91bf1b0d033e4498c8281870b1c97e82fa816f04bc10e40a78b6e1564422409583ca006a044c6d5026e2174753885f0f7e02f47e78ce31c76005424682550b75021e2ac85b70d3d014693284b280432e4c004c00500a200843698087148e002401080510da6418c05a4009810e008402886d300120292043c021026e21a43f380510da6004400480050112021c2064089812a078a043c0c520c608dc5c889af143100860048021000a022400480d3000a004401089a900a21bc442f88690f7e1f9c043814f04ce0b34200825108aa29e420880a7016e00a452487a927c2299a05bd0671e2a2ae2053c0d312fa27547d5896a810f004400480d3000a00844d486f110d21f9c6a280a7010e17e2053c0d3012b1ea43e88a66810f021c831823710fe2862043d063042a08da028c011001200840028051010d022606981a327ce2b645db89c5176a04e43249252810f022404389d520c62e62043c08901a626a437780d310be1efc7f2801f0f3a21a43f3885d0f8e1f3c043823702062b32044c0d314b229243d48ed514cd021e06990631c3a007c3ce897d0186265a032c1a303762712028c00900a20944032809501120d7c0434089801201441288065012a1a4c22382810e760f2c05f408780121b8c0288251012a2d6404380bd000a02240494095826e217c3df800504960254053901f131619bc4c640a79312078a04ac011026e21a43f38867106e217c40c87bf0f0600147e781e301fe19bc43e896b118202dc5334093826e217c3df84a11f9e13d2044c3cb05ae099c3dc8a5307760c7c148828f01c602ac31c408780a202f4010800901be1a44276847b04fa16a427b866905ae1ee436481ad05de0f2c098865b02fa18e2032c13710be1efc008800500a20944125800900420192028c01100120084002805127ce019611b8087026e219c41b866f014e0192043c13710d21f9c42f87bf0f06217405e809b172e2e444da8b070dae179478a82151f9e37e439c83070382155c0df8189031a4d5c5c04051826e217c40c87bf017a002400280870d9a0d3c1b5887900a2026c6a282e70c0a0222028c009010e1b341b58879035e1b2c008813710d21f9c433883710be20643c180bd000a19bc3388051041a024c31681a31182299c54484b914b1024e3d38deb1389014608f83cb285602f401080090022001432d8e0f0f5218b44ab88fd00a20b72043c011001200141e58087012a00740168093096e05442f8408781ae17cc35e86c9017a008437183cb063e0ec406c8087019e077421690bb0dee1572043c5f30d92038c04383cb0042019432d84c712860af40c7912481b30f2c1d8831f0be613b4071808700ca196c263894309f60d8206bc0bd004250ac06b83cb0cb6323206bc13710be206437186cf0aae15ac25280bd004249e496a83cb02ca019432d863d28be02141b040c38096043a011c21524022c847b9402180ca002401080bd026e217c40c8023012e030c254866f15960222061c0970ce604dc42f87cf001219bc34585ed143a26d4369866715961b7c5834097800a0cb2011c021026e219c41b80650012004400280a70046068c3d48096814f0044004800527ce08dc4d88215012f17842a48d448047008409b885f10461f3c004868b0bda387409c802312ae1b4c333879b13160afc271908f08222c0c56585b321720c5a011c009000a19c46a240218012001406980230042017e56680a31c3900860118021000a004400480d30db21bc442f87bf012e017c6a2867112d9025e0698b6680bf0024069802300ca001436c86f110d21f9c42f87bf004211742088d45095a21fc9aa895680470014008800901a6068c3d48a4914ce1b648bb8b211de9008600280110012034c34585ed00ca25a4333879b057e138c0a68d450caa1bcc42f87bf0f9e208c3ce8fe506ea2b2c18b801f211e0f7c208818d160616cc85c89b0803f36ac4ba40098b62008400f8403004606741be819d000e17b42d891af080602b406b839b0aaa111400485148047008c04b801f0806008404c80110dc6017c5ba840301ae16c48d7865b015a029c01a836f06164a541fc88030886030c0ab834d071a1bd415b82b50d9205c40bd812c81af16c4054920d03b5030e2d881d10cc20a92053c5b1235e25e42368693014d02b61b6860e814f16c48d78979039e02b42aa82f280bf008c04b801f004216c48d7865b0132100c00885cd095e50f44a8847b034a22fc0568289069a0adc15a8a5f1ebd008e2d88021003e026420180051de212ec1364021814e008c010801f032e066c0cf80970132100c00880d90186015427880dd00be0b4422180d680bf008c278805f015e16c47658111000e1c12088c0210512196c08d40dd80221a4c3458ecb0251030e0cf80d90806030c0fc40d781ae199a06cc0af0b62065c0cd819f012a100c03084a310a2144c9068a6b03a20b44221838d01af1b2c13d40a7803e065c0cd8095012e026420180110dc600144bc80d90b6211b434581d10152029c37a8967093e03dc38c865b01ad03660088005012e020c00f8099012a066c4bc819708061b8c23686930d16074405480a7015a08c412782d3276e19ac38c80d91d960a4c14b841b191a04bc5cc8e1d2815036605480d7053631cc60280d91895035e35f801722620ffc64640ad8152) (ReplayFast.packedGroup 6 0x10e01e803f0006312462c8c4d060e003c0218c51099a313c27d850718a63004290804f184e05bc3db81e71871013e0018c49060e07c43db4043800631240788625085e311c0ba88a7184d00f637a86bb00861c7c01f80030dfa00f417f84ff01ad00f637a86bb00861c7c37d86fd007a013c07b8779008600fc00185550cb603940808bf918fe31646498caf181e32c40338041060e07d41718dba809f00f437a86bb00861c7c35e877f07b613ec007865b1336049a01ec043007e000c28b852f001e196c06e8bf918fe31646498caf007a03ac1718067060e07d47f940439fd6196c5fc803f18b2324c021804f188a15dc0f3800318fe0c1c0788ca300ee01ec219874d0a5214843dd8cb1194e1cac3308c70809f037c5f7804f17c9010e761865b007e31646498ca31fd62fe4020800318fe0c1c62281e70086148427d8ca680872fe40018c7f01e2113201fc0030d7a1aec37a86d1007e010c030902109f60a9c146863b01e60e1408285332856127c335877f05ae0b1c00b8ca3194e2fe463f8c6900da14840788305021a1c7c64989c3188a079c22c8364821b00fc02182a7051a1aec35e8061204218ec0798385020a1b44a1584fb093e19ac00b8bf905de303c634800318fe0c146518ca70a4242444048caf188a07a43db4105994a514a079c03f00860a3435d82a70d7a0184810863b09f6002406bc6bd11021992039c00302fe05d45ee8c17182a306c4698c12808700fc00782a701ae00fc15380f300e62fe4153828d008605d4619800318fe03c437d86fd0dea4af40c1902b04460e4c622407381e614bc01f82a7001e000c37e84d9002e0414146860917ce05d45ef83cb257a060c1e98bdd17c601cc5f68329201e155422981010012106c9ea84a927d903ce01f82a717de326c07981058d7a1aec3208017051a18da079c7151936005c146860902ea30bc0018c7718c20c1407892bd03064d0460e8c411dbe4d1201fc0f3190a2fac368911101ce00fc16b844881e72fac0798c8d09b2003a079cbeb008603cc1488001020a2fac0018c73191e15dc2bf8c8b185a14ac0f983e8820b1af435d829881e703cc5f58c87099a003a079c0030e2a0aec31880171919039e6428507180901de03b80cf0249037e0218041189d037604e850701af049c067c0cf03222fc2067c4cb09a62fba04ecc0f1812134c5ed402189b213545fa40038236033c0018293052e00845e2800305260a5c64680cf17d6321c015c4d3001d008608f800e8007033c001834300421af435d800f0056035406f84c501ce18ec15680dc8057000c36086fd005618ac423809c8057008400780cf00060f4c8078c890056047a067c00300421af435d829505560abc31d8c8d098a24c4315800f010a403c8108c8909aa3212001c11b00421b0437e86f501ae361c4c08003055a0a5c079810d028a039c85f8697019d03ce00182ad19120084001800f055e0a5c156802b854618245f58001189603cc2688ff9190e1d1430f8f7d2442323a001c0d70042361c4c08003069a04140728ecb0056046c37d86bd0d761bf437a800f023e0a4c31d92b30cea04a46228bf902223fe43a2857f02fe1dac6199345044504a60078129025a020c0a5412d979a2d1457080090bbe2f3a094c6510caa4f6208fcc8d1912136c5f540038d7a1aec0708002805726046c386bd0d76043401592e50699035e01080d70dea046c65e811f04120814496800f098604b410081fb03c21bec37e8bc5026205340a88c89058213540944151841208040fd86fb0dfa04bc0bb8c8b187e30d40a88c88829b003c37d86fd05563fec0bf814d17c22fd45f18bf717ba05462ec81b513923d5c4e2414d89b6310c6108c31196e151a098c6fb0dfa1bd46228c37186611c46468edf055605fc3a58bf90a8e088a096c0d70dea008408d8cbd023e08240fd82ad055e003c8078163030e24b464484c317d6135c094c75b1909047e19f8b170c16114a06bc11f0236008435e86bb0d821bd41568293053e0aac5d5863b01ae13140078b172782403c0b190f90aee060c10581291126054a094c6fd0d7e25442788879035d047e19f834700421bd408f853b15fe24c406b82a31919047e08d86c121f2033a08dc0210d820a1493540e78d7a1aec015863e8043196c010409da60e50e2010c09d104e1af40108017191a04441558bf900824bf40738ec7123214f429c8cab194607f465340e78d7a008404e801725fa0034646829318d20e146588665025202741c286bd1d8e32c43088ca322621dfa010c017013a0cac3688c8d053e039c0108a9d17722d1c1e58ae31c0a27440a586d1153a264c1ad82cd1635039e64682ab17f2044404e832b0da219bc5cd81e3252e2f045a5867308920f2c6078aeb016638144eb409d8236047ca018083026e002437d86bd0dea19bc5ea8bbd01ce02745d6411f802e32341e5811b002e002421f885d1d4e21a43688a99179632340968c6915be12cc5a1846919260e540ba8c32823745fc35e800925fa003408f86611962046c096c293191904a629a8537125a328c3088c691d3a0ea4646411f80121af497e83e10efe329c3328517123214f44968ca3091e1fd4651936d02e6503208dcc690c2244c4651411198b20a7c646410399562fe4007940d20e6135c64d40dd97d6036664484d1190d)) (q (ReplayFast.packedGroup 6 0x10626884d700822d441538c8527f6321a020c02b060a135c014803700060adc159865b008201dc627944b08e615dc0ba8c0118b6315c613851f03e61eda020c6090006501c01fd4a127ed00ae015800302fe31ca015c003182e00dc0018c7b17d2501c0018c7300561d143b581751856060c9a28c3c80573ff400193e518ee134463c849328961d6c4c24029805600dc00186d1008231ec0218cab005200fc0238061009e095c16c8bcd18de0cc474e83c7168d013e0018037005601040218cab008e0a3437e804f00ce0bda023c03700823222021c29b191101060158043008e010403382d7053601cc01f814a80e7000c63f8c5905b231c2020c04700560104033c3cb1d390106023829b0086000c01b8041280e00ac37e82f7009e31fc62c8c71020645bc658404f807e15ba023c043000600ac32d82bc80870104015803700060a340218c73051a0a44646803f05022d4411e8003280e1aac03382d700e632d4023804f05de320c60283070cd901ce16b86d10052094435e83bd001a0b3415f82ef163e301495d8b6317f9019e37d86d1271a341428a404f857e1b4401482510822013c220908d163d013e15f8b4b179a1b440148251077a4aec58f82cd22f9011e1468291191a1aac01f8b990da200a4140823d04a21af46368303008e10441d78c2d001a0e4437d86fd0e063e0458f8fcf1f661ef40c481eb023220841cc8cdd0a32147485c82e8808f31b435e86bb0d821bf437a83f3077e320c58f83d7028230d438f81b10b3e19aa021c02b0d7a3a749c98666808301041468bea808300ac0278bf9007e000c5f4803717ea1aac5e689450da200a407c86fd057a2f94023929704ae0bfc17b85031d3a2fcc1d283a90a322fb45ef830703e20e0a015c043005600dc03980670c4a18c46558cb1008231641468c8c80831a8c184804109ae326ca2581c1181d010602086a306120b949214067806e01cc0158067053601d203bd41718a901d606c800e80e700ac0394067a81a003a021c02b006e000c63f8c7b17d2189463c84d1001d00ae021800300560a3463940438086000c0158be9006e31ec26d8609189233a43a68285108601d2021c003005600dc3528c7a805700dc03380430d421aac6568631006e00ac64f404380ce00dc02140758cb2020c32b406198aa0a346444043801e008426984db193e325c8108631289601846568c0b00863152033c03717ea1aac0078021099e2fbc5f8944b204218c45ed806117f62f94021c309038100fe35e8009017a0c9c3c44037806e190401f8003001e0af415b8067019e05fc01ec0170c62010c35e803d002e0a1400780030df61bf417f81df00ee01d40418a2e80ef000c37e82ff001e1b440a586730caa3512033c03f000600dc32082b7002e0af4021800f0d7a13ec283806702fe01dc318866480ef1904001809d00ee01e45f48bed17ca01f45f140798006134c2248c7905c63142033c0370c8200fc00182bd056e005c14282830d761afc1e9806721de35341ff4077983e134c5ee40678d761bd431885770e36403c229404797ca180c5f7403d89fe199201bc079001e00f401f8003008e196c1d282b70e6200dca1e90bb00ed011e023807b0b6601e4021803f000618240668067189630fc639842f191e010407781e90612253c22640678086000c14d817500ce312461e8c8118ba30ac29593f906fd019e03380f101ae30e462d8c4703d214ac040903107ed035e06b852b0a4631ac65487ab09fe304206bc0f101ae30ec61281f3082d035e07881e9082e31ac614830906fd03360018c7f18b2311415e8cb102ea0c24295837f1865011e066807b007a01e401f80030a66420c1c780d7074a011a06bc5b30d761afc38a83fe819b01ec2d9803d007e000c35d86f50e3603341d2865b07960e3a066c07b0b661aec37a871b00f200fc58a80478a66003c0018c7f18b20adc06680770a0e011c60740cd8c62357c01b84c680f700f403c803f0dfa035c066807b0012037429885551652052a06ec00f00061aec37a8caf18ae1c6c63e865b0e2a18843048ca118ce13343d58c990a0e303206bc03f00060e94a0883cb056501ee021800300f6035c6578c5718fa196c14d860918ce4fdc7be87452789035e10483d308a501ee001888d191608242294079808600f401f8bf917c6196c3048be500062fa403c8bdf03ca013c1598be702fe4fdc5ee89030f4501e600186bb0dea05d40b2857b111a0acc1c7871b064a1e6201ec03d008705bc06b403d808600fc5f28bed00062fa401e860917c6079c0398be70f56118c5ed8517231901ce5fc804f85362faa021c04f008600fc00182bd0306000c63f8c93060e311422c82e51681013e021803d0c1200fc027807901ae061c14d807301ba1554768807a81bb010400180e5020240ac3a287470ed63df43a980dd18ea4fa461540dda7ee366460140d782163fac2aa807b8a5e24b203cc179025e000c03c862500e610ba03cc003001e05fc1c78079099a321a03cc00300f631e403c8c9480f7000c03d8c75187a32046158529062a0dfa03dc067278a1d1403c8c9118823274294845080f31b444a88507289e06cc9e287470ea601043d28c0700f22ffa027c00f0086010401e803f000605d40b7842f071e013c64384cd192231dc64e8c4103ce11e2027c6bd0b0d) (ReplayFast.packedGroup 6 0x4a6c72f8e991aba014477981f304e619fc01e40138026017e0db802a803f3c9ca2d4017802e01bc007805f003e1b6430e86f110be1efc03487cb00e5007e202801e80d32e449aa89ce80bf009c30e801700be01ba00fc0270c3a005c037805f001e004430e806f002e350436a8073005616dc3e58351078a1bc46d68f490a86152c42f885d10ce1084211881910461f1c41b839d07ce1df45628b90802f007c30e80110702000c30e800f213e16c4114840900de009c36a80690caa005c0ea8b910e02001c3788dd710be04bc5db8819104601c442680a90056155417a80c680d316c440d82290812007c7ea885f1032208c06280b5109a00ac17a845f095e1d9a00fc02700de02e40078073002218746a086d5068a0f4c00f806912821214483802b08221d22034c407068a470405c806f0022009c007801f0f0a0b3405580b108aa0d7402d80e1000e13b4491850c803f004430e840700e6007c57281d5159a028c36a86550a921f2c45791a70b6601a4015401f9fa2375c6a08f2704a2217c17b87bf0f9e0afc9d8801e80e7187405d8ad880df009c007861d1536292436c8011153e068c3e585b30b6e1a1c015406d827e1f5c87d80c30d3101361a8841d1c3a46c474c85df1e9204cc10b852b07dd00ce1a98042805700ac186800500562a2c0268b390a4a2494019806d026e0da442f8b0f0f7e0d4c1bb825100a901b6292802b01062e9a033cfd510d21f9c42e8ea710be1f3c69d8e3b0422338c7f0801503de0c3c07a852b0ebd00ae337802b000a01340198b371512019c0368b0d00aa080a036c275006602640c54067800a2a24490804d166e01b429280331faa21744348ea7040600a4586836900cd00a620c80291c7501b629280bd0c9e2b540268b370caa084c174402b800a0134292825100da193c32a8b3700560ba2036c25101fe14940198fab0cde248456a813710be1efc7e78b0d06d2062a015c5250daa02f43278ad515121074015906680cf00cc2078ad5009a2cdc04c827504d649942598a88809b1494008827500ce01b4586806f174e00145448525009a1954007404d8a4a00cc7ea8e2f2572217c0978251009901be115806d8ce601b43378a2480db019c292861d00660d1405982290b1648e2035c12f1d25019e033834500660b348f540678a4a03ec11540618cea19dc1aa4055816e0c42027c4a9001d011e42e88691d4e1f9c7cc8908808721a43f3885f0f9e4ba47f09455258d01062848401029e0b341079003162d00f607a8382806f106475582f10d3a15ca019c0330a4a001404d803306361492019c0ff0a4a19bc18b40238bea00cc169836d015a03247f840218722034c01089970db208dc0028a6706a2475a010c009006e008430486d9077a1bbc42f8005006e0e440698a9f0f7e0d8c7874021806e0e44069800907020b5c1c880d3006e0024011803d1262001409f8020807f001454f403d8722034c0048bca8047008c00483911f56094492986d901a61bbc42f87cf006e274c5b48b1d041e0e02011c391006e00140698a9f12d62a6401181a2806f1b6420e8037007e1bbc2278871220e2174434852b03d21f1c3f3845b0d3a0c2407a803c807f00fc94d91050fc500fe01b841d1d46177c7a48e9910ba1a8418481e90a5603d43e3803d8d0a1f7441683eb082a01ac1cb40378722034c20e8e2312fe3a62015c7bd0f7e3a9c3f085fb0e1100a636a844f1c5e4ae439e867d00960b647c9402195ea2a7c5e78b4915ca2c7432486a71fa6116c42487e30f9248ba001c00302e60082001c029004200dc01e803f005643bc00186f500421bec37e8017196230cc63f8cab0612147c0c0817d188a088c08983a0807f041c768403d807e00de2bb8029806e010c02080290056008435e86bb191a005c31a8637051e00f2020c0410cb5010e0be80208083182401082a90056000c158829d1896323c6168c8b18e600040c0852b03e6118c61f4029804200a432d82b1053a0aa4304802b0006312c6478c2d191632246398001061214ac0f980f9075500a601580210d7a1aec4968029098601bc31b402980521bec020403f8056008435d829d092900ae0158037830a0082015c0210df600ac6468037007e321c239861f008344c4286403f9912003c010806d02e630b401f84c9190900fe01086fb0dfa1bd402a84af091205f4154829d03020b046258001187e012c1198113012900de08384bc8057003c01086fb0dfa1bd40158c870996133c644817d030205cc1608c3f185a05b4073402b801e00840148c8509aa417c6444029a7be0086007802b005200dc001802117ea2f9c01f8bef00820adc5f2865b046618245a987ab0f3e2f6c402944b0a062fc45f9851b11d50106010803f17de00dc5fa911109262fc426793f2807f00dc0108bf509aa2fe49f8803700422fd42648bf109aa2fe432d861f17f6147c304802b01f200a45f3800305662f940ba841717be07940c18be2804300ac01480370006501c0208c650086325c0108cab0cb6182464482a7007d010e01b80410086327c2698cab008e0a9c6444047806e32ac32d8609005231940019407005600fe01f8c54808700dc0148c6500561bec249944b2222508c6058c550c121eaa020c02b0052135c26884db008231a46308c6328964fec2398c03188e31ac18486a30381))) (q (q (ReplayFast.packedGroup 6 0x20dc2f080bd1ee614742d98391225a16f4015856125b216bc89b91f3030605e489281c70c12003c29a87050a960c0414383a3000100ee09b8867106e08342f080bd1ee614742d988651002017c89685bd00564adc2b092d90b5e477489b91f302f2449424d81c700f2003c25885350e0a00e42a584a909be0c0401d844c80bf08a400480bd1a4a04dc42f820d1ee619cc43388370bc2147443487e710321efc1c8805f13d222d450884610196117418381f507ce1f6441584290b8e4a4c7e7405f844e08a400480bd041a3dcc2d981650442017c6a5856125b216bc0c191250b4a47cc29a81c711f20a1c46583b480bf04dc02f885e80f708dc9f380b5017a3dcc09b8867106e178443487e70722002422e8461060e07d403d8a8512360f743ed87b1085101ee09b88690fce1184195845d0822219c41b85e10a8244b401591c111ee031a033cd25017a08a4004820d0dfe100c00581d3039201ec339808f00fe28144f082f9113a287c314825500cd023e51681a9140d01fe09b8867106e217c40c80bd00fd01ee09b88690fce002403d813710ce20dc42f8819017a01bc03fc5e11ee615042d9913700563d0443e407b8956172c22e406f967a06a45dd406189e61cec3348d19017d000e0378ae30006018403d832f005615844e88b1b17a2107c36e80030152018458d8bd1172604e42d680b680df2ee40308b1b015201fc037838500062f44443800f177208d45e6406f80de2d1c1e4816500062ee4054806116362f44047802b10821a3c21a82471726064c52689d1025e16c4835408f9772018458d80a900ff023c2b089d117264ce40b587c3094a20dc39f407b80c22c6c0018bd115c6107c36e8bb901520d4c0378b4700f600ac5c980a7265e15642f188750f9e208c84791ed057e138c3354061818600140378b4708562b8c015800317a2221c5c9855900062ee454e835117a21b745e6814b059a018438388751046214c8f685e3018101be054814b00fe033403782cd13a2000c051802b08ae2f445dc8887028e213c5548ae3031250ba03fc06f000602b45e8406f9636000c051802b08ae2f4403789d1028e2d92037c00317a201fc09e40038d1202e404f8bcd000601ba05cc02b0006001454e8b1b017227440a3898f172502e658d802b0006001454e8b47029601545c940038296000c49c808c8007000c0028a9d16361c94015837b13a22e4c37181cc8147030c58d8bd11772023c4e883130fc21f7c3e78ea70171023e0a5807b168e023c03f8bd0811f01ec0478bcc80f7052c01385af019e08a48a3812f153a2c6c03d893901761044063920301460f0491c40cf833e08a419d40cd93a204e45c940c39282052a05dc0b3223a181c0c482bf03ae47aa05bd11d1dd206243de87430b4901fe0568b1b00fe02ec09a8d25153902b606180bb05ea00ac056845d0fc21f7c4118ea70e1a1c2c33a86af0db64f2c2c940ad8b6201fc1b384030dd602ec22b8939041a349438981f9016e02040ec80ad024101fe571807f019a2c6a03fc00501762ee40d98a9d019e16dc997923f24fe21d443d825105ca1f3c518807f1355033e54e80bb08ae00ac31785af0ac216cc05b85a4819b2b8c5c980bb03660f540618f1d1ab621d443b820d0f7e208c3e48005153a447c7878d6f025e3c7c662802a8177052c22b87030176099205bca9d0e06062405b8b1b01931c9c03b40b7968e02dc09a8fb305ca28c2061c5b31a96221a05dc411083a1ebc57140b98ac24d5c88a81890b6625c205bc3351a7502a60028a9c813f026409e408f80de2d1c0028a9d02961a240158b9300aa026458d405580aa09447e787bd0f86208440e809e80df19c4518868913a2001454e8b93027200ac03786d3011d022e7e78ee904a2022a001c00310c5024600180908147000c0cc409d800625da04ac0031f510206001897a80fb000c232407b80063aea03cc003166901de001921080eb000c8ab4073800611da038c0030e0101be4e88147153a4cdc58d40698b2a457c2ee40438cde010a028c0030d92194a026d4310f5e0b340dc89c105d500f6a18801f8c02097200dca8513723a5458540178106004e00b800f000a004c0108ab48027002401e823711da2ae45338b4906a2007c6eb885f10ba04cc09d87bf10321f1c0098af5245e3d2475591b1047616cc0f9801a8027007c42f80130715006e33a804d10fa129c00d404d8c6600aa01ec1b3001200f44608a49153e107475191771e923aac42f88690b6607a429587cf0fce4a6c07a8309091616dc0158d4b0b5e44dc47f8a58807b002401e804d003e217c42e88690f8e27bc411881907aa002436c83511bae3f441ce804b00a22e54519813304a60bd4015855910fa129c1e782e50ef6201c730905d21d6269c2ca40519bae0d4436c839d0fce3a642ef841d1e9246c494d852b061207a407a939707c9013601e81b300122bd400f885f10ba21a43df87cf0f8e1f9c3ce8fe500960dd40268ae50ee22aba026c45d08b603d400486d9043648bc1ce81e5060a043c5828b1d009a177c7a4852b091500f600482d7081e00f457a801f10be217443487bf0f9e3a9c3e387e70f3a116c128832b05ee0afc8478aaf11c22c742598051245e3d241398154807b0b5c004801f10be21744348ea70f8e1f9c0098acd12262e541a8911f0966) (ReplayFast.packedGroup 6 0xd9c00a4019817a00240008b950022003c46c8e23005219d45c79363160900560048001172a004420890f928c9004605a8017001200041c083cb026e219c41b885f104620640048011018a46940128087002a104401584f300c219d439685b325b100562d880bd08060bd41b3802b0ab239a4057800b03fe1bac02887130101004600780050002012400881390ce2273a008ce1d001f007c007800500022654462801500360984133809b0032068c00b8011026e10ac0158867103e20dc39f8b59095d006e0078001132a0054004800500022a6c0028019068a101c6f282f70a122ca405881a305960b1c008802b09e616b41e68687240a03445414019800a00040108a67149204dc4488046802b0024000803e80231b54793885d1d4e4e5442f8823103200047ed91c91c220e1c43e400f801200140008995007e23140d18015081200442d8800f005610147938867106e176c2a080c6801f3c9c433883710be208c40c800e802300140d18f2710ce20dc42f882310320bd40084015800200fc002809b0e4e01dc000800514ce00dc52c4011810e00aa007d1c90b6e15640978068800f01d404e4001800e020c00780bd026e217c04b8251198212a43df8fcf037a003c04180bd026e217c04b800704a2330425488690fce000416b86d301f625043d7802b082208dc9ff845d08b619bc46c85690b8203d448b802c800f025c041813710be1f3c3df800100124694003808b06b60da401982cb079619bc0a18149160e00645af4007800200248d28011001e020c05e801508020d9c4a082cd2232010422a8263035613b400383cb12a219a432d92190a662cfa00ac011001e025c04180010036005412d83cb003208dc0008083017a04dc42f885d1d4e025c00c803509e600248d28031094a35f40b480b1103e3b442d1403580121f3c01581bd27fe0d4c36a93011c76338c0ca858f07b100c60048019012e020c09b885f017a33040de835300864ffa00cc541001e025c041813710ca200442f88190f7e02f400082d7095249ec66084dd09c200ac12c8255089213cc018801906ae04cc1bc40319ce2141c6b940158106025c0078011002a006e004813710be206400082d70b5a00ac337927b122e2c1c5ce8249011208da00ac011012e0dcc004800f010604dc42f88190f9e1efc0008035005649ec11b81bd1dd204bc01888bf08aa19d415f8015003500c604183cb000200248d2813710d21f9c05e82d7007613b401e8515095e021431c865b050a0acc58b803102c2061a01ec4ed0796096c00780b10a060b6c529815d0d1e196c2638276807714444ec850c806b2d6427989e280230004203834505ee0b1c6f2808316520f1c00891a508ae02f40fb80e30a2e13b4003865b1c560af473e8e65010602f432d800105ae19bc3028e750a0e4f7c73f8e7b01f2123c19e87b509c900ce8a382290b62103c04a4031841a0cac0398461046d009609b885d1d4e02f446c8f391c0e19d4012401d881216c403840018ce60074008866f147a1b5445688b1000a078c30e83c7026e219441f885f0f9e1efc42e80bd08ae03ec51589ff273e3f3c0258255000209bc68c8281050a014c51a85e30d961b0c30a86170e7219d43408117092219a433d83ed079e13cc3d987ad00560cdc16185b71c0e395c72d8411040d0006025839100020f4487b908f03120454208844b2592179c9ab87390abe00aa017c5a300550076339838b0012020c09b8005003a19bc04984f5148e00cc51e402d8b7e0c241c1401d83960074069813710be20643df801f130e029200fc0050941007600480c88017002400b813710ce20dc42f87bf02ca083400583cb0d1e0a141a78367259a003c5e38181050a0014159825105ce3bbc16a400b802e007c01d802d0f1a002c01e80fd02121e12005c01f005a002400b8005026e219c41b885f0f7e083400e802b00160944125912d0969002e004802d002e007c58992c1005e05941e5878d0076002c594822f02ce06040078ec100620a5c1e08b8c80630914991865b0121007600f802d16260024960801d0076002c00b8031165216b4507403182be2d643dc402f801200b400f8b1325820eb400b402d802e07fc01d802d04ce0d140588832805b08b400b842b079200740b2801f005a00d454782ed02f219e490287c0805b005c00e80390ac6089411683c908ce003c07184bf224a06044e18d10803b00ec0058017017a007c017801d005a00c406a84b7068a196c70d805b001e486c13b403b800a002400b813710be1e0c00f820d007616cc34a802b00be012403285b703464f9c4e28139038501966a08a9e80bf04dc42f88190ce6017c2db895b13d2056c50f405f8ce604dc42f88190f7e068c9f3898712a900ee106801f0076005a024c6e912ad00ee05e8f73034606ec9bc8064804b17fc015401f802e00ec012801f27ce04dc42f881901da00ac007927b0091007e1148009044e007c012cd250346056409b885f0f9e1efc1148009041a0124339808b011d007e012801e809300ec1068229026e21a43f3800900de2cf44db845c807708341148d2500ce01ec09b88690fce219c41b885f0f9e1efc05e8391001217847b9851d0076017c54f893b16923874230845d025e03e418381f507ce1f642148fcf04a20b940248a3280bf019c106813710ce)) (q (ReplayFast.packedGroup 4 0x469408e803300ae008c01c4035a34a00ac01a8367223204ac3d783a7059a02ac300804d09da19a429e9122806b0b34017840100461154074402b806a00ac16691a5080200dc284805908aa29140d383290cd2141404a4037806a00bc7d3821e806b00ac01782cd07c61e1401a929f0a020814150829f0142061a015c9a10342197401582cd10520db41b789a101620b6a015d1a5080201b200cc031002200140f18019058e090457f8009002e16c402a802a8063006c017c099059a02cc2d8807723d61c9c03e8030804b1c0c0088025000a005c09a81e2805700ac01b802e805713cc01540378ac200aa01ac46f098100ce2008332806350a4274402d83c600a63378000801f0d4c1a8800e80071efc3e7808a80030004001402580020502010c0011321007e0009432803700040a540198002252a00bc0011695005600089d6802700045ec401180022c7a007c0011565002e0008aea80132e6c000c0130002004400780091c3a04bc01940018026005400b800f20c600040048005002201941e9834500164dda00ac017002602f400a8011001e0014000862d03da265c022802908221ebc4c54015801e00240008d3e8027000400980150002004c1e58009172a00441a293e70017002c23e8411004900560008b91165e00245ca801928ca) (q (ReplayFast.packedGroup 3 0x13c0078017003a0054018801106a6000c86c87e1025e451c1068227003100760b58dc104720042007c0290002001401680090036013c00f8cb50e4a023400e800f0042436200cc0190fe21182006c42b000f00bc01583672232001c1f1800d023a0174019400d800e1e141f1829f000e1e141668401005645241f182a106ce46940068187021223c4145934c801b001c1f1802b06ce4464017812304ce00ca003c0b1005e00ac011803506ce4464166840122924694019812b0246001c006934d015600dc1fa8186806f0a54147850880670d9c88c82cd0802452480191a512f2018c00680db000d008e1b391190802) (ReplayFast.packedGroup 2 0xc00080290012006c0278005004e00b40038011005e003400a89a50015001e014800100360014013802d0012013c1a9816b002a01ac86c4005800a00a400d80030026001c012801500220004004804f02d600b2001c0010052001401680090036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32324 : (runProg 6 (evenMask 217) (s32324,get4 s32324 0) p32324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h102 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),Z5234,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z6046,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u54 Z2573 54),Z7418,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z3963 u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z948 84),(R (R Z5379 u106 106) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1655,Z6530,Z1655,Z1655⟩,⟨Z2843,(R Z7768 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4491 u100 100) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5531 u100 100),Z1129,Z1129⟩,⟨(R u102 Z1955 102),Z6831,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4964 u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1320,(R (R Z5765 u106 106) u120 120),Z1320,Z1320⟩,⟨(R u107 Z2226 107),(R Z7058 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R Z5285 u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1571,Z6150,Z1571,Z1571⟩,⟨Z2646,(R Z7491 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R Z270 u38 38),(R Z4216 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1008 84),(R Z5409 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1704 65),Z6642,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2885⟩,⟨⟨(R u65 Z422 65),(R Z4628 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5585 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6867,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3261 u125 125)⟩,⟨⟨Z637,(R (R Z4992 u100 100) u106 106),Z637,Z637⟩,⟨Z1368,(R (R Z5817 u112 112) u114 114),Z1368,Z1368⟩,⟨Z2339,Z7181,Z2339,Z2339⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z5313,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1592,Z6318,Z1592,Z1592⟩,⟨Z2666,(R Z7590 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z315 7),(R Z4289 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R (R Z5448 u100 100) u114 114),Z1044,Z1044⟩,⟨Z1803,Z6732,Z1803,Z1803⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z464 u12 12),(R Z4700 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1210,(R (R Z5636 u112 112) u124 124),Z1210,Z1210⟩,⟨Z2030,Z6895,Z2030,Z2030⟩,Z3339⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5034 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1421,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1421,Z1421⟩,⟨Z2417,Z7265,Z2417,Z2417⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z5339,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6418,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2761 117),Z7668,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4397 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1083 54),(R (R Z5496 u114 114) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1844 u44 44),Z6762,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u76 Z525 76),Z4939,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1268 121),(R (R Z5684 u100 100) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6949 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩,⟨⟨Z705,(R Z5198 u106 106),Z705,Z705⟩,⟨(R Z1473 u61 61),Z5966,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7333 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z5241 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1542 126),Z6074,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,Z7439,Z2613,Z2613⟩⟩,⟨⟨Z194,Z4091,Z194,Z194⟩,⟨Z969,(R Z5391 u114 114),Z969,Z969⟩,⟨Z1659,(R Z6550 u28 28),Z1659,Z1659⟩,⟨Z2850,Z7776,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4503 u100 100) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R (R Z5549 u106 106) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1965 102),(R Z6841 u28 28),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z599,Z4971,Z599,Z599⟩,⟨Z1337,(R (R (R Z5771 u106 106) u112 112) u120 120),Z1337,Z1337⟩,⟨(R u107 Z2234 107),(R Z7072 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R (R Z5292 u112 112) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1579,Z6182,Z1579,Z1579⟩,⟨Z2652,Z7520,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z288 102),(R Z4228 u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1012 84),(R Z5417 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1726,Z6670,Z1726,Z1726⟩,(R u54 Z2894 54)⟩,⟨⟨(R u65 Z430 65),(R (R Z4652 u112 112) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R (R Z5595 u100 100) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6877,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317⟩,⟨⟨Z646,(R (R Z5000 u100 100) u124 124),Z646,Z646⟩,⟨Z1375,(R (R Z5826 u114 114) u124 124),Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z7197,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z5321 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1598,Z6358,Z1598,Z1598⟩,⟨Z2671,(R Z7595 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),(R Z4303 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,(R Z5465 u106 106),Z1054,Z1054⟩,⟨Z1819,Z6743,Z1819,Z1819⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z477 76),(R (R Z4723 u120 120) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1222,(R Z5642 u114 114),Z1222,Z1222⟩,⟨Z2047,Z6900,Z2047,Z2047⟩,Z3353⟩,⟨⟨Z681,(R (R Z5040 u112 112) u124 124),Z681,Z681⟩,⟨(R u76 Z1426 76),(R (R Z5855 u114 114) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2438 107),Z7276,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z5349 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1637,Z6442,Z1637,Z1637⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7713,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4412 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u54 Z1095 54),Z5502,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1897 u53 53),Z6772,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4945 u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u121 Z1276 121),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6975,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u7 Z714 7),Z5207,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,Z5986,Z1481,Z1481⟩,⟨(R u57 Z2521 57),(R Z7360 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z768,Z5246,Z768,Z768⟩,⟨Z1553,Z6098,Z1553,Z1553⟩,⟨Z2632,Z7454,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4100 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z5397 u112 112) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u1 Z1674 1),Z6570,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2865 117),Z7798,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z387,(R (R Z4563 u106 106) u112 112),Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5564 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6849,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,Z3246⟩,⟨⟨Z620,Z4978,Z620,Z620⟩,⟨Z1341,(R (R (R Z5776 u106 106) u114 114) u120 120),Z1341,Z1341⟩,⟨Z2310,(R Z7097 u28 28),Z2310,Z2310⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5301 u114 114) u124 124),Z811,Z811⟩,⟨Z1583,Z6214,Z1583,Z1583⟩,⟨Z2658,Z7559,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z292 102),(R Z4244 u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1016 84),(R Z5428 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,Z6710,Z1765,Z1765⟩,(R u57 Z2941 57)⟩,⟨⟨Z446,(R Z4676 u114 114),Z446,Z446⟩,⟨Z1197,(R (R Z5614 u106 106) u120 120),Z1197,Z1197⟩,⟨(R u71 Z2012 71),Z6887,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3322⟩,⟨⟨Z651,(R (R Z5015 u106 106) u114 114),Z651,Z651⟩,⟨Z1385,(R Z5836 u120 120),Z1385,Z1385⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7217 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z5327,Z864,Z864⟩,⟨Z1603,Z6374,Z1603,Z1603⟩,⟨Z2678,Z7612,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z324 71),Z4315,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 Z1064 117),(R (R Z5471 u106 106) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1825,Z6751,Z1825,Z1825⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z491 u106 106),Z4922,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z5664 u100 100) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u38 38),Z6923,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3372⟩,⟨⟨Z689,(R (R Z5045 u114 114) u124 124),Z689,Z689⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5862 u114 114) u124 124),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2443,(R Z7297 u28 28),Z2443,Z2443⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R (R Z5356 u100 100) u112 112),Z928,Z928⟩,⟨Z1641,Z6486,Z1641,Z1641⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7742 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4458 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1110,(R Z5509 u100 100),Z1110,Z1110⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6788,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u76 Z580 76),(R Z4950 u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1282,(R (R Z5697 u100 100) u114 114),Z1282,Z1282⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6994 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨(R u7 Z722 7),(R Z5219 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,Z6002,Z1490,Z1490⟩,⟨(R u121 Z2548 121),Z7378,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R (R Z5271 u106 106) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1557,(R Z6130 u28 28),Z1557,Z1557⟩,⟨Z2640,Z7469,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4199,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5403 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1695 65),Z6618,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2876 u120 120),Z7821,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4578 u106 106) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R (R Z5574 u114 114) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3257⟩,⟨⟨Z629,Z4986,Z629,Z629⟩,⟨(R Z1363 u28 28),(R (R Z5781 u106 106) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7147,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z5306,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1588,Z6294,Z1588,Z1588⟩,⟨Z2662,(R Z7578 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),Z4259,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1020 84),(R Z5437 u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1789 u43 43),Z6716,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z459,(R (R Z4688 u114 114) u124 124),Z459,Z459⟩,⟨(R Z1205 u20 20),(R Z5629 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6891 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3327⟩,⟨⟨Z657,(R Z5020 u106 106),Z657,Z657⟩,⟨Z1390,(R (R (R Z5841 u112 112) u114 114) u124 124),Z1390,Z1390⟩,⟨Z2405,Z7241,Z2405,Z2405⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,(R Z5334 u114 114),Z884,Z884⟩,⟨Z1614,Z6394,Z1614,Z1614⟩,⟨(R Z2691 u20 20),Z7636,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4359 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z5488 u112 112) u114 114),Z1077,Z1077⟩,⟨Z1834,Z6757,Z1834,Z1834⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4934 u120 120),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u57 Z1248 57),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6937,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380⟩,⟨⟨Z701,(R Z5055 u120 120),Z701,Z701⟩,⟨Z1464,(R (R Z5872 u120 120) u124 124),Z1464,Z1464⟩,⟨Z2463,(R Z7310 u28 28),Z2463,Z2463⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3885,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z942 u20 20),(R Z5362 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1650,Z6506,Z1650,Z1650⟩,⟨Z2831,(R Z7751 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4475 u100 100) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),(R Z5519 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1914 117),Z6813,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4956 u106 106),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5706 u100 100) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7002,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3443⟩,⟨⟨(R u71 Z736 71),Z5227,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1498 u125 125),Z6022,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2564,Z7406,Z2564,Z2564⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z5235 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),Z6050,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,(R Z7424 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u84 Z179 84),Z4055,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z950 84),(R (R Z5380 u106 106) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1656,(R Z6534 u28 28),Z1656,Z1656⟩,⟨(R Z2847 u53 53),Z7769,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4492 u100 100) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z5544 u106 106) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1957 102),Z6832,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3211⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4965,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1322,(R (R Z5766 u106 106) u124 124),Z1322,Z1322⟩,⟨(R u107 Z2230 107),Z7059,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,(R Z5286 u114 114),Z787,Z787⟩,⟨Z1572,Z6162,Z1572,Z1572⟩,⟨Z2647,Z7494,Z2647,Z2647⟩⟩,⟨⟨(R Z271 u38 38),Z4223,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1009 84),(R Z5410 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1706,Z6646,Z1706,Z1706⟩,Z2888⟩,⟨⟨(R u65 Z424 65),(R Z4638 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5586 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3263 u125 125)⟩,⟨⟨Z638,(R (R Z4995 u100 100) u112 112),Z638,Z638⟩,⟨Z1369,(R (R Z5820 u112 112) u120 120),Z1369,Z1369⟩,⟨(R Z2342 u125 125),Z7183,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z5314,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1594,Z6330,Z1594,Z1594⟩,⟨Z2667,(R Z7591 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1046 u53 53),(R (R Z5451 u100 100) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z1805 107),Z6733,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z467 76),(R Z4704 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1213 84),(R Z5638 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2035,Z6896,Z2035,Z2035⟩,Z3341⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5035,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R (R Z5851 u112 112) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2423 u43 43),Z7267,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3569⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u84 Z892 84),(R Z5342 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1633,Z6422,Z1633,Z1633⟩,⟨(R u117 Z2764 117),Z7671,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4399 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R (R Z5497 u114 114) u124 124),Z1088,Z1088⟩,⟨Z1871,Z6764,Z1871,Z1871⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4940 u100 100),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u121 Z1270 121),(R (R Z5685 u100 100) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6961 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩,⟨⟨(R u7 Z707 7),Z5200,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1475,Z5970,Z1475,Z1475⟩,⟨Z2507,(R Z7343 u28 28),Z2507,Z2507⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z754,Z5242,Z754,Z754⟩,⟨(R u126 Z1544 126),Z6082,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2619,(R Z7444 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4094 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z5394 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1663 1),(R Z6558 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2862 117),Z7777,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4504 u100 100) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R Z5550 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1968 102),(R Z6843 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z602,(R Z4973 u114 114),Z602,Z602⟩,⟨Z1338,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1338,Z1338⟩,⟨(R u107 Z2241 107),Z7073,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z798,(R (R Z5295 u112 112) u120 120),Z798,Z798⟩,⟨Z1580,Z6190,Z1580,Z1580⟩,⟨Z2655,(R Z7529 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u102 Z289 102),(R Z4231 u114 114),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1013 84),(R Z5419 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1734 u38 38),Z6682,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2897⟩,⟨⟨(R u65 Z431 65),(R (R Z4662 u112 112) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R Z5596 u100 100) u124 124),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6884,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318⟩,⟨⟨Z647,(R Z5001 u100 100),Z647,Z647⟩,⟨Z1376,(R Z5827 u114 114),Z1376,Z1376⟩,⟨(R Z2347 u125 125),Z7208,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z5324 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1600,(R Z6362 u28 28),Z1600,Z1600⟩,⟨Z2672,(R Z7596 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z320 71),(R Z4304 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1056 117),(R (R Z5466 u106 106) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1821,Z6748,Z1821,Z1821⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z478 76),(R (R Z4724 u120 120) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1225 84),(R (R Z5650 u120 120) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2048,Z6910,Z2048,Z2048⟩,Z3355⟩,⟨⟨Z685,(R Z5041 u112 112),Z685,Z685⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5856 u114 114),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u107 Z2439 107),Z7278,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R Z5350 u124 124),Z907,Z907⟩,⟨Z1638,Z6446,Z1638,Z1638⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7739 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4442 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R (R Z5506 u120 120) u124 124),Z1103,Z1103⟩,⟨(R u102 Z1899 102),Z6774,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u76 Z577 76),(R Z4946 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1277 121),(R (R Z5693 u100 100) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6980,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u7 Z716 7),Z5208,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R Z5990 u28 28),Z1484,Z1484⟩,⟨(R u57 Z2522 57),Z7370,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,(R (R Z5248 u100 100) u106 106),Z772,Z772⟩,⟨Z1554,Z6102,Z1554,Z1554⟩,⟨Z2634,Z7461,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4112 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5400 u112 112) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1689 65),Z6594,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2866 117),Z7800,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4565 u106 106) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R (R Z5566 u112 112) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6851,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3247⟩,⟨⟨Z621,(R Z4979 u100 100),Z621,Z621⟩,⟨Z1355,(R (R (R Z5777 u106 106) u114 114) u124 124),Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7132 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5302 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1584,Z6226,Z1584,Z1584⟩,⟨Z2659,Z7564,Z2659,Z2659⟩⟩,⟨⟨(R u102 Z293 102),(R Z4248 u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1017 84),(R Z5429 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1768,Z6713,Z1768,Z1768⟩,(R u57 Z2945 57)⟩,⟨⟨Z450,(R (R Z4683 u114 114) u120 120),Z450,Z450⟩,⟨Z1202,(R (R Z5615 u106 106) u124 124),Z1202,Z1202⟩,⟨(R u71 Z2013 71),Z6888,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3323⟩,⟨⟨Z652,(R Z5016 u106 106),Z652,Z652⟩,⟨Z1386,(R Z5837 u124 124),Z1386,Z1386⟩,⟨Z2401,Z7220,Z2401,Z2401⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z5330 u106 106),Z869,Z869⟩,⟨Z1604,Z6378,Z1604,Z1604⟩,⟨Z2680,Z7613,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),(R Z4342 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1067 117),(R Z5472 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1828,Z6752,Z1828,Z1828⟩,Z3018⟩,⟨⟨Z493,Z4924,Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z6924,Z2055,Z2055⟩,Z3373⟩,⟨⟨Z692,(R Z5046 u114 114),Z692,Z692⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5866 u120 120) u124 124),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u107 Z2444 107),Z7298,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R (R Z5357 u100 100) u114 114),Z935,Z935⟩,⟨Z1642,(R Z6494 u28 28),Z1642,Z1642⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7743 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4459 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R Z5511 u106 106),Z1114,Z1114⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6808 u28 28),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4951,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1288,(R (R Z5699 u100 100) u120 120),Z1288,Z1288⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6995 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3428⟩,⟨⟨(R u7 Z723 7),Z5221,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1495 u125 125),Z6006,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7381,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z5272 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1558,Z6134,Z1558,Z1558⟩,⟨Z2642,Z7472,Z2642,Z2642⟩⟩,⟨⟨Z247,Z4200,Z247,Z247⟩,⟨(R u84 Z1005 84),(R (R Z5405 u114 114) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1698 65),Z6622,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2879 54),Z7825,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4585 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R (R Z5575 u114 114) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z6861,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3258 u125 125)⟩,⟨⟨Z631,(R Z4988 u120 120),Z631,Z631⟩,⟨(R Z1364 u28 28),(R (R (R Z5786 u106 106) u120 120) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,Z7150,Z2325,Z2325⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨(R u1 Z825 1),(R (R Z5310 u120 120) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1589,Z6298,Z1589,Z1589⟩,⟨Z2663,Z7581,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),(R Z4275 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1021 84),(R Z5440 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1790 u43 43),Z6723,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2949 121)⟩,⟨⟨Z460,(R Z4689 u114 114),Z460,Z460⟩,⟨(R Z1207 u20 20),(R Z5630 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2021 71),Z6892,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3328⟩,⟨⟨Z663,(R Z5029 u112 112),Z663,Z663⟩,⟨Z1391,(R (R Z5842 u112 112) u114 114),Z1391,Z1391⟩,⟨Z2409,Z7243,Z2409,Z2409⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),Z5335,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6398,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R Z7649 u28 28),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4383 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R (R Z5491 u112 112) u120 120),Z1079,Z1079⟩,⟨Z1837,Z6758,Z1837,Z1837⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4936,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u57 Z1253 57),(R (R Z5671 u100 100) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2091 57),Z6938,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3382⟩,⟨⟨Z702,(R Z5056 u124 124),Z702,Z702⟩,⟨(R (R Z1469 u30 30) u61 61),Z5954,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7318,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3611⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3886,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,(R Z5374 u106 106),Z943,Z943⟩,⟨Z1652,Z6514,Z1652,Z1652⟩,⟨Z2833,(R Z7752 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z361 71),(R Z4483 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u118 118),(R (R Z5526 u100 100) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z1951 102),Z6821,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z586 76),(R Z4959 u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5707 u100 100) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7017,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3445⟩,⟨⟨(R u71 Z739 71),(R Z5228 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z6026,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u54 Z2566 54),Z7409,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z5237 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1539 126),(R Z6062 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2579 54),Z7427,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4067,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z952 84),(R Z5381 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1657,(R Z6538 u28 28),Z1657,Z1657⟩,⟨(R Z2848 u53 53),Z7771,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4501 u100 100) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R (R Z5545 u106 106) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1959 102),Z6834,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3231⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4966,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1331,(R Z5767 u106 106),Z1331,Z1331⟩,⟨(R u107 Z2232 107),Z7060,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z790 76),(R Z5289 u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1574,Z6174,Z1574,Z1574⟩,⟨Z2649,(R Z7502 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u102 Z286 102),Z4224,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1010 84),(R (R Z5415 u120 120) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1712,Z6650,Z1712,Z1712⟩,(R u54 Z2890 54)⟩,⟨⟨(R u65 Z427 65),(R Z4640 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R (R Z5592 u100 100) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6875,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3294 126)⟩,⟨⟨Z641,(R (R Z4996 u100 100) u114 114),Z641,Z641⟩,⟨Z1372,(R (R Z5821 u112 112) u124 124),Z1372,Z1372⟩,⟨(R Z2344 u125 125),(R Z7192 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5317 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1595,Z6342,Z1595,Z1595⟩,⟨Z2668,(R Z7592 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),(R Z4292 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1049 u53 53),(R (R Z5452 u100 100) u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z1808 107),Z6740,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z469 76),(R (R Z4721 u120 120) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1219 84),(R (R Z5640 u114 114) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,Z6898,Z2036,Z2036⟩,Z3351⟩,⟨⟨Z679,(R (R Z5036 u112 112) u114 114),Z679,Z679⟩,⟨(R u76 Z1423 76),(R (R Z5852 u112 112) u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2426 u43 43),Z7272,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R u84 Z901 84),Z5344,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1634,Z6430,Z1634,Z1634⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7695 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4409 u120 120),Z334,Z334⟩,⟨(R u54 Z1089 54),(R Z5498 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6769 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4942 u106 106),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1271 121),(R Z5686 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6964,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩,⟨⟨(R u7 Z710 7),(R Z5202 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1476,Z5974,Z1476,Z1476⟩,⟨(R u57 Z2509 57),Z7346,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z5244 u120 120),Z758,Z758⟩,⟨(R u126 Z1545 126),Z6090,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2620,(R Z7446 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4097 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R Z5395 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1666 1),(R Z6562 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2863 117),Z7780,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4559 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5560 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6846 u28 28),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z609,(R Z4976 u120 120),Z609,Z609⟩,⟨Z1339,(R (R Z5773 u106 106) u112 112),Z1339,Z1339⟩,⟨Z2295,Z7074,Z2295,Z2295⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z801 76),(R Z5297 u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1581,(R Z6194 u28 28),Z1581,Z1581⟩,⟨Z2656,Z7547,Z2656,Z2656⟩⟩,⟨⟨Z290,(R Z4241 u120 120),Z290,Z290⟩,⟨(R u84 Z1014 84),(R Z5421 u106 106),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1735 u38 38),Z6686,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2939 57)⟩,⟨⟨Z436,(R (R Z4666 u112 112) u124 124),Z436,Z436⟩,⟨Z1184,(R Z5597 u100 100),Z1184,Z1184⟩,⟨(R u71 Z2007 71),Z6885,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3319⟩,⟨⟨Z649,(R Z5013 u106 106),Z649,Z649⟩,⟨Z1378,(R Z5829 u120 120),Z1378,Z1378⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7210,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z5325 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1601,Z6366,Z1601,Z1601⟩,⟨Z2674,Z7598,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),Z4309,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1058 117),(R (R Z5467 u106 106) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1822,Z6749,Z1822,Z1822⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z480 76),(R Z4726 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1232 u120 120),(R Z5651 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2052 u38 38),Z6912,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3357⟩,⟨⟨Z686,(R Z5042 u114 114),Z686,Z686⟩,⟨(R u84 Z1431 84),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2440 107),Z7284,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u114 114),Z5351,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1639,(R Z6454 u28 28),Z1639,Z1639⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7740 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4445 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R Z5507 u120 120),Z1105,Z1105⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6785,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u76 Z578 76),Z4947,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6982 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u7 Z719 7),Z5209,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5994,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7375,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,(R (R Z5252 u100 100) u114 114),Z774,Z774⟩,⟨Z1555,Z6118,Z1555,Z1555⟩,⟨Z2635,Z7463,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4191,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1692 65),Z6602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2868,Z7801,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4567 u106 106) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R (R Z5569 u112 112) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6854,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,Z3254⟩,⟨⟨Z625,Z4983,Z625,Z625⟩,⟨Z1358,(R (R Z5778 u106 106) u114 114),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7134 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z5304 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1585,(R Z6254 u28 28),Z1585,Z1585⟩,⟨Z2660,Z7566,Z2660,Z2660⟩⟩,⟨⟨Z294,Z4249,Z294,Z294⟩,⟨(R u84 Z1018 84),(R Z5431 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1787 u43 43),Z6714,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2946 57)⟩,⟨⟨Z457,(R (R Z4684 u114 114) u120 120),Z457,Z457⟩,⟨(R Z1203 u20 20),(R Z5616 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),Z6889,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3325⟩,⟨⟨Z653,(R (R Z5018 u106 106) u120 120),Z653,Z653⟩,⟨Z1388,(R (R Z5838 u112 112) u114 114),Z1388,Z1388⟩,⟨Z2403,Z7222,Z2403,Z2403⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z5332,Z873,Z873⟩,⟨Z1605,Z6382,Z1605,Z1605⟩,⟨Z2683,Z7616,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z326 71),(R Z4347 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,(R Z5482 u114 114),Z1070,Z1070⟩,⟨Z1830,Z6753,Z1830,Z1830⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z514 u12 12),(R Z4930 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1244 57),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6925,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3375⟩,⟨⟨Z699,(R Z5048 u120 120),Z699,Z699⟩,⟨Z1447,(R Z5867 u120 120),Z1447,Z1447⟩,⟨(R u107 Z2446 107),Z7299,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5360 u100 100) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1643,Z6498,Z1643,Z1643⟩,⟨Z2825,(R Z7746 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4467,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,(R Z5515 u114 114),Z1119,Z1119⟩,⟨(R u117 Z1909 117),Z6810,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4952,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1296,(R (R Z5700 u100 100) u124 124),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6996 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3430⟩,⟨⟨(R u7 Z725 7),Z5222,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1496 u125 125),Z6010,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7401 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z782,(R (R Z5274 u106 106) u120 120),Z782,Z782⟩,⟨Z1560,Z6138,Z1560,Z1560⟩,⟨Z2644,Z7474,Z2644,Z2644⟩⟩,⟨⟨Z268,(R Z4213 u106 106),Z268,Z268⟩,⟨(R u84 Z1006 84),(R (R Z5406 u114 114) u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1700 65),Z6626,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u54 Z2882 54)⟩,⟨⟨(R u65 Z418 65),(R Z4587 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5576 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6864,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3259 u125 125)⟩,⟨⟨Z632,(R Z4989 u124 124),Z632,Z632⟩,⟨(R Z1365 u28 28),(R (R Z5787 u106 106) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,Z7153,Z2330,Z2330⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z5311 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,Z6306,Z1590,Z1590⟩,⟨Z2664,(R Z7588 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z308 7),Z4283,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1022 84),(R Z5441 u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1791 u43 43),Z6724,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z461 u12 12),(R Z4691 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1208 u20 20),(R (R Z5632 u112 112) u114 114),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2022 71),Z6893,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3333⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5030 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1392,(R (R Z5844 u112 112) u120 120),Z1392,Z1392⟩,⟨Z2411,(R Z7250 u28 28),Z2411,Z2411⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z5337 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6406,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2757 117),(R Z7650 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4391,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1080 54),(R (R Z5492 u112 112) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1839 u44 44),Z6759,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z522 76),Z4937,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1254 57),(R (R Z5681 u100 100) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2093 57),Z6939,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3384⟩,⟨⟨Z703,Z5193,Z703,Z703⟩,⟨(R (R Z1470 u30 30) u61 61),Z5958,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7322 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3923,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),(R (R Z5375 u106 106) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1653,Z6522,Z1653,Z1653⟩,⟨Z2834,(R Z7757 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4489 u100 100) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u118 118),(R (R Z5529 u100 100) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z1952 102),Z6822,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4960 u114 114),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5761 u106 106) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7020,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3446⟩,⟨⟨(R u71 Z740 71),(R Z5229 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),Z6030,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u54 Z2567 54),(R Z7413 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z5240 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1541 126),Z6066,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2584 u58 58),Z7437,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4089,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z961,(R Z5390 u112 112),Z961,Z961⟩,⟨Z1658,(R Z6542 u28 28),Z1658,Z1658⟩,⟨(R Z2849 u53 53),Z7774,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4502 u100 100) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R (R Z5548 u106 106) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1963 102),(R Z6840 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z593 76),(R Z4969 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1336,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1336,Z1336⟩,⟨(R u107 Z2233 107),Z7061,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),Z5291,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1578,Z6178,Z1578,Z1578⟩,⟨Z2651,(R Z7512 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z287,(R Z4226 u112 112),Z287,Z287⟩,⟨(R u84 Z1011 84),(R Z5416 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1714,Z6666,Z1714,Z1714⟩,(R u54 Z2891 54)⟩,⟨⟨(R u65 Z428 65),Z4647,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5593 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6876,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨Z644,(R (R Z4999 u100 100) u120 120),Z644,Z644⟩,⟨Z1373,(R (R Z5825 u114 114) u120 120),Z1373,Z1373⟩,⟨(R Z2345 u125 125),Z7195,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z5320 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1597,Z6350,Z1597,Z1597⟩,⟨Z2669,(R Z7594 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z318 71),(R Z4301 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1053 117),(R Z5453 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1814 u100 100),Z6741,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z472,(R (R Z4722 u120 120) u124 124),Z472,Z472⟩,⟨(R u84 Z1220 84),(R (R Z5641 u114 114) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,Z6899,Z2038,Z2038⟩,Z3352⟩,⟨⟨Z680,(R (R Z5039 u112 112) u120 120),Z680,Z680⟩,⟨(R u84 Z1425 84),(R (R Z5854 u114 114) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2427 u43 43),Z7273,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z5346 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1635,Z6438,Z1635,Z1635⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7698,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4411 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1092 54),(R Z5500 u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6771,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u107 Z538 107),Z4944,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1274 121),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z6972 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u7 Z713 7),(R Z5205 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1479,Z5978,Z1479,Z1479⟩,⟨(R u57 Z2515 57),(R Z7355 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z761,(R Z5245 u124 124),Z761,Z761⟩,⟨(R u126 Z1546 126),Z6094,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2623,(R Z7451 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4099 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z5396,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u1 Z1672 1),(R Z6566 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2864 117),Z7789,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z386,(R (R Z4561 u106 106) u112 112),Z386,Z386⟩,⟨(R u7 Z1145 7),(R Z5563 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6848,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3245⟩,⟨⟨Z615,(R Z4977 u124 124),Z615,Z615⟩,⟨Z1340,(R (R Z5774 u106 106) u114 114),Z1340,Z1340⟩,⟨Z2308,Z7075,Z2308,Z2308⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z808 u112 112),(R (R Z5300 u114 114) u120 120),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1582,Z6202,Z1582,Z1582⟩,⟨Z2657,Z7550,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z291 102),(R Z4243 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1015 84),(R Z5425 u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6702,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R u57 Z2940 57)⟩,⟨⟨Z440,(R Z4675 u114 114),Z440,Z440⟩,⟨Z1191,(R (R Z5611 u106 106) u114 114),Z1191,Z1191⟩,⟨(R u71 Z2010 71),Z6886,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3321⟩,⟨⟨Z650,(R (R Z5014 u106 106) u112 112),Z650,Z650⟩,⟨Z1384,(R (R Z5835 u120 120) u124 124),Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z7213,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z5326,Z859,Z859⟩,⟨Z1602,Z6370,Z1602,Z1602⟩,⟨Z2677,Z7605,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z322 71),Z4311,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1062 117),(R (R Z5470 u106 106) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1824,Z6750,Z1824,Z1824⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z483,Z4921,Z483,Z483⟩,⟨Z1235,(R Z5652 u124 124),Z1235,Z1235⟩,⟨(R Z2053 u38 38),(R Z6922 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3359⟩,⟨⟨Z687,(R (R Z5044 u114 114) u120 120),Z687,Z687⟩,⟨(R u76 Z1432 76),(R (R Z5861 u114 114) u120 120),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2441,Z7285,Z2441,Z2441⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5355 u100 100),Z917,Z917⟩,⟨Z1640,Z6474,Z1640,Z1640⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7741 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4447 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5508 u124 124),Z1108,Z1108⟩,⟨(R u102 Z1902 102),Z6786,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4949 u120 120),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u121 Z1280 121),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6985,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u7 Z720 7),(R Z5216 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z5998,Z1487,Z1487⟩,⟨(R u121 Z2547 121),Z7377,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,(R (R Z5255 u100 100) u120 120),Z778,Z778⟩,⟨Z1556,Z6126,Z1556,Z1556⟩,⟨Z2637,Z7468,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4196,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1003 84),(R Z5402 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1694 65),Z6610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2869,Z7810,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4577 u106 106) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R (R Z5570 u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6856,Z1977,Z1977⟩,Z3255⟩,⟨⟨Z628,(R Z4985 u114 114),Z628,Z628⟩,⟨(R Z1362 u28 28),(R (R Z5780 u106 106) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7145,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),(R Z5305 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1586,Z6286,Z1586,Z1586⟩,⟨Z2661,(R Z7568 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),Z4255,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1019 84),(R Z5433 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1788,Z6715,Z1788,Z1788⟩,(R u57 Z2947 57)⟩,⟨⟨Z458,(R (R Z4687 u114 114) u124 124),Z458,Z458⟩,⟨(R Z1204 u20 20),(R Z5626 u114 114),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨Z654,(R (R Z5019 u106 106) u124 124),Z654,Z654⟩,⟨Z1389,(R (R (R Z5840 u112 112) u114 114) u120 120),Z1389,Z1389⟩,⟨Z2404,Z7231,Z2404,Z2404⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R Z5333 u112 112),Z882,Z882⟩,⟨Z1606,Z6390,Z1606,Z1606⟩,⟨(R Z2689 u20 20),(R Z7633 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4358 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R Z5486 u124 124),Z1076,Z1076⟩,⟨Z1831,Z6756,Z1831,Z1831⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4931 u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u57 Z1245 57),(R (R (R Z5669 u100 100) u106 106) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z6936 u28 28),Z2083,Z2083⟩,Z3376⟩,⟨⟨Z700,(R (R Z5054 u120 120) u124 124),Z700,Z700⟩,⟨Z1461,(R Z5868 u124 124),Z1461,Z1461⟩,⟨(R Z2451 u112 112),Z7300,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R Z940 u20 20),(R (R Z5361 u100 100) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1646,Z6502,Z1646,Z1646⟩,⟨Z2830,(R Z7749 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4473 u100 100) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),(R Z5518 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1911 117),Z6811,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z583 76),Z4953,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5705 u100 100) u120 120) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6999 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3441⟩,⟨⟨(R u71 Z733 71),(R Z5225 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1497 u125 125),Z6018,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u54 Z2561 54),Z7404,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),(R Z5276 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1566,Z6142,Z1566,Z1566⟩,⟨Z2645,Z7481,Z2645,Z2645⟩⟩,⟨⟨(R Z269 u38 38),(R Z4215 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1007 84),(R Z5407 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1701 65),Z6634,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2884⟩,⟨⟨(R u65 Z421 65),(R Z4627 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z5584 u120 120) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6866,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3260 u125 125)⟩,⟨⟨Z635,Z4990,Z635,Z635⟩,⟨(R Z1366 u28 28),(R (R Z5788 u106 106) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2336,(R Z7178 u28 28),Z2336,Z2336⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z5312 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,(R Z6310 u28 28),Z1591,Z1591⟩,⟨Z2665,(R Z7589 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R Z4286 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R (R Z5444 u100 100) u106 106),Z1023,Z1023⟩,⟨(R u107 Z1802 107),Z6726,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z462 u12 12),(R Z4699 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1209 84),(R (R Z5635 u112 112) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),Z6894,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3337⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5033 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1393,(R Z5846 u112 112),Z1393,Z1393⟩,⟨Z2415,Z7260,Z2415,Z2415⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z890 u20 20),(R Z5338 u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6410 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u117 Z2758 117),Z7667,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4394 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5494 u114 114),Z1082,Z1082⟩,⟨(R Z1842 u44 44),Z6761,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4938,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1265 121),(R Z5682 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z6941,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3385⟩,⟨⟨Z704,Z5194,Z704,Z704⟩,⟨(R (R Z1472 u30 30) u61 61),Z5962,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7325,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z3947 u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z947 84),(R (R Z5376 u106 106) u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1654,Z6526,Z1654,Z1654⟩,⟨Z2842,(R Z7761 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4490 u100 100) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u118 118),(R (R Z5530 u100 100) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z1954 102),Z6824,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4963 u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1319,(R (R Z5762 u106 106) u114 114),Z1319,Z1319⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7025,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3449⟩,⟨⟨(R u71 Z742 71),(R Z5232 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),Z6042,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u54 Z2572 54),Z7416,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32324 ok32324)
