import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s33871 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281637974068) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 8043735273822407524396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125358017388738) (lf 1044942874816839688) (lf 125358017388738) (lf 125358017388738)) (node (lf 132506789404901) (lf 8781587032269226901566) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 774704907479523466) (lf 8264898033328603856920) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 2751782949) (lf 8634085131775761973300) (lf 2751782949) (lf 2751782949)) (node (lf 114362968260748) (lf 8781587004781436207116) (lf 114362968260748) (lf 114362968260748)) (lf 8121147447)) (node (node (lf 117108257235091) (lf 8043537106642709839900) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 954865383637680186) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 7305793441184017317910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391789)) (node (node (lf 972861642219094152) (lf 8264916056523206393896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282290327) (lf 1008926171352268890) (lf 12282290327) (lf 12282290327)) (node (lf 6510338139) (lf 1044939578160955428) (lf 6510338139) (lf 6510338139)) (lf 3482023))) (node (node (node (lf 1597579) (lf 1008906381149601846) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 7822239241346715402292) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 6051198665889813790732) (lf 5973270597) (lf 5973270597)) (node (lf 15973834922) (lf 8781623064364780814404) (lf 15973834922) (lf 15973834922))) (node (node (lf 1433745) (lf 8855247886883911794712) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 8633913996089433210934) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966989007) (lf 6494019607249497178132) (lf 14966989007) (lf 14966989007)) (lf 3318163)) (node (node (lf 47832447000599) (lf 8412526031313100505116) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 8412679180088710447180) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 7231979445490303877146) (lf 48934106603545) (lf 48934106603545)) (lf 3408193)) (node (node (lf 120409073901723) (lf 7822239234749645635624) (lf 120409073901723) (lf 120409073901723)) (node (lf 335897) (lf 5682227753418909384712) (lf 335897) (lf 335897)) (node (lf 1008928926708908190) (lf 1044953871946547238) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359103))) (node (node (node (lf 319495) (lf 963886877818667092) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 837768494790950964) (lf 125905424130211) (lf 125905424130211)) (node (lf 99739700883462732043010058) (lf 7231799293808627335180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 8781623070961850581072) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731785) (lf 7822338305145354944536) (lf 2214731785) (lf 2214731785)) (node (lf 129204361732267) (lf 8855392018564662329398) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298487312) (lf 8781623037976501747732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244303)) (node (node (lf 7896026205551489900678) (lf 7527109337371195686940) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97318390276241) (lf 1053954471044661324) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709622509781) (lf 7674638256163890004000) (lf 123709622509781) (lf 123709622509781)) (lf 3391829)) (node (node (lf 88521223348365) (lf 954855488033030184) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 5903633718300100444168) (lf 4228341815) (lf 4228341815)) (node (lf 15101206689) (lf 7305766433879904206896) (lf 15101206689) (lf 15101206689)) (lf 83571944390680))) (node (node (node (lf 221195) (lf 123154631426144) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 954862085102796852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058123378647646346) (lf 7010555458514021908492) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192074449)) (node (node (lf 7674638256168252833928) (lf 8634040080386325397528) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351106279510458404) (lf 1008906380142968886) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 6494019608349008805910) (lf 1744981) (lf 1744981)) (lf 3211553)) (node (node (lf 48930482233353) (lf 8412697168098940895260) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499283) (lf 1026937271326900308) (lf 1499283) (lf 1499283)) (node (lf 14899962010) (lf 8781532972581023940640) (lf 14899962010) (lf 14899962010)) (lf 3539301)) (node (node (lf 6375858207) (lf 8486313016404165951532) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 6493992579054663139336) (lf 1597507) (lf 1597507)) (node (lf 127558718357668) (lf 1044953872617635888) (lf 127558718357668) (lf 127558718357668)) (lf 819747494782369803)))) (node (node (node (node (lf 155659) (lf 1053941275965161479) (lf 155659) (lf 155659)) (node (lf 88521223381137) (lf 8043744281021662281772) (lf 88521223381137) (lf 88521223381137)) (node (lf 6912925767) (lf 1044943974328483848) (lf 6912925767) (lf 6912925767)) (node (lf 131957033582820) (lf 1071984267414585406) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 253969) (lf 7895981166252251250712) (lf 253969) (lf 253969)) (node (lf 2751782921) (lf 8855464075059188760628) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 5903633724897170210836) (lf 5436465227) (lf 5436465227)) (lf 7986798679)) (node (node (lf 99516339658901) (lf 6641602571436743295004) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 1026922977675739194) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 8191237156723686408214) (lf 122610110881943) (lf 122610110881943)) (lf 3211569)) (node (node (lf 50031738724379) (lf 7527082322370501181480) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421721) (lf 1080983765390327898) (lf 3691421721) (lf 3691421721)) (node (lf 6376054815) (lf 1044957170347261988) (lf 6376054815) (lf 6376054815)) (lf 3473779))) (node (node (node (lf 873787397950750854) (lf 1080963975456096310) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11476983971) (lf 8412535051706494795828) (lf 11476983971) (lf 11476983971)) (node (lf 5973270537) (lf 7010429357724455305228) (lf 5973270537) (lf 5973270537)) (node (lf 1957999) (lf 1044949476047454278) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 7822239225953552613400) (lf 1695883) (lf 1695883)) (node (lf 1044931881915957412) (lf 7896125297933001785398) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714443) (lf 7305703368091958116372) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 84023517546408279848181766) (lf 810733702887145500) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3288703017) (lf 8412697194487219961932) (lf 3288703017) (lf 3288703017)) (node (lf 8120901719) (lf 8781505947684724785178) (lf 8120901719) (lf 8120901719)) (lf 3227975)) (node (node (lf 8043618172539944263818) (lf 8412535045109425029160) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 6493884492663606050824) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 7969786166841337839658) (lf 53332690018385) (lf 53332690018385)) (lf 3473791))) (node (node (node (lf 1368199) (lf 116556286296071) (lf 1368199) (lf 1368199)) (node (lf 125905692598437) (lf 8265060178308352278580) (lf 125905692598437) (lf 125905692598437)) (node (lf 113813212455107) (lf 7231817308207136849932) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913796814) (lf 1071984269562069086) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5436088337) (lf 8633995044390051610648) (lf 5436088337) (lf 5436088337)) (node (lf 129205167055019) (lf 8486466144289054965814) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085556881) (lf 8191048005539336503318) (lf 123709085556881) (lf 123709085556881)) (lf 3162391)) (node (node (lf 13745439023113) (lf 837755300651417628) (lf 13745439023113) (lf 13745439023113)) (node (lf 797232803100295312) (lf 8634040113371674230868) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123159866687700) (lf 8781442900588476366880) (lf 123159866687700) (lf 123159866687700)) (lf 3490135)) (node (node (lf 86321998758028) (lf 981877085797302312) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911309471) (lf 7674521149379438624776) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806307) (lf 1044939578966261808) (lf 6778806307) (lf 6778806307)) (lf 819740903416971292))) (node (node (node (lf 1269899) (lf 128652189565034) (lf 1269899) (lf 1269899)) (node (lf 100617059377319) (lf 8486466143189543338036) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921869) (lf 7969786150348663422988) (lf 44535388921869) (lf 44535388921869)) (lf 132507191877809)) (node (node (lf 10134659219) (lf 981868289704280088) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292621) (lf 1026920778652483638) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 7231916392896497319958) (lf 119311307415701) (lf 119311307415701)) (lf 3309861)) (node (node (lf 84122774184073) (lf 8486529180390187106332) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 8855491114249139077204) (lf 1482805) (lf 1482805)) (node (lf 745557) (lf 8781541979780278698016) (lf 745557) (lf 745557)) (lf 3457383)) (node (node (lf 14966595743) (lf 7822239236948668891180) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 1044931879700398088) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 7305793463174249873470) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 92368037412904)))) (node (node (node (node (lf 548883) (lf 98965107179572) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 8486511174787770613804) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127008023044291) (lf 8191291192222633558024) (lf 127008023044291) (lf 127008023044291)) (node (lf 1925227) (lf 1044943978355015748) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 7527082313574408159256) (lf 385035) (lf 385035)) (node (lf 3288670217) (lf 1035926878395613236) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 7010456383720266088468) (lf 5302214727) (lf 5302214727)) (lf 210014640652382)) (node (node (lf 810733705035423890) (lf 8855211860285916020764) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702695) (lf 1080966173204283450) (lf 11879702695) (lf 11879702695)) (node (lf 122060287959190) (lf 7674755344256643710998) (lf 122060287959190) (lf 122060287959190)) (lf 3473717)) (node (node (lf 85232590957989897410068490) (lf 8264952085320225423400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991287) (lf 1080987063925211232) (lf 991287) (lf 991287)) (node (lf 123710025195679) (lf 7305766428382346068006) (lf 123710025195679) (lf 123710025195679)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 981886982677020730) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 819754096281436212) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973352457) (lf 7674512144379207122956) (lf 5973352457) (lf 5973352457)) (node (lf 7584211023) (lf 8781623065464292442182) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433759) (lf 8412535036313332006936) (lf 1433759) (lf 1433759)) (node (lf 1044931881915941000) (lf 8633995060882726027318) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125297862) (lf 7674701299961603538964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293449)) (node (node (lf 100615985504407) (lf 7896026204447548293148) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672337) (lf 981896877006602316) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769429) (lf 1044953871141240858) (lf 66526963769429) (lf 66526963769429)) (lf 3424585)) (node (node (lf 18143888236565) (lf 7822257249148155150376) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 5534689829625983565832) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321433) (lf 1044939578563608618) (lf 15101321433) (lf 15101321433)) (lf 756688309341978648))) (node (node (node (lf 2751668233) (lf 117656804851798) (lf 2751668233) (lf 2751668233)) (node (lf 1026915284316102818) (lf 918833288083767348) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 129206375243971) (lf 7305631306099873546252) (lf 129206375243971) (lf 129206375243971)) (lf 1076488969238724782)) (node (node (lf 11879456909) (lf 8043735262827291246616) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695816810634) (lf 8265123229802647207990) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1008921229322190992) (lf 7674566193072293806102) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293463)) (node (node (lf 48930482233367) (lf 918820093944234012) (lf 48930482233367) (lf 48930482233367)) (node (lf 1080961229026295952) (lf 8486484175180238897236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123159866671256) (lf 7969849211738563002400) (lf 123159866671256) (lf 123159866671256)) (lf 3318163)) (node (node (lf 2214846487) (lf 1053934679835361320) (lf 2214846487) (lf 2214846487)) (node (lf 105015844126878) (lf 6493974564656153624584) (lf 105015844126878) (lf 105015844126878)) (node (lf 195719848542276) (lf 7674737344151785357360) (lf 195719848542276) (lf 195719848542276)) (lf 1008892087766876188))) (node (node (node (lf 80999653353768227677749252) (lf 6715317487938654404632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 8265123228703135580212) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167947789) (lf 7453340366678639755276) (lf 5167947789) (lf 5167947789)) (lf 16174948529)) (node (node (lf 1237139) (lf 1035911485232824344) (lf 1237139) (lf 1237139)) (node (lf 96768634470564) (lf 8855491097756464660534) (lf 96768634470564) (lf 96768634470564)) (node (lf 118761551593620) (lf 8781442895090918227990) (lf 118761551593620) (lf 118761551593620)) (lf 3260711)) (node (node (lf 119307280507017) (lf 1035913684256079900) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148048020) (lf 981902374564741206) (lf 12148048020) (lf 12148048020)) (node (lf 794701) (lf 1044953871543894048) (lf 794701) (lf 794701)) (lf 3457387)) (node (node (lf 12819095703) (lf 7527109346167288709164) (lf 12819095703) (lf 12819095703)) (node (lf 5704884293) (lf 7969849198544423469064) (lf 5704884293) (lf 5704884293)) (node (lf 131407277777063) (lf 1044942878440718398) (lf 131407277777063) (lf 131407277777063)) (lf 963864887586111532)))) (node (node (node (node (lf 1335431) (lf 954863185621057590) (lf 1335431) (lf 1335431)) (node (lf 1008894837687255184) (lf 1053936878858616876) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1035945575395639430) (lf 8781623031379431981064) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545428901930) (lf 1044949475913236548) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81605370723245044590002182) (lf 8264952076524132401176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318121824393) (lf 7822257256844736544822) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 7231844334202947633172) (lf 7449731143) (lf 7449731143)) (lf 1974497)) (node (node (lf 954862087519273109) (lf 7822230220953321111580) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819226795) (lf 8486457149184428113996) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 8781623039076013375510) (lf 1777753) (lf 1777753)) (lf 3473723)) (node (node (lf 102814874558611) (lf 8855247895680004816936) (lf 102814874558611) (lf 102814874558611)) (node (lf 434201) (lf 1053968764695822438) (lf 434201) (lf 434201)) (node (lf 122610245099679) (lf 1044939578295173158) (lf 122610245099679) (lf 122610245099679)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 954875280517398604) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 8412553066105004310580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061658411016) (lf 8781316788803793485836) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 110620845065368920025317422) (lf 1044953874362466378) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 819738703118647320) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 8265096208204882935862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965261) (lf 8781541973183208931348) (lf 7583965261) (lf 7583965261)) (lf 3260685)) (node (node (lf 118209782210711) (lf 8486322014807327686684) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494582086001678942224) (lf 1026932873280389196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120967257) (lf 8781415878990712094752) (lf 8120967257) (lf 8120967257)) (lf 3195211)) (node (node (lf 10477894764999764770828) (lf 8265060171711282511912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911211163) (lf 7231790284410349322248) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 1044953872214982698) (lf 15101321377) (lf 15101321377)) (lf 819738704393715736))) (node (node (node (lf 83572548509830) (lf 119855828107354) (lf 83572548509830) (lf 83572548509830)) (node (lf 1368103) (lf 8412670159695316156468) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 7969732107153134878732) (lf 129207314768067) (lf 129207314768067)) (lf 202317723713584)) (node (node (lf 14026940553) (lf 954846691940007960) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131685) (lf 8412724203990356328502) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8781370837496880168982) (lf 5839167571) (lf 5839167571)) (lf 3277083)) (node (node (lf 2214797333) (lf 8855392004271011168284) (lf 2214797333) (lf 2214797333)) (node (lf 1482915) (lf 8412724220483030745172) (lf 1482915) (lf 1482915)) (node (lf 52232909840411) (lf 7305793446681575456800) (lf 52232909840411) (lf 52232909840411)) (lf 3391845)) (node (node (lf 4228112411) (lf 7822230229749414133804) (lf 4228112411) (lf 4228112411)) (node (lf 516129) (lf 7674566185375712411656) (lf 516129) (lf 516129)) (node (lf 128108474179749) (lf 7969930285327948841008) (lf 128108474179749) (lf 128108474179749)) (lf 85771236081692))) (node (node (node (lf 95118293082253) (lf 8412417942723020161048) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707362447494) (lf 8855419039062914973748) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713566560397) (lf 1044942875085275148) (lf 112713566560397) (lf 112713566560397)) (lf 203417570787410)) (node (node (lf 46731190542357) (lf 6641584557038233780252) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 8486421110491804434490) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 7969849206241004863510) (lf 52232775720983) (lf 52232775720983)) (lf 3244331)) (node (node (lf 119307817394313) (lf 6641602578033813061672) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691307031) (lf 1035945570093285462) (lf 3691307031) (lf 3691307031)) (node (lf 630813) (lf 7969786163542802956324) (lf 630813) (lf 630813)) (lf 3375473)) (node (node (lf 1318945) (lf 7822338316140471222316) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 7453367386077380771848) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857454854310) (lf 1044943977952362558) (lf 130857454854310) (lf 130857454854310)) (lf 918833289358835764))))) (node (node (node (node (node (lf 155653) (lf 1008905281906409524) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 8265096202707324796972) (lf 88521357631641) (lf 88521357631641)) (node (lf 125358554259650) (lf 7674737322161552801800) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108608659625) (lf 8191327250706466537534) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 918820095555379338) (lf 756688308335345688) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 22542605918217) (lf 8855446060660679245876) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 8191327223218675843084) (lf 112713499443340) (lf 112713499443340)) (lf 974951)) (node (node (lf 99516339626131) (lf 8264898035527627112476) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 963872582892437562) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 7453367393773962166294) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3457325)) (node (node (lf 972865490711134344) (lf 774711502937882664) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 1026940569861783642) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 8781505953182282924068) (lf 6510338135) (lf 6510338135)) (lf 3359091))) (node (node (node (lf 1335443) (lf 1008906381418037302) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 7896026217641687826484) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 6124985642184786214924) (lf 4765294601) (lf 4765294601)) (node (lf 130857655943338) (lf 1071984267817238596) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695889) (lf 810731503863889944) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 8855274924974350483510) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040730831) (lf 8781415872393642328084) (lf 16040730831) (lf 16040730831)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 8486313007608072929308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 8855401037858544992332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288983) (lf 7969849208440028119066) (lf 6510288983) (lf 6510288983)) (lf 3473729)) (node (node (lf 120409073868947) (lf 7896026211044618059816) (lf 120409073868947) (lf 120409073868947)) (node (lf 991273) (lf 5903588682303826657288) (lf 991273) (lf 991273)) (node (lf 1008928926440472734) (lf 8781623047872106397734) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3383707))) (node (node (node (lf 581639) (lf 981901276328181844) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 7822338320538517733428) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 7453160222693544607756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 1044957173300052048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473609) (lf 7896125281440327368728) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 954863184614424630) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 5903651740395191353366) (lf 123709085573325) (lf 123709085573325)) (lf 3260687)) (node (node (lf 7896026205551422750854) (lf 7822257242551085383708) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 1080976068808933452) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441764505) (lf 7969786161343779700768) (lf 119311441764505) (lf 119311441764505)) (lf 3490133)) (node (node (lf 720662262378037388) (lf 8265105207707556298792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516155) (lf 7010438362724686807048) (lf 516155) (lf 516155)) (node (lf 1013431976446263456) (lf 7674701315354766327856) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 83572212826136))) (node (node (node (lf 352267) (lf 125353654681700) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8043744285419708792884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 7231916387398939181068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192074417)) (node (node (lf 1204243) (lf 8855401009271242670104) (lf 1204243) (lf 1204243)) (node (lf 1351104630041640972) (lf 8486529194683838267446) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933397) (lf 7453250300183650320406) (lf 5704933397) (lf 5704933397)) (lf 3244321)) (node (node (lf 5972959257) (lf 981870488727535644) (lf 5972959257) (lf 5972959257)) (node (lf 1532067) (lf 8634112170965712289876) (lf 1532067) (lf 1532067)) (node (lf 122060489179290) (lf 7674737335355692335136) (lf 122060489179290) (lf 122060489179290)) (lf 3359079)) (node (node (lf 10805829787) (lf 8633886968994110799916) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 7010510420318724866056) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 8781623053369664536624) (lf 1892455) (lf 1892455)) (lf 1035920282600914984)))) (node (node (node (node (lf 286731) (lf 1053941277911760948) (lf 286731) (lf 286731)) (node (lf 123705863938201) (lf 963864886311043116) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 8781541966586139164680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541542568) (lf 7674737355146901635140) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 385041) (lf 774702706844860440) (lf 385041) (lf 385041)) (node (lf 3288670245) (lf 1026919679140855860) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 7305586274501646270484) (lf 5436465223) (lf 5436465223)) (lf 7986667575)) (node (node (lf 117108525703317) (lf 6715389547731715719196) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 1035930176930496570) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 7674737329858134196246) (lf 119311441649815) (lf 119311441649815)) (lf 3375413)) (node (node (lf 50031738740763) (lf 7822230227550390878248) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623157) (lf 1026943868396666976) (lf 8120623157) (lf 8120623157)) (node (lf 105784551419033653416149022) (lf 7453250308979743342630) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619))) (node (node (node (lf 872488965) (lf 100064618807350) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 8486322028001467220020) (lf 1368227) (lf 1368227)) (node (lf 5973352517) (lf 7231790286609372577804) (lf 5973352517) (lf 5973352517)) (node (lf 62129856929895) (lf 8781587036667273412678) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 7896026202248525037592) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 8043699250522946633782) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972615) (lf 7674638249566820237332) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 84023517546408279781031942) (lf 6863008536317934354460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 26941055115281) (lf 8486484170782192386124) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973401625) (lf 7969876230037792391194) (lf 5973401625) (lf 5973401625)) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 8486322021404397453352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 7231754255613330292744) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 7231979454286396899370) (lf 53332689952801) (lf 53332689952801)) (lf 3506559))) (node (node (node (lf 1630343) (lf 116557293224020) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 8412634130898297126964) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416455883) (lf 7305604284502109274124) (lf 120410416455883) (lf 120410416455883)) (lf 1080995317913796782)) (node (node (lf 5436219409) (lf 8855355973274968883224) (lf 5436219409) (lf 5436219409)) (node (lf 129205167022243) (lf 8634040096878999814198) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178579089) (lf 7010483406417541988374) (lf 132505178579089) (lf 132505178579089)) (lf 3211543)) (node (node (lf 1677910037) (lf 7822338307344378200092) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026328744) (lf 963886876543598676) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1008925627905638552) (lf 7231979448788838760480) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3391835)) (node (node (lf 87971467526284) (lf 1008898683561574440) (lf 87971467526284) (lf 87971467526284)) (node (lf 860289795624386718) (lf 7969669054559328321544) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 8781505959779352690736) (lf 7181492323) (lf 7181492323)) (lf 918820095219302428))) (node (node (node (lf 1400971) (lf 131949449314315) (lf 1400971) (lf 1400971)) (node (lf 127005338443943) (lf 8634040095779488186420) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 1044931879968833548) (lf 42336231399437) (lf 42336231399437)) (lf 16175145169)) (node (node (lf 10403094675) (lf 8855446045267516456984) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 8634112154473037873206) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497259716) (lf 7305703369191469744150) (lf 14497259716) (lf 14497259716)) (lf 3162407)) (node (node (lf 119307280507029) (lf 8855464061865049227292) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557072917) (lf 1053958869091172436) (lf 3557072917) (lf 3557072917)) (node (lf 745549) (lf 1044946174962384928) (lf 745549) (lf 745549)) (lf 3359083)) (node (node (lf 10671579287) (lf 8264961094718503436332) (lf 10671579287) (lf 10671579287)) (node (lf 111063963566275) (lf 7231979435594699227144) (lf 111063963566275) (lf 111063963566275)) (node (lf 13208400238163494748198) (lf 7453367415764194721854) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 92367030124555)))) (node (node (node (node (lf 548899) (lf 98964099989515) (lf 548899) (lf 548899)) (node (lf 1008894837821505688) (lf 1008900882584829996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023109831) (lf 1044949471886704648) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076604459) (lf 8781541999571487998020) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 7822230218754297856024) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 8855491096656953032756) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 7231817312605183361044) (lf 6375989323) (lf 6375989323)) (lf 210014640652350)) (node (node (lf 954848893111279762) (lf 774704905868115996) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819243183) (lf 8043735291414593568844) (lf 12819243183) (lf 12819243183)) (node (lf 118761685827734) (lf 8781587010278994346006) (lf 118761685827734) (lf 118761685827734)) (lf 3359035)) (node (node (lf 87421711769747) (lf 8412526037910170271784) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120623145) (lf 1035953266674679908) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162959) (lf 7674701309857208188966) (lf 123710025162959) (lf 123710025162959)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 1008908580441292858) (lf 1409392645) (lf 1409392645)) (node (lf 55528357437477) (lf 7527109350565335220276) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061658427460) (lf 7969660049559096819724) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 7584210991) (lf 8781650087062056714310) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695903) (lf 8486322012608304431128) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 918834387595395126) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7305793440084505690132) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 118208171548823) (lf 8043600157037493141532) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703081) (lf 8412724216084984234060) (lf 7583703081) (lf 7583703081)) (node (lf 8120901717) (lf 7674593220167616217120) (lf 8120901717) (lf 8120901717)) (lf 3457353)) (node (node (lf 18143888236557) (lf 8264979106917989695528) (lf 18143888236557) (lf 18143888236557)) (node (lf 172627285327898) (lf 5682263782215928414216) (lf 172627285327898) (lf 172627285327898)) (node (lf 123710025179297) (lf 8781505956480817807402) (lf 123710025179297) (lf 123710025179297)) (lf 810731504870522904))) (node (node (node (lf 79790579942186610048679940) (lf 117657073287254) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026919682362613922) (lf 7896161325630509187124) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 129207314784459) (lf 7674566187574735667212) (lf 129207314784459) (lf 129207314784459)) (lf 1974385)) (node (node (lf 14026940557) (lf 8265096191712208519192) (lf 14026940557) (lf 14026940557)) (node (lf 8633913990596238000266) (lf 8412697182392592056374) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080978823360118928) (lf 7969714098252183502870) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326231)) (node (node (lf 1677910025) (lf 8043735265026314502172) (lf 1677910025) (lf 1677910025)) (node (lf 1080961228892078224) (lf 8634058127770183745620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1794139) (lf 8191210140623480274976) (lf 1794139) (lf 1794139)) (lf 3342687)) (node (node (lf 4228128799) (lf 1080956277599633448) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 7010483398720960593928) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542244) (lf 7969885249331675054128) (lf 195719848542244) (lf 195719848542244)) (lf 1053928084040663068))) (node (node (node (lf 81000833945388945089052676) (lf 7822122132363240767512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6715398561535624495238) (lf 8412697181293080428596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12248998395249496195084) (lf 7969849200743446724620) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1085498367650955440)) (node (node (lf 1269907) (lf 1053925883742339096) (lf 1269907) (lf 1269907)) (node (lf 96768634470540) (lf 1053942376416755766) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 7231979443291280621590) (lf 1761367) (lf 1761367)) (lf 3309863)) (node (node (lf 88520954912905) (lf 8855491083462813499420) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 8486511197877514797142) (lf 1499191) (lf 1499191)) (node (lf 794653) (lf 8781623044573571514400) (lf 794653) (lf 794653)) (lf 3285391)) (node (node (lf 14966579351) (lf 7822257251347178405932) (lf 14966579351) (lf 14966579351)) (node (lf 6778626117) (lf 1044939576281907208) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 8781532989073698357310) (lf 128108608413863) (lf 128108608413863)) (lf 94567329103916)))) (node (node (node (node (lf 1597575) (lf 963870384875814966) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 1080958476622889004) (lf 1335331) (lf 1335331)) (node (lf 1035945575865442438) (lf 5534689831825006821388) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630361895557480490) (lf 8781587035567761784900) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 8412526029114077249560) (lf 1187979) (lf 1187979)) (node (lf 128104984289447) (lf 7896044233139708969014) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449862223) (lf 7305631310497920057364) (lf 7449862223) (lf 7449862223)) (lf 1966304)) (node (node (lf 1237015) (lf 7896017197248293535772) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 8634031101774372962380) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 7010483408616565243930) (lf 53332287348821) (lf 53332287348821)) (lf 3522875)) (node (node (lf 120407060603027) (lf 810740299956912168) (lf 120407060603027) (lf 120407060603027)) (node (lf 991285) (lf 1080990362460094566) (lf 991285) (lf 991285)) (node (lf 1008928926708973774) (lf 8781505954281794551846) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 981896878281670732) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 8486340042399976734772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 6051207673089068548108) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 1044957172897398858) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1140957193) (lf 7822257240352062128152) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 8412670160794827784246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 8781587009179482718228) (lf 62128917192781) (lf 62128917192781)) (lf 3293453)) (node (node (lf 6715326495144419672198) (lf 8633895967397272535068) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 8855473095452583051340) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510288921) (lf 7010555469509138186272) (lf 6510288921) (lf 6510288921)) (lf 3244363)) (node (node (lf 88521223397525) (lf 918826691014000680) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550758555) (lf 7305577260705321746440) (lf 12550758555) (lf 12550758555)) (node (lf 15101272273) (lf 8781623050071129653290) (lf 15101272273) (lf 15101272273)) (lf 837753102903230488))) (node (node (node (lf 92368641532038) (lf 119856096542810) (lf 92368641532038) (lf 92368641532038)) (node (lf 88858040197222780681601030) (lf 8486457135990288580660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 6494019602851450667020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1657386792661942320)) (node (node (lf 11879587985) (lf 8043744270026546003992) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131661) (lf 8486511180285328752694) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 6272631657866327261206) (lf 6107603027) (lf 6107603027)) (lf 3293467)) (node (node (lf 1677893641) (lf 954848890963263516) (lf 1677893641) (lf 1677893641)) (node (lf 1482899) (lf 8634085149367948017748) (lf 1482899) (lf 1482899)) (node (lf 12765570287405265141786) (lf 7674728328156437577760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424613)) (node (node (lf 6375596059) (lf 8043591158634331406380) (lf 6375596059) (lf 6375596059)) (node (lf 4228259873) (lf 7969714090555602108424) (lf 4228259873) (lf 4228259873)) (node (lf 15571132612) (lf 1044949474571059248) (lf 15571132612) (lf 15571132612)) (lf 810740300963545128))) (node (node (node (lf 112710479126669) (lf 702645112806801432) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 981883682867068980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 7674737324360576057356) (lf 114912724033677) (lf 114912724033677)) (lf 991351)) (node (node (lf 46732801155093) (lf 6715371533333206204444) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 8633995063081749282874) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 8191210135125922136086) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 720660063086346376) (lf 6862963506918730334248) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 1053959968602800214) (lf 34638307581975) (lf 34638307581975)) (node (lf 12839366270349736509468) (lf 1044931881579446308) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3408241)) (node (node (lf 2214830105) (lf 8043699245025388494892) (lf 2214830105) (lf 2214830105)) (node (lf 125908377182403) (lf 7674728314962298044424) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558852591782) (lf 8781541996272953114686) (lf 127558852591782) (lf 127558852591782)) (lf 954862086377865268))))) (node (node (node (node (node (lf 286725) (lf 1026919680415924276) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 8486457131592242069548) (lf 123705863954589) (lf 123705863954589)) (node (lf 125358554316997) (lf 7969885227341442498568) (lf 125358554316997) (lf 125358554316997)) (node (lf 132506789404841) (lf 1044953873557159998) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401546) (lf 6641602569237720039448) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670247) (lf 1008905280631341108) (lf 3288670247) (lf 3288670247)) (node (lf 114362968211596) (lf 1044953870201716748) (lf 114362968211596) (lf 114362968211596)) (lf 974935)) (node (node (lf 117108525670547) (lf 8412471988117571960860) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 981886981401952314) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215052822) (lf 7674728322658879438870) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522861)) (node (node (lf 972865490711117960) (lf 6715425583125804515368) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104465886920854) (lf 1035947769116541018) (lf 104465886920854) (lf 104465886920854)) (node (lf 6376087639) (lf 8781541981979301953572) (lf 6376087639) (lf 6376087639)) (lf 3391859))) (node (node (node (lf 1597587) (lf 1026920779659116598) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8043600170231632674868) (lf 11476967587) (lf 11476967587)) (node (lf 5973352519) (lf 6272559594774731063308) (lf 5973352519) (lf 5973352519)) (node (lf 15772237994) (lf 7969930297422576746566) (lf 15772237994) (lf 15772237994))) (node (node (lf 1302667) (lf 6863008534118911098904) (lf 1302667) (lf 1302667)) (node (lf 128104984289417) (lf 837769594302578742) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893198023) (lf 7010555462912068419604) (lf 13893198023) (lf 13893198023)) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 8633886960198017777692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 963882478497087564) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 8191210137324945391642) (lf 66526963769431) (lf 66526963769431)) (lf 3522881)) (node (node (lf 6862900449933387776138) (lf 8043600163634562908200) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 991257) (lf 6051162634893771505672) (lf 991257) (lf 991257)) (node (lf 1004422578034032798) (lf 7010555475006696325162) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408255))) (node (node (node (lf 1122439) (lf 1008922874092453972) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 7896125296833490157620) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385855918090) (lf 7674521151578461880332) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994831) (lf 1044957173836922968) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957257) (lf 8265060162915189489688) (lf 5435957257) (lf 5435957257)) (node (lf 129204227498147) (lf 8265105215404137693238) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595533) (lf 6272586621870053474326) (lf 132505178595533) (lf 132505178595533)) (lf 3293455)) (node (node (lf 1253401) (lf 8043618171436002656284) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 8265105231896812109908) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509721) (lf 8191147090228696973344) (lf 123709622509721) (lf 123709622509721)) (lf 3359063)) (node (node (lf 87971467575444) (lf 963862687287787560) (lf 87971467575444) (lf 87971467575444)) (node (lf 516151) (lf 7231799291609604079624) (lf 516151) (lf 516151)) (node (lf 6913040483) (lf 7969849220534656024624) (lf 6913040483) (lf 6913040483)) (lf 810733703893778460))) (node (node (node (lf 614411) (lf 126452897874022) (lf 614411) (lf 614411)) (node (lf 100616656707747) (lf 8265105214304626065460) (lf 100616656707747) (lf 100616656707747)) (node (lf 1679437) (lf 7305703363693911605260) (lf 1679437) (lf 1679437)) (lf 16175194321)) (node (node (lf 1543675923) (lf 963853891194765336) (lf 1543675923) (lf 1543675923)) (node (lf 1351106279510409228) (lf 8634103147273783115830) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704818709) (lf 8781415873493153955862) (lf 5704818709) (lf 5704818709)) (lf 3178789)) (node (node (lf 5972893705) (lf 8412724189696705167388) (lf 5972893705) (lf 5972893705)) (node (lf 1532051) (lf 8855473099850629562452) (lf 1532051) (lf 1532051)) (node (lf 14698496154) (lf 7969885240535582031904) (lf 14698496154) (lf 14698496154)) (lf 3408231)) (node (node (lf 10805829783) (lf 810742498980167724) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1044926382142177288) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1044957171152568368) (lf 61029808136231) (lf 61029808136231)) (lf 1053934681110429736)))) (node (node (node (node (lf 548875) (lf 1053941275965161483) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 8265123224305089069100) (lf 123705863938193) (lf 123705863938193)) (node (lf 118211393151171) (lf 7674755336560062316552) (lf 118211393151171) (lf 118211393151171)) (node (lf 131957033582760) (lf 7969885260326791331908) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 647185) (lf 6715425574329711493144) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 8634112153373526245428) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 7674521155976508391444) (lf 6376005711) (lf 6376005711)) (lf 206716307161176)) (node (node (lf 117110136316053) (lf 8412490002516081475612) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 8855491099955487916090) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 8191246163922941165590) (lf 122609976533143) (lf 122609976533143)) (lf 3391797)) (node (node (lf 85231410240267290920763402) (lf 7896017203845363302440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450601) (lf 1035951067651424352) (lf 450601) (lf 450601)) (node (lf 123710025195735) (lf 1044931881713664038) (lf 123710025195735) (lf 123710025195735)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 100063611633675) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 8633895980591412068404) (lf 1400995) (lf 1400995)) (node (lf 5436383241) (lf 7305577262904345001996) (lf 5436383241) (lf 5436383241)) (node (lf 7584211051) (lf 8191327255104513048646) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433735) (lf 8043600154838469885976) (lf 1433735) (lf 1433735)) (node (lf 1044928033423917192) (lf 8265060179407863906358) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714439) (lf 1044931880505704468) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 100615582834835) (lf 7527091322972686172188) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 8634058123372137234508) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882073) (lf 1044942876024799258) (lf 66526426882073) (lf 66526426882073)) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 8633895973994342301736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 172627486793770) (lf 7453115184498247565320) (lf 172627486793770) (lf 172627486793770)) (node (lf 53332287299617) (lf 7453340383171314171946) (lf 53332287299617) (lf 53332287299617)) (lf 3539327))) (node (node (node (lf 1122313) (lf 116557561659476) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 8486421107193269551156) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 7010483400919983849484) (lf 129206509478091) (lf 129206509478091)) (lf 1080995317913600174)) (node (node (lf 9731940489) (lf 918817894920978456) (lf 9731940489) (lf 9731940489)) (node (lf 6862972516324592599178) (lf 8855401025763917086774) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353681) (lf 7231844335302459260950) (lf 132506252353681) (lf 132506252353681)) (lf 3227927)) (node (node (lf 18143619768329) (lf 8265060165114212745244) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855234388183685070992) (lf 8265123246295321624660) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311374647448) (lf 7305766425083811184672) (lf 119311374647448) (lf 119311374647448)) (lf 3178845)) (node (node (lf 1302559) (lf 1026913082071089192) (lf 1302559) (lf 1302559)) (node (lf 105015844192430) (lf 8191029983444245594120) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 7674728336952530599984) (lf 1876069) (lf 1876069)) (lf 954848892238331932))) (node (node (node (lf 1663115) (lf 131950724448368) (lf 1663115) (lf 1663115)) (node (lf 127005875314855) (lf 8855401024664405458996) (lf 127005875314855) (lf 127005875314855)) (node (lf 5167996941) (lf 8781442889593360089100) (lf 5167996941) (lf 5167996941)) (lf 16175145137)) (node (node (lf 1220755) (lf 1008889887468552216) (lf 1220755) (lf 1220755)) (node (lf 97318390243469) (lf 8855473083357955145782) (lf 97318390243469) (lf 97318390243469)) (node (lf 14497259668) (lf 7674638250666331865110) (lf 14497259668) (lf 14497259668)) (lf 3211559)) (node (node (lf 88520954929289) (lf 1026906485001322524) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347742228) (lf 1080980466855444564) (lf 169328347742228) (lf 169328347742228)) (node (lf 745501) (lf 7969930276531855818784) (lf 745501) (lf 745501)) (lf 3391851)) (node (node (lf 12819095707) (lf 8633895976193365557292) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 7305766411889671651336) (lf 1613893) (lf 1613893)) (node (lf 13208400242012120989734) (lf 7674728344649111994430) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 92368305848360)))) (node (node (node (node (lf 1138823) (lf 98965375615028) (lf 1138823) (lf 1138823)) (node (lf 1008894837821505680) (lf 1026915281094344748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 963883583311200390) (lf 8191327221019652587528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098570) (lf 7969930296323065118788) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647199) (lf 7896017195049270280216) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 1053941276905127988) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 7305604288900155785236) (lf 7449731147) (lf 7449731147)) (lf 210014640521278)) (node (node (lf 954862087250813074) (lf 6715425576528734748700) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040468655) (lf 8265096220299510841420) (lf 16040468655) (lf 16040468655)) (node (lf 999917878962077846) (lf 8191327228716233981974) (lf 999917878962077846) (lf 999917878962077846)) (lf 3391803)) (node (node (lf 102815008792731) (lf 8486313014205142695976) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623129) (lf 1053967665184194660) (lf 8120623129) (lf 8120623129)) (node (lf 123710025162911) (lf 7969849215037097885734) (lf 123710025162911) (lf 123710025162911)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 102263642062906) (lf 2483134469) (lf 2483134469)) (node (lf 55528894308389) (lf 7822257255745224917044) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477224662940811272) (lf 8191020978444014092300) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7449960551) (lf 1071984267951456326) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695919) (lf 8633895965198249279512) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 7896161326730020814902) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965263) (lf 1044942875622146068) (lf 7583965263) (lf 7583965263)) (lf 3195149)) (node (node (lf 118209782161559) (lf 8264961085922410414108) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695639569) (lf 1008918474770874444) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973385241) (lf 7969741125347505913888) (lf 5973385241) (lf 5973385241)) (lf 3490121)) (node (node (lf 15944730714125) (lf 837761897721184296) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325099) (lf 5903624711100845686792) (lf 12819325099) (lf 12819325099)) (node (lf 15101321425) (lf 8781541985277836836906) (lf 15101321425) (lf 15101321425)) (lf 810731505138958360))) (node (node (node (lf 92919001391241) (lf 1008926172627337306) (lf 92919001391241) (lf 92919001391241)) (node (lf 1026919682631049378) (lf 8043735278220454035508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129206509461699) (lf 1044923083875680268) (lf 129206509461699) (lf 129206509461699)) (lf 62129856716849)) (node (node (lf 10805715081) (lf 8412670144302153367576) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695749628042) (lf 8855419040162426601526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670224) (lf 8191075027137100775446) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195163)) (node (node (lf 48929945346057) (lf 8265096193911231774748) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499317) (lf 8855419056655101018196) (lf 1499317) (lf 1499317)) (node (lf 6376087579) (lf 1044939577892519968) (lf 6376087579) (lf 6376087579)) (lf 3514795)) (node (node (lf 6375612447) (lf 6715425585324827770924) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 7231844327605877866504) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 1044943977012838448) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85769960259591))) (node (node (node (lf 81000834017446539126980612) (lf 7895909108658213191704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486285992611741450374) (lf 8486484157588052852788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 1044939576550342668) (lf 114912724082885) (lf 114912724082885)) (lf 974947)) (node (node (lf 1220629) (lf 1080947481506611224) (lf 1220629) (lf 1220629)) (node (lf 95119165653132) (lf 1080963974181027894) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775721043) (lf 7305766419586253045782) (lf 52232775721043) (lf 52232775721043)) (lf 3326247)) (node (node (lf 119307817394325) (lf 1053928082765594652) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309031) (lf 1008923972329013334) (lf 4228309031) (lf 4228309031)) (node (lf 696397) (lf 7969759141945038684196) (lf 696397) (lf 696397)) (lf 3309935)) (node (node (lf 14966841503) (lf 8264979109117012951084) (lf 14966841503) (lf 14966841503)) (node (lf 6778691653) (lf 8781505937789120135176) (lf 6778691653) (lf 6778691653)) (node (lf 131407143297191) (lf 7674737351848366751806) (lf 131407143297191) (lf 131407143297191)) (lf 819754097288069172)))) (node (node (node (node (lf 1204363) (lf 981884783385329718) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 6863008549512073887796) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 5682263784414951669772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 8191327254005001420868) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 8486313005409049673752) (lf 1187975) (lf 1187975)) (node (lf 128104447402121) (lf 8043618185729653817398) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448523) (lf 7674566191972782178324) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 30238650343447) (lf 8043591149838238384156) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 8855392030659290234956) (lf 12819226791) (lf 12819226791)) (node (lf 5973401685) (lf 7231844337501482516506) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 120409073885339) (lf 6863008542915004121128) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120606761) (lf 1080992561483350122) (lf 8120606761) (lf 8120606761)) (node (lf 8265145767599913156766) (lf 7969876236634862157862) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3219847))) (node (node (node (lf 73735) (lf 1008918476045942860) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 8633913994989921583156) (lf 95119098552483) (lf 95119098552483)) (node (lf 58829979623499) (lf 6272568601973985820684) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 8191327260602071187536) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731789) (lf 7896044216647034552344) (lf 2214731789) (lf 2214731789)) (node (lf 96218878664867) (lf 8486457137089800208438) (lf 96218878664867) (lf 96218878664867)) (node (lf 7584096337) (lf 8191327227616722354196) (lf 7584096337) (lf 7584096337)) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 8855256896282189807644) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 1035940072535146572) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 7231916398394055458848) (lf 66526963769369) (lf 66526963769369)) (lf 3391821)) (node (node (lf 88521223397517) (lf 8043735271623384268840) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155389082) (lf 7674512142180183867400) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622460577) (lf 1044957170749915178) (lf 123709622460577) (lf 123709622460577)) (lf 981868290979348504))) (node (node (node (lf 92369178402950) (lf 1026943869671735392) (lf 92369178402950) (lf 92369178402950)) (node (lf 88859811084653856798556166) (lf 8634031088580233429044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 7969759128750899150860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 202317723467824)) (node (node (lf 14027071633) (lf 8265105198911463276568) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 8634085132875273601078) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 6493992586751244533782) (lf 6107619411) (lf 6107619411)) (lf 3391773)) (node (node (lf 5972893717) (lf 963856090218020892) (lf 5972893717) (lf 5972893717)) (node (lf 1532087) (lf 1008922872817385556) (lf 1532087) (lf 1532087)) (node (lf 122610245001371) (lf 7969876233336327274528) (lf 122610245001371) (lf 122610245001371)) (lf 3457381)) (node (node (lf 4228112407) (lf 8264952087519248678956) (lf 4228112407) (lf 4228112407)) (node (lf 401441) (lf 8191075019440519381000) (lf 401441) (lf 401441)) (node (lf 15571132580) (lf 8781587024572645507120) (lf 15571132580) (lf 15571132580)) (lf 810740301231980584))) (node (node (node (lf 112711552868493) (lf 6641584554839210524696) (lf 112711552868493) (lf 112711552868493)) (node (lf 1384489) (lf 8412724202890844700724) (lf 1384489) (lf 1384489)) (node (lf 114362968260804) (lf 8781541968785162420236) (lf 114362968260804) (lf 114362968260804)) (lf 8121147495)) (node (node (lf 46732801187861) (lf 7527028272577902870556) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 918836586618650682) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1044939577221431318) (lf 52232641372183) (lf 52232641372183)) (lf 3326251)) (node (node (lf 7969714099905612644488) (lf 7822194198753371848744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292327) (lf 1080981566367072342) (lf 12819292327) (lf 12819292327)) (node (lf 1826911) (lf 7231979450987862016036) (lf 1826911) (lf 1826911)) (lf 3441009)) (node (node (lf 6509830173) (lf 8265060173910305767468) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 7969876220142187741192) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071984270166769830) (lf 1044946176975650878) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 963869285632622644))))) (node (node (node (node (node (lf 548869) (lf 1035926879670681652) (lf 548869) (lf 548869)) (node (lf 123705863954585) (lf 954857687056285740) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 8781623061066245931070) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918828892453707914) (lf 7822194189957278826520) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26940786663433) (lf 8486529193584326639668) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8781623033578455236620) (lf 1695823) (lf 1695823)) (lf 974903)) (node (node (lf 117110136283283) (lf 756690507358601244) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 1008908579166224442) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 7969876227838769135638) (lf 122610110881991) (lf 122610110881991)) (lf 3178801)) (node (node (lf 1269787) (lf 6862999535715749363752) (lf 1269787) (lf 1269787)) (node (lf 450613) (lf 1053962167626055770) (lf 450613) (lf 450613)) (node (lf 6376054863) (lf 8191327236412815376420) (lf 6376054863) (lf 6376054863)) (lf 3424627))) (node (node (node (lf 1597603) (lf 1053942377691824182) (lf 1597603) (lf 1597603)) (node (lf 1351843) (lf 8264961099116549947444) (lf 1351843) (lf 1351843)) (node (lf 5436399625) (lf 6493920523659648335884) (lf 5436399625) (lf 5436399625)) (node (lf 130857655943338) (lf 8191291226307494019142) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433739) (lf 7527091320773662916632) (lf 1433739) (lf 1433739)) (node (lf 792726454291169416) (lf 7822338321638029361206) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 7231916391796985692180) (lf 14966972619) (lf 14966972619)) (lf 3383707)) (node (node (lf 84023517546404981246148614) (lf 8855247889082935050268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7583703087) (lf 8265123241897275113548) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348761) (lf 1044939577489866778) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 8264961092519480180776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120508441) (lf 6272523563778688778248) (lf 8120508441) (lf 8120508441)) (node (lf 1843297) (lf 7305703380186586021930) (lf 1843297) (lf 1843297)) (lf 3441023))) (node (node (node (lf 1237127) (lf 1026937272601968724) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 8043699249423435006004) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291233317385788735498) (lf 7010456379322219577356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 1071984269159415896) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288604689) (lf 8412634115505134338072) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 8412679167994082541622) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 7010456384819777716246) (lf 132506252353741) (lf 132506252353741)) (lf 3326223)) (node (node (lf 18143619768341) (lf 8855274910680699322396) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030800529) (lf 8412679184486756958292) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709622493337) (lf 1044931881311010848) (lf 123709622493337) (lf 123709622493337)) (lf 3424599)) (node (node (lf 87971467575436) (lf 8265123222106065813544) (lf 87971467575436) (lf 87971467575436)) (node (lf 4228341815) (lf 7305586267904576503816) (lf 4228341815) (lf 4228341815)) (node (lf 7181475939) (lf 8191210149419573297200) (lf 7181475939) (lf 7181475939)) (lf 819740903148535836))) (node (node (node (lf 1155211) (lf 126453166309478) (lf 1155211) (lf 1155211)) (node (lf 127004935774371) (lf 8412679166894570913844) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388921925) (lf 7674638245168773726220) (lf 44535388921925) (lf 44535388921925)) (lf 16175194289)) (node (node (lf 1812127763) (lf 8265123213309972791320) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 8855464076158700388406) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 7010555464011580047382) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3195173)) (node (node (lf 88520954929301) (lf 1008892086491807772) (lf 88520954929301) (lf 88520954929301)) (node (lf 837769598329962642) (lf 1035944470581657684) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 794715) (lf 1044943975939096608) (lf 794715) (lf 794715)) (lf 3424615)) (node (node (lf 12819112095) (lf 6863008545114027376684) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 6494019600652427411464) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 1071984266475061296) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1080956277062172683)))) (node (node (node (node (lf 286739) (lf 1053941278180196404) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 981879284820557868) (lf 123705863905425) (lf 123705863905425)) (node (lf 127007486173379) (lf 7969930263337716285448) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957033566376) (lf 8191246189211708604484) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 253963) (lf 6862999526919656341528) (lf 253963) (lf 253963)) (node (lf 2751766537) (lf 8855473082258443518004) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 7969669061156398088212) (lf 7449747535) (lf 7449747535)) (lf 7449862207)) (node (node (lf 117110136348821) (lf 8486276978811053899804) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 1053944575440011322) (lf 11879702699) (lf 11879702699)) (node (lf 122060287959238) (lf 8781541974282720559126) (lf 122060287959238) (lf 122060287959238)) (lf 3424565)) (node (node (lf 85232590831888008332066826) (lf 8043591156435308150824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 450585) (lf 1053965466160939104) (lf 450585) (lf 450585)) (node (lf 123710025195727) (lf 7231979452087373643814) (lf 123710025195727) (lf 123710025195727)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 100064887242806) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8855256909476329340980) (lf 1351717) (lf 1351717)) (node (lf 5973254153) (lf 7453151215494289850380) (lf 5973254153) (lf 5973254153)) (node (lf 7584211047) (lf 1044953874094030918) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695879) (lf 8264961083723387158552) (lf 1695879) (lf 1695879)) (node (lf 1044931881915957384) (lf 8412634131997808754742) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040845519) (lf 8781442893991406600212) (lf 16040845519) (lf 16040845519)) (lf 3260681)) (node (node (lf 118207768879251) (lf 7822239228152575868956) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703085) (lf 8855419052257054507084) (lf 7583703085) (lf 7583703085)) (node (lf 6510288981) (lf 8191327230915257237530) (lf 6510288981) (lf 6510288981)) (lf 3342663)) (node (node (lf 1286173) (lf 819747499211669544) (lf 1286173) (lf 1286173)) (node (lf 172627486793754) (lf 7674476113383164837896) (lf 172627486793754) (lf 172627486793754)) (node (lf 123710025179345) (lf 7969849217236121141290) (lf 123710025179345) (lf 123710025179345)) (lf 702645114081869848))) (node (node (node (lf 2751602697) (lf 1008923973604081750) (lf 2751602697) (lf 2751602697)) (node (lf 810742502202319010) (lf 8855355988668131672116) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 120410282221763) (lf 7231844329804901122060) (lf 120410282221763) (lf 120410282221763)) (lf 1080995317645164718)) (node (node (lf 10805715085) (lf 7896161310237346398232) (lf 10805715085) (lf 10805715085)) (node (lf 8633859947400709554314) (lf 963870383869182006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898670284) (lf 7305631311597431685142) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3277079)) (node (node (lf 2214797335) (lf 8412634117704157593628) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026328720) (lf 8412697198885266473044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123159866687640) (lf 7674701306558673305632) (lf 123159866687640) (lf 123159866687640)) (lf 3277151)) (node (node (lf 2214846491) (lf 1035920281325846568) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192414) (lf 5903651732698609958920) (lf 105015844192414) (lf 105015844192414)) (node (lf 55531981545509) (lf 7969876242132420296752) (lf 55531981545509) (lf 55531981545509)) (lf 981870490002604060))) (node (node (node (lf 1155085) (lf 6641530511643681980440) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 963869284357554228) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 7231979437793722482700) (lf 44535388872717) (lf 44535388872717)) (lf 132506789224625)) (node (node (lf 10403111059) (lf 1026904285978066968) (lf 10403111059) (lf 10403111059)) (node (lf 792728653582860428) (lf 1035927977907241014) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295793812) (lf 1044931880639922198) (lf 14295793812) (lf 14295793812)) (lf 3227943)) (node (node (lf 119307817394327) (lf 8634112140179386712092) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148056213) (lf 8486484176279750525014) (lf 12148056213) (lf 12148056213)) (node (lf 794709) (lf 8781587015776552484896) (lf 794709) (lf 794709)) (lf 3441003)) (node (node (lf 14966579355) (lf 819749698234925100) (lf 14966579355) (lf 14966579355)) (node (lf 6778560579) (lf 7674701293364533772296) (lf 6778560579) (lf 6778560579)) (node (lf 131407277777095) (lf 7969876249829001691198) (lf 131407277777095) (lf 131407277777095)) (lf 810742500255236140)))) (node (node (node (node (lf 1204359) (lf 837769595577647158) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 1035922480349102124) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1035941177349128326) (lf 1044953869933281288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 8191291225207982391364) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647215) (lf 8043591147639215128600) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 1080962874669400116) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 7010483405318030360596) (lf 6375989319) (lf 6375989319)) (lf 210014103650366)) (node (node (lf 954862087519248530) (lf 7527082315773431414812) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11745452199) (lf 8412670172889455689804) (lf 11745452199) (lf 11745452199)) (node (lf 122060220711062) (lf 1044953870872805398) (lf 122060220711062) (lf 122060220711062)) (lf 3440955)) (node (node (lf 120407194837147) (lf 8633886966795087544360) (lf 120407194837147) (lf 120407194837147)) (node (lf 434217) (lf 1080989262948466788) (lf 434217) (lf 434217)) (node (lf 122610245099727) (lf 8191210143922015158310) (lf 122610245099727) (lf 122610245099727)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 102263910498362) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 8264979113515059462196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477229060987322376) (lf 1044916486805815308) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 7449960527) (lf 7969930299621600002122) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842271574581133446) (lf 8855256894083166552088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90067113590792198824411146) (lf 8043735279319965663286) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 7674737328758622568468) (lf 6510223437) (lf 6510223437)) (lf 3244301)) (node (node (lf 118209782145171) (lf 8412535038512355262492) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703057) (lf 8634103159368411021388) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865689) (lf 6494019613846566944800) (lf 66526426865689) (lf 66526426865689)) (lf 3162443)) (node (node (lf 18143888187405) (lf 7822338313941447966760) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325083) (lf 7010429355525432049672) (lf 12819325083) (lf 12819325083)) (node (lf 123710025113761) (lf 8191327239711350259754) (lf 123710025113761) (lf 123710025113761)) (lf 819738704125280280))) (node (node (node (lf 756688309946753158) (lf 1026940571136852058) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1026919682631073957) (lf 8265096207105371308084) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 129207314800843) (lf 7010501415318493364236) (lf 129207314800843) (lf 129207314800843)) (lf 202317723713616)) (node (node (lf 11879456905) (lf 8634031073187070640152) (lf 11879456905) (lf 11879456905)) (node (lf 1417261) (lf 981884782378696758) (lf 1417261) (lf 1417261)) (node (lf 1080987069898653840) (lf 1044923084546768918) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3244315)) (node (node (lf 5972893719) (lf 8412670146501176623132) (lf 5972893719) (lf 5972893719)) (node (lf 1532085) (lf 981901275053113428) (lf 1532085) (lf 1532085)) (node (lf 6107521051) (lf 8781505950983259668512) (lf 6107521051) (lf 6107521051)) (lf 3375461)) (node (node (lf 2080595991) (lf 7527082324569524437036) (lf 2080595991) (lf 2080595991)) (node (lf 516145) (lf 7305631303900850290696) (lf 516145) (lf 516145)) (node (lf 195719848296484) (lf 8781541988576371720240) (lf 195719848296484) (lf 195719848296484)) (lf 85770967646236))) (node (node (node (lf 81000834017453136398098442) (lf 8043483061248158040088) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8486322021408760414342) (lf 8634058110177997701172) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 7305793435686459179020) (lf 114912724082829) (lf 114912724082829)) (lf 811091)) (node (node (lf 29139004497941) (lf 6346436651858344083484) (lf 29139004497941) (lf 29139004497941)) (node (lf 96768634421388) (lf 8043699252721969889338) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775721031) (lf 7674701301061115166742) (lf 52232775721031) (lf 52232775721031)) (lf 3195179)) (node (node (lf 119307280490633) (lf 1080949680529866780) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309015) (lf 1026938370838528086) (lf 4228309015) (lf 4228309015)) (node (lf 696349) (lf 7010555471708161441828) (lf 696349) (lf 696349)) (lf 3342703)) (node (node (lf 8191210140627843104918) (lf 837764096744439852) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 7305793433487435923464) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857454854342) (lf 7969885257028256448574) (lf 130857454854342) (lf 130857454854342)) (lf 819754091852234763)))) (node (node (node (node (lf 1335435) (lf 981884783653765174) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 7527091336166825705524) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 5903624713299868942348) (lf 5436399685) (lf 5436399685)) (node (lf 15973834954) (lf 1044953873959813188) (lf 15973834954) (lf 15973834954))) (node (node (lf 1302673) (lf 8633886957998994522136) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 8412553067204515938358) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 1044923084412551188) (lf 14027448519) (lf 14027448519)) (lf 3252619)) (node (node (lf 47830836387863) (lf 8264952078723155656732) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 954875279242330188) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 7305631313796454940698) (lf 66526426882133) (lf 66526426882133)) (lf 3375425)) (node (node (lf 120407194820755) (lf 7527091329569755938856) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120606745) (lf 5460866824533992112136) (lf 8120606745) (lf 8120606745)) (node (lf 1008928926708973726) (lf 7969930279830390702118) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3416479))) (node (node (node (lf 188423) (lf 112159515148364) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 8855274923874838855732) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979639883) (lf 6493929530858903093260) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 1044953874765119568) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 837753101628162072) (lf 3288473613) (lf 3288473613)) (node (lf 102816082665643) (lf 8634031089679745056822) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965201) (lf 1044953870738587668) (lf 7583965201) (lf 7583965201)) (lf 3211535)) (node (node (lf 7896026202252887867526) (lf 819740902141902876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849705) (lf 8855491109851092566092) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120901657) (lf 7305703374689027883040) (lf 8120901657) (lf 8120901657)) (lf 3342673)) (node (node (lf 86322065875085) (lf 8265096200508301541416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 7969660047360073564168) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 7231979457584931782704) (lf 15101272225) (lf 15101272225)) (lf 1008889888743620632))) (node (node (node (lf 106507) (lf 123154362990688) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 8855392017465150701620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478226456714) (lf 8781415867995595816972) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175194345)) (node (node (lf 14027202705) (lf 8412679151501408124952) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 8855446061760190873654) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 7969741119849947774998) (lf 5839151123) (lf 5839151123)) (lf 3178785)) (node (node (lf 2214797321) (lf 8265123215508996046876) (lf 2214797321) (lf 2214797321)) (node (lf 1499299) (lf 8855464092651374805076) (lf 1499299) (lf 1499299)) (node (lf 14899962058) (lf 1044942876427452448) (lf 14899962058) (lf 14899962058)) (lf 3506533)) (node (node (lf 6375596055) (lf 8412526040109193527340) (lf 6375596055) (lf 6375596055)) (node (lf 175926021586976) (lf 6272631650169745866760) (lf 175926021586976) (lf 175926021586976)) (node (lf 15369535652) (lf 8191327243009885143088) (lf 15369535652) (lf 15369535652)) (lf 819747500218302504))) (node (node (node (lf 112711552966797) (lf 6715371531134182948888) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663461) (lf 8486511179185817124916) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 7969930265536739541004) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147479)) (node (node (lf 86321931657363) (lf 7822176177757792567324) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 8043735281518988918842) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 8781505945485701529622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375405)) (node (node (lf 972865490711134356) (lf 8043555127638289121320) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819292311) (lf 8486511200076538052698) (lf 12819292311) (lf 12819292311)) (node (lf 53332690034775) (lf 7969849213937586257956) (lf 53332690034775) (lf 53332690034775)) (lf 3457393)) (node (node (lf 6509830169) (lf 918828890037256236) (lf 6509830169) (lf 6509830169)) (node (lf 116561924366530) (lf 8191237149027105013768) (lf 116561924366530) (lf 116561924366530)) (node (lf 130857387475110) (lf 7969930293024530235454) (lf 130857387475110) (lf 130857387475110)) (lf 981883684142137396))))))
set_option maxRecDepth 524288 in
private def p33871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1172230c06d08c109ee024827a84ef012413b4275809209d213cc04904f10b5603582d4859b01ac16642cf80d60b3a168c06b05a139960358e6485a701ac16944178096105a09dc0470275050602381408287011c0a1408380ce020a09fc047027d04f6023813c834f01a40d341a580d206920d5c0690355106602584188837012c20d441580961052745c3e91d153e0e06c8e789cab012472a4f81819a3bba772c1e5008e059c7724f7f84161a6a381c7810e053df602381e502da04ea02cc04702da035402c4f3583b201041bd8f349ef716f426a4f798b66084a20ec04b08393dde0f485a49e970a1c7a54f758aca16827b9c0dd09a53d2e0618f4a9ee30de43794a098b0628220a3c0e5028e048a7b7c06903de3b6a02dc04500b53db60758028941f276c1cd8a0e8def1bdc15d4f6b863619427b4c0d51ddd1b0e0228f6881331b0c04c4f698a8a01627b3c0df1ec7127c05b4edb81be24ae25080b6921f243c03a478b878a24aa366c2a500b51b060238eda80af05a402b46bd807a026401e86bd0d821e6c3c586a90d9a014c7b181229ecb16cc2894f6384fa0dcc1394ef59dea0262769c3031da53d8606f8f5e8e731e7439c4f5f80d60c3c05b445f80da117a77bc345016d2bee04c8ef70249118e036846295f32bec31a8af89ebb012418880b69eb307640308f589eb70dec3794f5981ce0dec78b4f5781460d427a9cf5308c53d5601580749ea7006c05b4ed99db202627a8c4cb016d3d3e01e814d02493d3635e80989dab3b5412e4f4b82a61bca3c2c79f0f0a19e24cec3c313393d2633783509dff00f4141802f00a53b8e0a680c1050e0bf4379c03d1dfe1d44379825b001e00147714eff807a1ac43688efe9deb3bd41304f478cde0d327a2c2d706913d0e77c86d68df71d4437d4f41808e07cc284813c9e7f094c11282f28e5f1c74397490f921e026279ec2eb1e77089412746bf8d7e026279cc223049d3cde35686b69e6b039c09142b787560ada3d5c0490f553cce18983d09e63018c15b4f2f83c6072a796c7a50e2b1e7c38a473f808a035c02d46bb8df61d4435d46a38d461cfa795c31104e53b3631485fe8f570c44766474b8f3e1d2a3c8cef90df11d263c987908d8b1b1404c47418e921d543d5471f8f3e1d02389c71f0e253ca634285830d293c9e0f683d49e0701147814f25878e0eba3d0c7a30f423b02791ca0f0b0a282a790c4a3016d3c7e25785a09e3b03340404ee985721bde04c8ee90ded3c6e2d785129e3308842f282628ddf1e2c37746e38dc61ab63c586ac9e2f00fc04c8ef702553c563d187129e2703742de82168e130f9c24243398dee1c2419c46b58f3a1ad2383c70706711a9e3ab86a70f421a52788ce5d0ead3c3e2e98edd8cf23b743ab4f0780c601041108f0705721bb4786c79d0ded3bd677a86ee92d30104783490f8d7a1e6c359408180ce0202363c90f124608dc4b446a381321a8c3634f0b8d820262394c78b0e513c2637987510e593c1e110825c9e0b07041084f03828a0162780c3e309fa102a34fc1531da11a7601f80c30522054c04c86bd0d821a7434f86a90d9a3bfe029800302451c263ce87089dfb01b424e80b69df73bdc04c4ef39de6026277cc78b0d993bde3668ef58f161b02779c6c31d1e048a4f0c63513c11b263cd86c89dbf00fc01780c1029a3b4602980991da21aa236cc7730db11bae76f86ea9de3075c0914eef808a0162776c79b0dd53bae02280568dab1e7436a4ee98f3a1afa773c6df04013b6676c86c4835301a40d44ee581d204ea367c6cf0ee61bc2771c12300a63b863648edf8f361aa276ec7a30f053b6e0b680589d1301b47444ed984b61a8635086f29daf1e943b6c79f0ed93b5637980990d421b120d6c06903593b4e110825a835b03bc0d6470781321c1c768c79b0d793b3e024831d1d9b088c139405d808a0172765c7a90eff1964352c6a50efd3b2633d86931cbf397c3464ec7804e093a762c4b308f90f3e03481ac879b0f3c05883cc9d8719f43464ec18cf61a5275fc20903951c363cf870c9d7b1a2420484fe9d7707d41e88eb9816a168a75bc35f0051277e1cd89de9d6b089c014471f8d4e1c7a759c6870d293ac608784ec9d5f0824756c10b03893aae2a18ea9821613b2753c523081238c23c3c7870cf11d163d187449d4b0ef41b182ce8e1f1e4c3874ea380f608340e34ea186320b3274fc317059d3a761fe847c9d37114c23e44d78d22195c3d087a30ef1133e26780a309ad3a6601283fe9d2f0dbc07681109ce70fa47394e9580da12941f484629d271a643074e91884a3022395c72b1d1f1dcc3674e8d815202bc0144e8b8096129420a4e89894e118a743c4af016d3a1606a804502f20162741c0e90225086604e80ab0429084e10c809f04253a062db8e7f8942135273ec0b1042939ee02280d7053e016a73cc0450546016a73bc0db069d39d618a864e9ce701b4252845a9ce3092c2f04e6f893e167e02583e5082d166e2cf80b30b3539b602280d900b539ae02280d900b139a624f84149ccf09140144e6584520b32731c78f0eb31e7c3ac4e618bea395272fc78d1cbb1e8c3d04e5b849209344cc4e59865e197272bc3c107593956114831704f5394e2948539158939461c883a3134e14944d14e4f865e0b82726c4b9097a2cd2725c4090865) (ReplayFast.packedGroup 6 0x207e26a8480902f423c84988170722207a40bd08b102e0e4405480a700da01ac03487c91046062434c8fb91052188c1e188270c5a34a2849d08b072215cc3e450919a4635440d98c72a11f01b40348564a11b019c034820b038d422e033806921123b940e4508980ce01a40e3508780ce01a40e44c918ece1e9a623cc91036e311a842c1b1036630a240bc817106d20c62c08830902f0e4440b5083862e08a413a50819dc2048a83fc31104460a4c13a507d8cea19dc27f507b826a13ac28885130956167a83ccf15075941de03182fb0d8941d6111829704e941ce2d985a2a0e312541f185e5081541be0738afa9a43352c0d98d20a0db0c240f08f0a82ab05540944c7188ce11bc638506b83da0ee40d250698d061a4a833c4ad08354196337849f09a5363618782e717d308941664be597ca2fa41448d8c97cb0a141488be48f431e843c65059808e4162831c5411d6141862e385d4a0bf196482ec6a50f29416e6198155183541660258514a0af03740678c308d770b6c03886bb1e6141562fa827aa0a73cdc038505180d60c6405b504f8c423a52826c0e501ce3072825c0f3079d2bee01f8afaa093028c050864ca08f0bec10f82d905714116051805aa08707ac0778142a083141c81fc4ab0835409e25290269df7074477d8128a07b0ee4750503b8cea1a421a9c0d101090d2e1a980a1069540e615a862d1b6540de03f81ca897712ec26b4cdf86ee337a81ac5c50ba540ce2f490318ec61d5a787c5c51e1d40be1e28eb2a05b03ac0d2502b8c5a1a4a814c4530c3d409e1f48416a04b17443aa876ea04701fc17b50218d4a197280fc0d30109407623c901b87ce0ffa80cc51909d9405e33d868ca02b114c7ef455b8b0a156a806c67b08a6157c806861ea0270ff42775011826a145a807c24b06e14036314857d0d21402e0ce900988a61592803c3fd0bbd40162be8560a00718b430c500180fa12027ffc3c307613ff6229855e9ff706742b04ff986320f4277bc33d1ded3fde1068205016d3fd616386209fe701940318fee9fe3043c1b847498e921dba266c4a1099a02da7f7c5c70c353c9e18c83b91e4d1cb6020872d0e521a84785800b04b93fb603284950e6d34963b486788e13117c3848462999333240eb8fec9993332466381df1a4933260ee81d903c233227e1c0dd1f853fb60ed81d919f53fae180830d18c11cae01f84fd0f121cac0954fe7806600fc05e8fe7028e3fa636486b29fcf06dc0384f7d81de3df22cbc5970abd3f960f580ef03493d1e1508f469fc70ddc09146b580e21ad41004fe181e60d5c0d24fd581ae3f527eecfdd0abd3f7e2c6855e9fbb04ec0a18509030906a62af81a886730b6410f83389db30184020830903b23b6237bc063060a0eac37b4fdb893e105a7ecc4a30c9d3f5e0f383d09fab0a9402d47918f220aea7e9c21d1dfe1bac12d4fd1895a105a7a4c0df1e913f3e0f9813a9f9b0de40914fcb8ca618e27a6c3030442018c0208f0b0d8a1bbc37d8f4c9f930c54331834c9e0b059c7824fc78b8a17527e2c0db0b8213427e1c5b704293f061d581d903193efe1e88fbd86ba0f4a743c1f51d0d3eee07681129f7318943264fb78c7a02da7dac0d71ddd1b8610080730d6b1ad43704fb3895e3e527d8c3e508293a1e1908e869f5312ac7d44faf86f23bc47d6c6cf04c13eae25085a29f53143420d46e38dc608027d3c3791de13e9601382529f4716b41004fa1893e13427cfc3e50a0e10527cec3e507fd3e6e01384009f33089c1284f9789fa04aa773c7371dcd3e56190864e9f2708fc0144f91844e093a7c7c37307953e361f2841c9e9b096c7a682ba9f1713cc2f1841c9f13089c12a4f87895a167a7c2c0e902750ce617d833905713d9e19083d09eb33b4c3678ef09eab17642014f4f819a016a7a6c37307520f2a78cc3e508013c1e069847b01093c061f284029deb056c0294ee380a63b847784edf86420f4a76ac0dd09a13a460a68ef08d7b012435e490f80be243a3d1c0411da91e7e0208ef48f3b074476f42b780c60ada3cdc3091eb11e4e0218f188f13124c780414783a2051a366c04b0d991e1e0258f668f0707447a7478183a23b8a3bbc05f1ea91dd61818f068ee710c47484053807a014a0c6c0610319096e020825a80eb017c03a42b980c60ae20c7c061031d0646030819080e3017c038444380ca110a205c0430815097e020825e84c70104131425d80820972130c04104c104ae01f812a824b00fc0924127807e049a094c03f0251048e01f812288830194220444580ca1112039c05f00e501de02f80768577018c15d444780ca111a02bc04700ad1d9e3c987868eb71e4c3b347478f261d1a398c7930e611d563c9875a8e7b1e7c39e47018f3e1c0236ec79f0db91cde3cd8f4c8e4f1e6c39b47258e4e1c9238dc7270e351c1639387048e871d543a147358eaa1cd23b8c7810ee11da63c087688e671e04399475d8f021d723a6c7a30e991dae3d1876a8ec71e8c3b1471d8e3a1dda3a9c71d0ea51d463a887748dd31d44374474f8ee61d3a373c79d0dcd19e63c486788e9b1e0c33c457b8e9a15ea769c0411da53bc6073803f1de13cae0248f2a9d3f01ac74f4ea180d63a82734c04b1cd13a0606e8e8088b701b422d408780ce021a042c067010939860248e6084e70124139445d80da)) (q (ReplayFast.packedGroup 6 0xe6c8bac387105545ce0588216a2e314a4764516f8812179a8b6c3c3161145ae20a85fea2d318b47645167870e2ba28b2d0030c5a458e3b891618f521a4a514c3911451457e30183509cb70e8c72d515d87362e5a8adc3a3133145663179068a2af078c05b515587362d728a9c32505ed3bee01f8efaa2a30b0c0d180288e931d24761514f8cda17728a6c3911229452e0798028a29308a418b82d4a28f2a548a2c391145928be5178391152d450e1cd895a9d4f18d475351419e5a1a4a88ac8a307222232889c635151d439e18d864c9ee320441c887f48d6b0e8c4cb407185fe01c205ec0bd0d691bde0ec86f68dc302f437047358d061cd2630c2891ee1315e6308c56a0db0104836507b8a8641ea395c1df0e553d2e17e8f4a97b312cc5ec50dda22644520edc1db21cd41ce1d290dca0cb037c8324fe383d241ca7a3c0df1e8d1e4e0ee8fe28ab713742ad42b7860a0ada3c4c3070f25010e02187889e730a5479c490583de2412039c03300e51dd60f28774a0ab0c7c82a4fc383d23f0a0a3c03f028d1b3606b86cc8eef02ec3bb4e65862e399289ed13d010944fe20084eaa27b028405182cf004e117289dc4af063602da7cfc4ab1f3d44e611b82e2a223008c1294ef581d2009413bc4ed080502261118276805b0de40a9828901ca00b477a812301260224375c2610dd6014a77ac02d05121b4474786a10d5e09840458ef48f570a4c3d55109843a0a0412d5053895e07d42d046fd84421bf25dfc3a50736223a5d8cc891796052c5df48d191a215b4439415d82ba2ec25ecc42717b11dce8298c130ee6305a829d111221131e663c8c01005700ac82951378bae42b432c5135843a0c2412d5133819a020a898c0e902d2044a128c2a105ce17641128250a25f07bc8164e5f8cf6397c348512d87ca39a2895c5ef1fa13a7e1148e9ea0a702ec82980529e0b07940678f04921b057c0608052920b129c2ae85a091ef114430f423191ee08c44848235121908c61188233124123de47b8905046e23e2878c3e706aa43c2325c22304f5192632480b50c9540ce16382f09e87171481a862f2065323e7a181908a4f2efc0a98c8e8a431484293852d16b944a620f8c108dc300cc3704c0d843a30322cec5af0aa6167257dc1d1018e2bea793c3731e4d449e2798782a24b02bc04e847b09a21a64269512383be448627e812497b338442168e2880e706dc05e80728dc306dc3704bd797aa2f6420f8bd6a23f107c5e4511da0ba195a351c37b0f01130635184c0a23702740de84790105446615a8e568e6b18bc2f344338e6a10ca88bc0c3050e0bf439b8afb0d52000c02951159c2210bc7175113884610a470f51118852109c71f510f84421e8a4b4c30312d13f4e1418fd2a21b30242108c00a21700442054c0d84fe43da5d7cc0d08d62eba371c6e31dfd442671484311c5d1e5e3a6878c887310e439ac7350f2d441e0fe87d6a20b177c30751038b8a1742880c3091eb541be60f81d118353d560158ed09d83006c7aa4d1f801a102a625cc4b1a3e06d46284c4b836e06c46254bcf8d92048a5dac07f09092ece1e18ec09747075c8374ba197422ed45cf81b317652e865d08ba3036a2f3a5d0c1b703622e825ddc2370bad2ee65dd841f177108660c18181021208625e0c157178143fe0a78bb0a1fb2f040a58bb49913057c0ad8153191143ee13186cf025533ee1e28cfa8fb706740e247b3849a177a3d8c7b107420e643ed47b18f660e5c3d850f9809601242fd50f785fa1e8a7b8c1531ee143d607980ed038943ce10e830b04b943c62758114a1df3a3420b50ed8be641d2437c87b073621ba875c0a301421942874c4790d770f9c22d46b9845609ca038c3ab05b601c40c68003001e1aea038c6db0db21bec35c82b7000a01c2873c55903211aee17d86ba81cf075c073812aa1cb00fc0ef86c4a1c70774072814b1fc5438604e809b21bf0f9c014477582ce04f237ec30304c50cd60ee812a8663112c2cb432b80ca184c110832b0f4609743ba86f506621c7431c432b86560ae437e8f0d0e3a1afc19a863886570cb41958d779aee18e286ec3a10732266a45bc3a5116d436e0e381cb01d60f3a86cc6750ac2157c0c3843b075e325c30a4a6d873629b286bc047027a007405b50d5809209d400f80b6a1a70fd4868c5c70ba1433e09a90cd8abe409c28b50cb87e61742864c1e720a1431e30a8ed70d21431604281c6a187114c241501ba036176a860c2c10c4142fe2268480a17b12142dd84eaa17718b42e390250c2942e62e387570ed6185285bc62b0b96185285ac07f05e542ce119832905c942c62a384eca15f0c9432c50ad8eaa1df2855c06700d60bd2854c06700d6429e12682f4a14b091c17750a380da019c24050a18466175a6cbc4b90cad311603680690ac531066cb8c4508ce31026cbc46908d6341267dccfb06f2365a84fc5850b06215284ece5d0d25426e036806b0c494266302827aa12f18a434950958af215b441d47118eba1c42849c54109d935de3a886c498c30b7416c8c6098af315c16d8d769b5b01b403384c70901362e2e385d299c70ad421e8dad19c60dec6c5508b8056014a40bc81721161f642b69085a11e216a64bc7710e31313612382f4988f019c03488299052421464b81b5189920a66238d1a902f029405383d5102d) (ReplayFast.packedGroup 6 0x3a7c23c91ae9d3f3a54036843b090a13bc0df8e9f0c52190c30a91611d493a7e2ff925f1d3e0c741de51e59d2a10ec8f2866b0cca14643a485f71455118e8d9915508c549a6539856714f948ee1cd81b90d3229c28eec3911ca5118e934846294e3477448f856d14e147762b3857312394706731868c92ff08dc4bf51b187fa46c28d7d1dd23ad2646387875506da45442ea476f87da13ba36ec76f0eb6179a0dccffb132247044c88ffb0dba25344c881b907fa3fec91d8573072e46bc483523f8c0e178291dc3fd0d320e5c8d789ca932306e44a6926d073626428d7c6070bb526461fe84eb0a3207ec7fd843b0d3226442b987491245264653f923f132140be1cd92769edb09042ee49919d8629fa0fdc6010bb506e64a685611ff606e436e8991235e1f5c0fd8ffb08761a644b385c71eda18543b887a9205e483e1cc886e9edb3fec314863512e20e5c1cc838710de241c7b6893ea05f150c4ae8583205e0d7449f51c18d3249ca8d7c1b91ff61b7434c857324753db6302854304da3a2c2fe49919ff625b42b991c08f8b0e1c4f746dd8d3245fa0dcc7c507363fec907894d1ff649dc2b991af0372253434c8561100207ee1b18f6c8373112c34c85610342061c4ee85190b8e01b421d8749202e29fc3c787590dba1db42e985d11fde08bc11982dd07da2644277860501ea06e40fd889902ee0ac415683471eb949de34c9252a4eb13ac8f8c3e7080145461f680f509dd1f162b081a123fa3fec036869924ea113c22587c522fe47c42b987d722a23bdc01482f1047a47a28f8c44b089e1a640d0806d10be454477b802905e208f48f8517f950a15cc49447c5a4ea15848fe8ffb0736112c227806d22fe15cc3e2923ca2ff1a640d0880122a23bdc01482f1047a45fa93ac6991ff649b4939d27312a215c44b352738af215cc59a526d873649b2938c49d24df12a4339496592ca15c42b9894e92cb2ccc2bc8964a4db1a647fd9253a4a629242bc891ea4a715c42b9891696a3292c2bc892096332d442b58b18a44b18d49188ed720d1280655b85671571255650085671405254e4a985670ada25524a9cb4d0ae6254a4a6c69924a648944a6839b24d72d5c2b38b5ca4d301b42249190a4cf0d0c17b47498e9248c2912d253244949969188ed724b1257e2bb895ea4c715a42ba8a46a4c30d7492fc5f70bfe1814139517ba30e45ea4afc5690ade257a929c69924a549761d28896a4b70f9c20152598c6a1a0c348523fa47e1e3a929c94d24a60e6c92bc56f0ad22e0292ac3971391494e4a692518ad215bc538524f8746263a593c5690aea15bc593524d834e3ef67de83bca497160c34852498ade24d2923c39b127d49162e5863522dd490e2b98b5ca48315cc52b523f8eda48c291ec363005148ee1c3835d15c1451e1ae9146a47302c410852378ade259a91ac1350a2148ce1a3833f016d48c62e586350c2948561058114a2ab009c1f385df0bb6181c127514387fe177a4a6c561033a1a644a691550ae6450a8aad15514ad25362b785772429252e4a69231129615c44aa52318ae615e458a494d8aea15bc2bb894ca45f256c2bc8b1ea45b0e6c521522ba37248a68f98a60a3730e6c8dc5143a2862462913c35d23e54896530835d237147be1cd91eea4470e1c57052158d3248544b3518fa31e48861cd91f0a43f0e1c1ae8af2a43b020c179521ba3d224a290cc39b11f1485e1a1824905e148561cd891ea427034c04152118ba2398c80b520f86ba4532906c08305e9482e1c38ab2a413145c28781350aa1481e158913305ed48161cb89baa407061c2b052018c0217728ffc3a3131147f60d18560a3f70fa4252845ca3f318d483451f7870e0e6c56151f58a921dca8f9c387158547c61cb89caa3df0e1c49f51ed870e2b5a8f5c99b071a28c28f4c397120d479e23b867105e5479623a84eaa3c70e6c8a351e19d2a143a8efc66d0ee5475e03684eb09da0f9c0828028a31701fc161806d23660afc74a91d723ba2ed424e84cb016e06548c581c6a3bb01b41f384e9005206640e45113a2263b228edc749216d4766231849d0909475e03684eb0a2a0f9c77a8028a3ab0e6447751d3820200a27b6c06d09d613b41f38f6ca2ef1dbc3aa90d0a2cf0e6c8b34f71a2ee3dc28e8c0b30275469e05880b3234d473e0f683d0a39b0e5c4e951cb804a04528e4c3a31315325e64b83aca38f176417b51c587222b9a8d9c01b2365470e1cc88f2a3831a645c551bf8bbe092430651bd87da12cc5da51bb8d0e0f1434951b9872228828dbc391144946d610180b6a36702bc23151b180fe46028d7c69914f9226e1d2889aa35b0e9444f51ab850217a28d4c2250bb9469e16a802708c546962a2850ea2c31dc41df9160a347180c2fb51a18c5e3b228cfc3c5145928ae1c88a2aa33b0e44513519b895219328ccc76d232f1dec32b51938b0a464a8a9c6830c5e1a425b4c22f22a52d8e5b18b68a32b037c1a85193881238ca5b1c62f16c52d96316863516c9444e3169112a3230d940144ea796ce3a9c5a54b738b0a2dca8c7c99107462a128c6c1370a2d462e8c582bf016e079428b518b899612128c4c387159d461e1cb839b13a123e61d188f8a30b171c30d91838ede1d5486951818bb619ac242517f874626428bec22d05a945ee35a8a94a2f3006405682d4a2ef))) (q (q (ReplayFast.packedGroup 6 0xd5c8c5838906ba4c8a8c3d18715294c8e2a39314846b08dc11a8982a643042c98a531f87ca1062969c5c70c2947b62b485751555462e98f835d06ae47b48c585692615462e969918aa63f47b41ab835d23712cb62b4857516594c761eb92f4a61b0e6c52f4b1d96aa15ac58e4ad587222b5297bc32f25eb18b482f9016a4530e4456051ed87121a648f691b723170e241ae819d1ff615942c885b900da071c8c591f3814202128f6c38923e64b7c1ae8357245247b42b48a7aa3e70d741ab92f523e64b4c8f6c56923d94b4e1ae8389033a3fec2b2859100da462c05692d2a5eb298454a8a9714de28c42e3862d09b21a1464891baa2df18ac8b752df8b1a3fea954ca1b046e2a5a8cbc759232d4a461fa9136a42b48540e4517587322982408d175102149ee3d386949d4b065475252698d0a1a1c5675227814616928dbd1b70ad215ac58f51b796ae15d459844db89b613745a550c58992130c05b4a29873649a2440c39b14510e261c4888124f50e268db888106ae2a14913835d15c2217c430836506c64314231802907ee13bc0858388a18b4314913d22711020d74948930d07162ae4949c56915a14a4691391b791020d741ab919ca18b431497a488da5be4a4a440d1b711020d749548eab25223aac1ae835707222232954d2a9236e4bdc1ab92f0a5ef0d5c86292f6a36f4aa497a888106ba0d5c2b391b6a5530e6c440d22711023aac1ae9291244e2204755835d06ae4aa2862ceab252e0d741b283631ff606742b28599231602b40508029042e113c862488191020d742b392f523d922061ab856725ea29ea1d3c39911d90e4e1c983a7115d0e564408395134d4c6e2948a64a6330fdc27745018e82140298bc11b07094c5694892a8a36346c453d531387222692988c39113414c3e5b0856f1715489e913930f24ae218442f819d0aca15d49698b34a61f15bc913530d86ae4bde0ce835d06ca4bd47fd8565211e16648c580ad01424ba496991fb169a02140e3817525ed489e1ab922714c129f61cd8a7c94b30e6c52c5223a4462a12985c39b236d482e9058a50a61347b453d46b38e4e1aca8bbd17725f14c1e8708484a60b1a347318d8aa6070e94454509d880e17da3a6d09d0ef11c2e2e384d90e9a1d5c385906109ca0db27a9c06d1ea54ba610b92e8a60318b48b1497f846a25fa3b3c68b0ecd4bfe97c8ed70d2d40ee81d8616a5fb0fb424152fb8ade2552504c5811411236e2c0858311b5458e8b192f98b8e185a97bc1670a254bd60ce8ffb0aca3a9495752f38e0a1d82978c56f0ace2952977c19d0ac94bb655d88d502422d1a975c5110a2612ac2d052e9822a0712973c31f0d714b9605185a28e471a94391482187222082971c0b309a12b7e1c88adea5c30e8c4cf4ec588763b1296fc4a708bd4b761fc8e66a5b710ec1f6847ca5b30cbc32c52d78ec61de296ac77b0c5e1962969c44f25094b462b8856f14854b3e31686870d214176253845c964f49fc82e8ec296272c9c5894b4d838a07240678084962b009c1ff4b13962a15c42b38b12962b2c542b58b4ca59b0fe42ef52cb8a6a4ae24c2c39107462612964c67d0b961e5c76152c78d0219f455e52c58482177a961c32d05c14b062978ae0a57f4afc542852f14c14afe29c853314ad4af62998ab8a5770e6c945c38725154ae6476852f11b14ade1cb8882a22b4a4488a4ea78a922d747538b6a9d4b029475252b58942112c23e47a18f42405a957c4a70b45207e033806d013602a440f4e2d982a38b42138e3ca55b01a400a929a968b2d142978539255914865a2852f0a7223642908b4a968b2d1429992aea5670714821817e968b2d142948b5ca5630fe494252af8a3a2dd2956c52316954aae2e5862b0c2d4aa6451838f14614a9e2fd85f704d61932531c5830b02298a88ec4b922394a961d288988a7b14f444c852d14c914f629e852511294a8e0f381c4a5434a7c2a784eaa53f042c277529d86ae06e294dc3bd00d64a1294cc06900d60ef294bc09b014a085c84452958a7e14a446e52939d2a117c8e8d1d10a2d4a461cd8387073222e2947c1c50392033c10b4eaf821607247578084a51b15c42b38aaaa5170e5c4d751d9a3b2120a944c3fd250f0f9c22e439f87160e7a942c36524794a0e13686030bf14a0625184d4a4ff18bc32b527d9cba496293dc35d24f30e6c911527784de49b62fd85f9095a1052752c0b103ea3a92930c5830a4a397a92fc5850d210e261c488eca4772b442b58aac873f0e7c457521f83f20f7a8f3c6290cb147962048734a28f0f9c2304e2786ba467a70bc13b0a2d304670b8e27084630420dcc1b9228e06e41cd921ea36719b417b41b98d3206e28d8c39911d1118e231856b0ace2cd2231cb810ae22cc20dcc463037246c453d8567150946c623181b906ba47b42b39222a35f2e0c2b38b8aa3170f4c752516181a202024b3c5850b022dd24a6c749170215b44b347498ace15cc4b144638d320e6c0dc846308c20f9c013845f095202d48d98e95129a10ec53891d709de1464085874924c22272446c3a5111922761d2889c88c70d8c23150258b8e40949184463929a06e434c91b308c648ec03f91b123ae46bc24284ef23ce042c8c5854e9d3f0e8c4c64463929a0e6c0dc86992476118c934835d23ca19ec2e391b30876475c28c87491456) (ReplayFast.packedGroup 6 0x2a745a2838506aa04f40a2905f097630540158c82a0bf397c764839b14c60f0c51b4d43826a0e1268ac10906e100e6106928b0582198c12485dd0c06193c0598ff9095a12bc25185df04fa0b1415986291a86395414e803907f60d84746403986aa0dcc74c905f0a1e00e45a28dc7264228fe1cd83a50a52225201cc3cf147e1a6c6e3813d022a00e468a83991979417e28c8355236e28fe80b8ec907860e6c1eb905f147d35162a890110a91350e05185dd0c06177c6a18e99020a13b434d85471a89361e1e191410761350e0518e8d07f6350c6c38d4495370f0c1e28a9a9b0f361c6e3869aa56f4afc1cd8387236b4b045614dc78416170a6c3c519153b2a746e387a50e2a361c5618e571601371e8dd8d530d062bba6c3c7150ad22c1472b8ad69aa746ec99d8692953b2a747644d4381660f3c0518d431a8b3bbc1534d1594f616145374cbd91d2161447241498972392a01ccd151b0e377c6978e3d182a32f401c80cb02923b8a6a1c2a7070a05a40b681c48977259c25d48e787ae0f646a148dd87860eb246dc8db11ce161446e498d931a0f5c1ee8d52931b371c1ec8d448cc7198c8da91eb0212262e43f83a08cc7083430e92b70cc6066c2b24663a56e0834160861d0cc617742ef82c500d60acc314928b0c1a46d42f8898b131a0fec9a78028931b0d5408a498b8d363f7c1aa810b0abe15f44c59329072e4d2c4da498b8736397c1d1898b0a3e2632994d34b14814ade1b09356a0e74ca483992b6910741cc43ec3a310f90e861d0838d071e220a1d0c8b9074226ba43fc3a507220e8c43f53578cc6177c8da85dd041a01ac16082c50c1a17c4322862925164d3c01483f907f60d5408a869b1fee4d2404f813100b60e140c183bf0a323b248db5355938a0e5c537535393820e5c5305347878a4cee1e18aa4a36b198c2ee820d00d60b0430685f10c8a4a2c8da807926764d1c34d5351832e15929a5c3c3075a3cb434b5347a69e02dc7fb81c5268707b40f58384a36b0b0403582f706a202748da533b8cc64cbe1b891ea953b4cbc1e18a990ad22a72331c24d0cc60d848f552698cf649a28dac1cb1fee1a6a8b8c1c70b7e1a6a72dc0a30166085a359c2092369198e106928b0c3a0b14160806b0cc64cec35990f90051376e0e486b90229351e0f481c48d73071c0ba81c88d67083430e928b1b1a0bac03582c1058a198c322933b0bb60f9400d83f90d6618a490a86b906fa0fec6a3855f0afa1a6c2dc8fdf0b62376c1cd8e5b072e270428e89c49cb738141ec8d709bb7093472d8ddb267229bc530851d1bc1376e72f91711baa10946ed4d479a8e2c4c9a193489a8f351c2d281e903de071a6a3cd470a922d1499ece0507ae37826a3cff70b8614648db8ec907b20f5c6a3521587ca17ea359d215099e16d42af407788861acc03b533b849a17642f885ef07d64cf40145215899e134c04f93488cc70834175928b049a187416282c10c9e028c05984a3095e3a3425693470bb60fec02d855f079e198c90a933b202247d29a3c5d907d5485605980a3022a457e10b81c28cc70f3c90a90da841b4a2c312806d0952198c2ed85dd07ce09241268243041a18ec31f827522be116c33382f3267a01e401480b7033615840f490f4a67b4d3c8f5515f8cce42d2106c20d0d35198e31284a9267a0bc4331915ea67b08342ec933d03f61a6a99ec62509524cf432f864ea67f0e148f5533d841a18fc34d4e5b849a396c54b53358786456232dc4b72669083631284a900da4a2c34c915f0492090c106865b0bb60f9c22d933d0c8e43e49a3533d8d32176c1f384a908b601b432780ad0052066c2b085b123ae406a32dc62509521a648af928b0492083499e82430c524cfc32785f10bde4d3c9a5865b07360e5c4e4856b13754d2e036934a8cb7093432d8a510ad629ea9a7c04701564d361e883848cb709241268e5b00da116c00d9349268645c41d1865b097226228b8c33307ae45c44c6534b88b24d1e7fb8029268e066c03c81c6a6933fdc05b807921b54d1e05b9345832e16442b053438b2a4d0609c8516a67f1894254869922be0924323860c8cb709341248e5b0cb619ec3bc8e5d0d260e8c1e18986841b01fc85a8453062a0d4404f820d21b5457e17a85dd05e201e418a915f1ce94cf6124933b849a47ae4c291eaa5170b1c310928b033a15841de8321266f07d47df533587e214bc70a528b858e188431284a9266e116c1f3835d0bbe0934124933523d74a2c8f55339952e0ccc4cd5337858e1894036862100fe42d422882f5062a199c124824306a2027406d80290332071a99ac2c70c421894254845b07ce177c124824d06ba26161cd8984a65f0f1476444bb97022dc45988b890b061a1425d53278c5a135a384c4810e12112474448878a6614fc44348d78a6614fc46b48cf8a5214cc29f88ce969314cc2948b48a6434c9c29a9320a64f2d2c29588d8a64314744724bc59a0a2f142138d00a317462c990835d265e13b40859326a667144c7e7850ea65f462c990835707120d749975331a0860712997c54722294c9e1ab9115874a4452991c2b3264d4c861ae918b06ae4c8c9908eab26294c86997932120864c54085817ea6434c840e2532f8712082c98a532d91d215ac466532b8d062de2994d07311454c9e21d861aa64b028404f83d2a647)) (q (ReplayFast.packedGroup 6 0x48042a4860121f2019c03f807904860ffc1f285f70bf6190c3208273016e4d5c2cc8b12857b446c15e82d70f62177412292951e0e019c1fe83fb021e02145a6809d014603440148673033643ac22d934ca52b1ec403382bd05ae4a540688349010a02b41fc92bea52b019c15e82d71e0e446c3d885dd203a091494a86250ce643ac04283f906b64afc74680ad0ca1261e4c383c31d91446e2ec911b0f614d661f292be8f631a6415e87b107ce11e48f582d7010a0274994c06713c51ec63d891ea933b0f144ce529585a647ce944861e8f630af416b80670f620ff41fd8085013a278a4bdc53925291ec615e82d700ce1ec4024897b13c547261cb89c49d4f0e6c8e4498187862c024bdc02707f247cc13a47b1857a0b5c03387b112fa25ec042497d8142027c1e847b180ce1ec44bdc3f914111ec615e82d7010a0ffc050802707ca0b3431290eb231e1ec48398d430ade3a9a3d8d18f07364b4215ec067057a1ec4068808506920fe4056897b257e3e442ee497b8cda1ec615e8f0700ce1ec4339897b203a0f9c23c84a9010a43a404e85dd12fa043c733819b169925f604280a1013e0f447a7824f044625f45f28979873625e24bec98313ee0f0c8bc497b8f620af478386990ce618a47a79329269a43ac04283fd0bba09148a78be512f626044be8983078614c4764534d8c4a46a494453299e9e1774127822317ca25e41cd8982a513189431f82cca31b040c0144f3b8c4a3cec2ee47b1857a019c3d8901d07ce11e4042809d1d6e278c8f547b18bb21ec488dc3551a2a262a75bc3fb257d1ec63d883f900ce39168f58a0993c2278e1af934093c30124056934e8f63391415e8f4f00ce021404e80a1013e028c06783d10b3e1a648f5918f0f620fec4f18a091d6e38b44f04eb7810a027c274854f169a446c2af83ce9413463475b49e38b423dd40cd8eb68f63463c8f583ff004e09d43d893570abe2786504898c8f6347ac2be85a31a8641cc3d8839b1cbe27844f15171a5f6284a892c22d05a5391632f861e8f63221c95c42bd857a0bac2ec82ed0f62407410692712511083610686208f630af417685d905d6090c126807900fe3d3c03386250d3247ac9948e4507f61ec48b88673224a4d028b8d14f22e11ec62a787b121b545c68b8865101663a34096934ca2e302b41909171005139161ff8549168a0f9487a93590ce6134405a80b307a2391c702868f1c894d663b984a309a14ca68f5806726524d5c1fd8eab0f624d029abc3ff07ca4822994d1eb00ce4cbc33984af0ca24ca405683fb26830d840145329a65e47ac7a7806707fe006c1f29329267f15443b9532f89421342994d14f1d0e350a965c6510ce545e66e48bf3050e36628a7c31f04e9445e6dc8e05075634c287ac59b0aca065c2d184af094219ca195c30b065543060de81bf03092a76020911688c30c7c13d42bd80fe019c54e82bd203a0f9c9448461015e129c2b0819b005217743368f2d845a0bc274fc39b1d3d0af634c914f057938b62b281bf09d90af654e82f122f238b41fd90c100f2019c79680b1057a085c87a80289e5b45f41784e2da1822a742ee866d0d32154403f83ff07ca009c74c8f4f05e20acc84182d50cd602c405a83191e5a2d1409e85a31c5a0e142af88db074a0e82796c5511e5a06fc08a8f7506aa4b2a796d28f06e2061c839850f0cf615f47964b718b062dc2965c13b0a294ae696592b90a762d72860d0c1229e0bc2860ca9d218202d48be4f2d8762261c4da83971481261e1cd83a3130d0ec61e186951e5a0ec2860d0c1021613b42a390c102163d3c54e917909da3aac84192c10abe01e49979329038a05ec88d933b82620f3a994c16f21920e12960c59b1d7a168a95fc35b06b200a2860d083153a01fc03c8f4f07fe009c1f282d501620c6434c84d1218215942af81bf0b46350c9975221961e18d458550c18b4234548f58d4520222d147168d47a31e298e2c0858314c60e6c5b84a9d953a187c31090c10d320f9c84182c51a8e02cc7468ff92442396c87a522186b647ac8b8c12d0709446e0de80ef02f5351e80e80791e9e019c8748d4722363fc43d8511b8156011c80e90e902163aac2d18561223605ea6a3c0b723ae065c2748d470ac13af60cb820303892a7632f85dc8327064c07f82030385269626e85851d7901de4d28581134d00e601c863b041a0b14160928b00ee197c33285db0bba0fec124824d05d63f4413a83fb00d62a7486d80450ee5436e014810509d92a7627481cb0392078c8e783cf01de4cfa03bc0390d3218f431d820d0c3a0b14160928b0c220b5c54e85db0bba092412682eb04ea436c33180769bc30e6c95f407787fe0f941f08d8d0ca606bc03b47078396072410183ce80ef36846428de11c5e38e402082fd00be02fc248807708d238fc73684d1182e027c06e82871ff235c438381d31c09436e1ff83e51d3215246ed83cf03de4d048f54a9d8cbe00e2331d2bf07364afc9a9852f244100e6106861d0582198c12485dd0c06193c25184af0976157c01c44bb80fe120201cc20d25160b0433182490bba180c32780b31ff212b425784a30bbe09f416282b30c520b5c01c82e91faa0a6c25d83fb1d1a1a6c08290db0b7e13b225dc1af1d320f3c8b8850f0976371c09e8385153a4c841d2839120bf14a445544bb968a) (q (ReplayFast.packedGroup 6 0x406c904866b0bb2298c35981cb038e03fc8e78029070a116499d4a638a92198c8c780a308ae016c5318c14a3eb0d2403b8345067a49f46d186991cf641fc33686710bb647ac4f0888307fe00841f291f50d6602dc9a181c6a3eb220c8f580b307a2350c8fa51df910647ac036902716e248242a4867123bd49f634c866d20364bbc58952778c76190c16a51b38ce21202839c1e3079d3d460e58ebf838e03ac08a4e5b9cb63b549654e67833603fc0e44c5d84860834160918100d636341fc85d9005231740c984c51ea12e061b083ce96e3129c48286b3038d259e4b38b711701196e847865b005138865b3863516d5317625d867318ba18747b54e1d9b1a0b5405080b506363872643c20d2036363401c90f50abd2f966438be49c3b13443394da3a3661772643cc151c3a1a3c6ff842d17e12f966f18c191b46321c143802a93130bd417b833d05a900e601c861e869338841a481fb240218041fd8989021e421c87c92be931347ac441824f1d5649da1a4ce211312043c1b8835526fe0224022834909de17645f287e907221f7a4c4ce2113120ff4277810b1107220c83949898d3226248c78571240926264c48699231d220e1cd888293130e8c1cd85711311388603b938b0d3249f47108e6725120e2475f935925ba4dda944c3550741399e93e869924dd38869c580770d3249f47108e6706aa3afc1d04e21a7164e3c938901b0cbe188403680770d324a242ef8245059a02b47108b12a71f0d5c9c5527da7161a641aa927ca5bb0fe48c04ebf82123afc68a908700b60d6c0c09181008e4b72733c5511a2a0d6c1ab81bd08a6399a9c5c699271548169028a50a717463c9c4938aa71b495453d538b8ade4d4a9c4d18f270f15bc75353798396071c0819378a6eb061c9ba4fff856a3ffa9c2c58d0ac14e0e52a856b14854e0608590b0946728d42ba8a32a6ff043c8438eb709dd4df61fd84eea6f718ec3104987837a4ca44c3822526bd4de60348028a6ef4ddc84792bea6ef15441ad8e66a6c718ec3108e650bf14a261ff83e724e306f4944526fa4de2d742b88b1ea4df15bc2ba8b349c3b38746f75155a1d619ca8a1c3cf038d437e03690de9d7f042475f4e6782121c1a710ce2110fa399a6bcd363228535d62af8c69a4e2455262ec4c524dd316662c8da918d20b746bc4c5998b20b6416f8c5c98b3316416d8d74a6eb0acc7ff49e7878a0f0c4f3537387860eba9b8c109042d4dbe1fc85da8693027405683489c43040c0cd81c89c3b38743478e20a6db066c2b05155a2aa11729b5c30f062a18829b4c66d0cce406c30f52e3813e4b8a9b3c1eb02794d960ca81c28a4f149c0ad814b179538f60f580ef0275305660a8e1d085a38f29b1c3e70bbd4a26944861ea6c3166c0f783cf01de4baa944d289004e450a9afc0b505994ca631086250c7a261e8aa845a857b0c6416a42b98c260ae203bc2bd00ee261c79ec10f09dd261e7838699057a177c15e8f3d2652463c03b82bd03f64a7c8398539130d01de03b835726bd4af629c92bca6bf3c1c03bc69900ed489e04f9226a6bb18a4310535b939e0e5c548532b8d0a4caa994c6210cbe176a03bd32900ce01dc1aa92bf24fa4d66425856f10bd4ca68f589e100ee4ca24c3c98720e54abe95785649fbb12ac20b499789fa2e8a0dec61f0c4a08949444077837a0af40fd8f4f004e00942ef85db049e01dc335865f10fa26ac042809f019e0d5493e83a1268e04240bd8fdd0876265c9abc38d269b27042b789caa4fb0e8c1c88bb1934215bc4d349ab889e11f24cbcaf3244a2bba43ec4590c3d01de01381bd057a177c12785db004a006c0fd887d05a601dc4cb8bb11f5201ec7a7806706aa02244d5918787460e4429989a080ef009c12780771f530d541e64077804e00944cb82d3049e2ec403d801b1e9e019c1aa808900ee26ae1d081090cbe19b419180b7040607140f5817a80ef405c1d183910f1a26ac03b927d13592ec6262844908f9265e1278085013e0f3c1b78b4c90fb009c0de82bd0bb621f404280a1059a197c310487d804e11448f941bd8d3206f403f82bd00ce177c126824305d608348f589e100522c4c32dc19b0cb641742b2465b8abe158422e819b1d1916662cc81970ac106f615e85df05d608342ed824d004a009c03c807f03f63d3c1b3869910fa10ec813866b16263ea48c789970afa15846a2850f037a06fc32d8185073641ca4cbc987230e265c1cb8bb0932f49944e749878736261c1d189970c6a26527d4c519168a143c289855d0b3204d4974465b8b06294c32d8a4497634994548487d8d3201fc7a783eb162615942af81bd037e41047d4817d231e41cc1cd8539176221f294ac63b0c3d0af615e8f9186ae3c1e1ae91ea9c8b06541e48203026207da3d8c9cb096e26ea15ec6990f62391478382bd0c023d3c0338f910ee6446e02593589f231ec472282bd1f224802722c2bd0c02480403382431c8a0fec87c90da9c8b0af4300920105da01e403f911b0c8213447a783ff07ca1dca3d8c2bd2402019c3d883fd07f63914042809d044e4afc1274e458f620fec15e920100ce0934722511b8c0219cc268849f0bed1ec615e860124021ec417680d10692190c18885f88f630af430090f92402019c3d8824d048a0d5478386730c8609cc9ac85fa8f630af49008f91057a) (ReplayFast.packedGroup 6 0x2082400c39b10013c1e3ac876d206a3bce97c822f05660bc272dc5f5229d38761aa82529bbf1a0c7a14ddb86f23d2a4afc07f0905254e4af89528eeb03a43ba4db7807e3bca371c0c10dc5368e2f290711e1209826bac6f10d5e014c002825c974701845d14d458686091c1584cc99d32044a5adc10d21611c8611785d68e0f0e9445a4461865e0f7a1d8cb490b1a14cc29c8b5a869316047594347816202cc32640718c4239942ff40398072181c038833f84961772038c039076201c403f824924cd01c634c80390762181c0de80708327019c036848280e3351447380390c0e01c42ed4167a1ba305a09bc1370a263f7428840718072181c7b683b100e20fe40b3801d13c61ae20b3c029022a01a4033809b014a457a038c3b10072181c0de8d4511ce00e430380710bb504be034806d014a3dd462240718762351401c86071eda064c169812f00ce01b424080a9014a01a403685650b42029c1e88067003a06bc6ed8707038e19c40b38cc900e22d1491a92b680e302a405285a1014e0f44033806900e2427c19f92350ffa0e6c429433f9aea21842b7884c825f00e41d886071eda0fe401480ff068e00e41d886071eda0fe401480ff0bba08bc6a2834903920714037847b025e15245a289e30b360f346ba8967268e380a097c20303f200a409792eb13c63a14230833f0d66104e20986410bed0cfe19f86430ce511866ba9171268e1c84192867308c20aba390c3df0e421c041724d75a37215bc5b8434980720ec43038f6d07f2452a1a3c19b0aca40740e44193876200e43038193037b0ff42ed419380720ec46a286071eda176c2ee81bd203a11d42268d7511ce01b486f8193016e1acc1a383489aeb0cfc31f86729a8b0ec401c86070bb60fe46a292b106ba3dc26a2c0a5014e3efc95643b18072181c1d88d2f849217721d8c6990761321e3e1839910291ed61d2839b0f6931a6136926c819b033404248e793c23dc21d8c0390c0e0ec4473838918d227846418be513c5320e1fd85da98d30ec401c86070d72042c9be8f711eda396a62ec6070bb928ce74281ca91cf00e41d886070bb60fec473908f146628261ae8a0894670ec401c88e7211e181c2ed83fb0bba3db47b886b921b64a14014810b1d5606f49b6819b08ae3f8c2d181c3130f027c04248e78c0e176c1fd85dd130e4ca40359285008a012405782af0d76199c30f43b18072181c7b683b103f6321c80d92950d323a641c483668cc7239c6e283dd1aa10ec634c83b088b715a42ba883a876300e43038f6d0762116c1c486631ed6368c51989e1162631a46ba90f5026a196c28980bf87ca176a038cc831b6e377c6978e03017e01c25b8d2792339198e01c860708b60e241a3833f010a28cc2ed89e11d320ffc0108c5d022a198c5b84c5d8072181c1d8845b07120d1c19f8a3313c2176c1ff80210bba0a7c62e86638072181c519833f08b60e241d8834713c2176c74c8f6d21be0ffc01083e50cc6177414f8d450aca157c7b787729a8b166c33386710961317605b86b30262060a331c6632412144c9b0813502724ba2519c0390c0e116c1c48f6d0bb63a641b3445b8072181c6a285db203638741ff861f0c4a008431e863f26d2116a4eec3b91319116e1ae8e55055e116c35cd1152629116e02a808509a2116a1d8c0390c0e176c78380390c0e31747b585510d72061c2a483ff07ca43e4808857d071249bc33d839b14664b441d889dd056a2a0287cc0390c0e3a6478383891eda0d9a62ec0390c0e176c01c833f1e0e0e243038f6d1d320ffc1f285dd052631741b34f078aa200e43038d450bb6406c70e83ff0c3e1894010863d0c7e4da4783835d1ca93c1e35982af1e0e01540429365016d3d4629c853f0f7d396e5f2914b1d5d368e6d18f510142396a7b5c085203e4552797c67b26553c1e0bb82ae9c3b006c1ff48a5878622926d1cf5122e6396a6a2d01b24e1321e303826d1f3a17ea62ec5510a9235146a18c1583ea0f425b8c0b71e5e0722331c55f0aca165c0f780b688b71acc0e38195016e0d2602a80e080ef4af48da403980ee0d2401c824d1b4500e603b866300720ff48c040398cc600e40fd860107f647ac441810b21f2421c4f140398cc63c1c8f5888313c2042c34c84ef0692198c5f2807707f62dc45318f07005204140e481cb033603bc60a80b5067a3b5422d82f30ce600e47b54c15a39e09d41c24be5a10e042c94b4b718cda471a531c2430bb9198e1a4807723d6198c0fd92010c02090c87c8a6307f20d745b88c1517ca0bca60ad14924ee17e25f2d2010486180487c81fb23660d8486f4b71a1364d02531c6630c0247ac1a49201048607ec03b83ff07ca0d742fb92770cce0bca331c69900ee0d2444186631e0e47ac4f08a6316e23054179806b210646a45f28319070a04b49b78028982b47ac44186631e0e2dc403b834913c2298c19e8be505ea39ec8ef91b297cb46a416a4b7180ee0d2433682f70bb24602531cc5d1b45198e441814523d60d2416b8077035e47d417982f72106089478386990cc6298c16a8e1d014202c405a8319063619ac2ec805b1a8615242d18be494c701dc1a488831e0e47d417990830d320bdc8f582c114c600e430f865f190e15948e78d4294c747d41a4807705e6420c78382c111061a648f589e105ee0894035902716e2))))) (q (q (q (ReplayFast.packedGroup 6 0xbf41818c271ec230929fec4a327a14fee0b693f906fe30a29fcc3d9183d3d060b78f40a7ef12bc32653f583e604f29ebd3d7183d4fc60a18c1aa7db4f5460f510b84460a5413a492b892e24ac61a50d7a1ae4fb460d8fd5184e4fc40a2910b18460a749f9c0d500b5442e180849904fe17941bc82610de21bd4747872f2216049a9f8ce6b27b14fb60b693ef1cd630c286bd0d727da306a9ecd3d918614fb606a816d1cd63bac61893d9054a309a0a0c4f327e2435c60d81e50281435e27d93ec828303540b691c70282435c60e8373062a0c8418d831f1cd63bac6138c29184a308c618827d0196088476c53f1895e30d427b93eca7df109c2128b9f27db3a1461953d9a7b2109c5cf53eb86fa499a9f4ce8b18594f9e0a78ef0a21f018c88753d3839a07540e88c3527a6306a9bfc2610f3e3bb4000937ea7cb3e0c61b427f84fe0a1c61b8c21173e4f8c7c18c30a7c730dc2138b9f1cf203549e7528788ea4a1a495c491091630bc618806d12554f8623a8c2aa7bf157474a53dd8bde30da6edcddb18354f6e1eb8c289eb7306c82d8f5aa7b310946198e85279d4f5e61b8fd527ab0f7461353d38a1212849e8c5af0b454f3e1ee8c1ea7973d9420a52b98d1e30a27b2c50d1c2b1a3c61a4cdd9eca145a607c07903952ff66078bfd084e3852607c41f0846303a469d2b90a6614fc29c88d299a74f2c1cc83a514a130fe1a1939a953f0f141e18a9e8c97192c13c4bc197822f6c0a98cd2978305945e04c3b98760b7416c8c3e987730ec16d8cdc8c97192c15853cd827214429e5c8cd073622429e4c14d0251396e2568e5b0bea009c20e53c783a213ec09453c581ca36da9e1c1350a91264e1cd8992a76f4edc17a53c189361e729dfc63b0bf14ef610385c2a77715bc2b988fea773168409780b6a1fb03cc0d24c89836602f20accc8902b243f29dac427083e300284ad01b08091f761cd87dc900f0e6c40347f987361fe23fdc39b0ff531360879086909f029c04d82ad276a0aba3e6c7cd108b04248434841849640723f7c39b0fdd20e641c851f0a62213a41cc8410a4a21123e5c06700d6313200ac01500ce008400f908f10aa20e49bc87cf0ad6159c3e548398ffe4ee42b38dad10051f363e685770af215cc41c8dad10891f363e685750ade1f2e3e58dad0fa121562b9856d212a36b442a483d87fa064a41dd3bb107a159c41d53bb8ad615c442a53b98ffe15ac3fc53b7803e4edc129484388b6210c2b58838a76f0d0c12a412f815204ba9dac247069d4ec62b590849f7b01b40358626992b09b41574c4b9f72188a5f0c0a7014a01ac0348fbc97534ec43f64ba7989632525d2cba717c22e9416c8ba897c30b6c16e8be0a767029c05283caa7630e5c40a4be789d2100a5efc26d0bf52e9e5d38bdf05be2f9a9d7c5f70bfe180c93353ad84da0d0c30282a8a757091c68a53a98cfe47029d3c02521ff159487f855ea383470486852378c5a19ec34692f51de61e5257fd23712b5250e57f856d0ad2250a57fc9450aee2bfa85dc48509020fb421d90baa74b0fdc27585bb13554e8e225858f0abd40ce163903327430bd49cfc0d101054e761219006a737091c17853998bfe3a2c30f53979e9e05ea79bc3210c411dde79b8776a72b113430f53938bfe18228e4c39b23914e467ae85f8a71f3e94201538b88ee034c24e84d29dbb3b742e8537f8d52014a9bbc47b01054da61cd8a64837306e42af47fd87361ff207dc95b01f624a29b3c0d103954d961a082f6a6c301e417b4ef3864a3bca979c2b51b164bcc72753598a0e3a2a9a7c4ed26871594897855ea68309342ee533b87fa13aa995c1350a25140634285010d2913c62a384f0a653434c29991c0a62b04d40c052f988ee407a975c0eb0ac14ba6317868309ad4b76263847ca59721ec1c88870a5830a541118383063a09ca958c31b05a9347624f841a989309b415441b5989206d40d88c4e989331240db8d1c992b30b464d81b319292f2e01792b082c7053c0af8163179535d61438d74a57b008420052b7845a0b3265fc429197d331e0e98cc6a5630a3402952ad81be134a947c09f0166134a943c49d250d4a2621d855e9917109c64550ff83de06920acc15903f2322487f527d891e126463d5279804a10026c8c3791b2149c62ed82529f4703247d1526784520c5c139520981ae47d61888350a3bf4a3c0f281c4a38f03bc9b351b9828246d604f8eeea35312941f4841c90eb0a6402d4013801a004c3d141ff83fe07f443a519d87ce41728cccf81054d4606074813e943f0e441cd8a1ea2e704d40c15171821a0dc28afd14b13c54556137824ea29710442fd50f989720fcc856c657215a174287ac3f50a66439e8e085d69a4b34942f3509f8ed21ea2762cec523b510ce219868ca03b180c2ee501188b2157a7f4d1591e2240d27dfce5505513bce2e3875d0ee23bcc2e94f979e2a0eba7bad1990c293a2674491e09ee3042c75592c09edf2bbc1c38a9085930b2415f83889ed7078c0d24ea1849e0d5c750492b81b201140fa892a9e9701ac18b80b685a3187c168414783be3e5a039c0731fd2051a473c61d21cd204612485de8feb20441cd80ad00920e443fa835d269d2046408835d11cd3d0e26c84fe9b230ddc6c84f098846386242fc715075920863148ec89003217c400885f06aa) (ReplayFast.packedGroup 6 0x8ac9e44eeb82a62e7a72dcc1f03ce30a40f48c3504564f240654d77973e0034060814d1aee30e49e48223184200bc02986a90d92396c61483db1f91396e0e681ed003241340924d77973e0534060800d039a3cc41338d770002000c0178db718420c041839045184e3eb46124d77829a003413380c1039a35dc0298009210135de9e0803d001a073406082671dc63b4460e830d03da30a20b0cb9f09e600340588c3302c213e427d8c35185a07bc0f48e5b183a307c61b8c39018243b41338ee3005e3082006c27d013e00340a28eeb27822e7a006c27d013e016c006404f84fa004604f805a801b02c45cf8c37001a41d46bb400d986e17c461c800d183607c40f9905c801b30dc2f88c390be630b424c8b9f009e003461a81f503d20042027cb9f016209cc1118d768023439460f400d985a13f461c85e3039a0dcc09486d30e5e102c027800d002236dc186830718524fac61253c98162504c13a4fc9986e3f2461341619866416c0b081e5183d4f060af8c1f03ca4ece0a98c1aa1f7057c60f4f318932126c24a8c2d186a4d6461746bd84fa3cc40f38c1f0d7a0534378c6f1173d3f0e7e18c1ea08f1aa436487929e6330a47988c1f03d23852798cc29186e0a6c7e146bd83da307403086f1173e43ec35e8f31208d1af60fa8c35093607b460e8061209a073405980b1173e030487d89970d7a30b287dc30110e9099e1b9809f016209cc9338279044630946108063060e43dc7988267173d43de1bb8c28a1cb09f45cf90451aed3f2604f85f11f92420c17a5045986e2e7c0588223208a43b461684231856435e2ec8e1c9d233a4460e50c987b630a282ece151851411e1118c20a08b30a43d58fc387b6309a7d6c7ab0792363235ec06117461af427980311f6230aa798c1e703ea307c9e08c3484cf099c02d4019a82608a46128223184213cc013801f00323cc461684fd09f630d461984af1d0e07d49e48fe327fa0382798c4ad08393a161838c3905f6309ca0993c89cf30f646144d77851e308257dc59f27fd21d661b829b184d1fc614e94088ea301649eb46f185324f52360c0d710e91a3e1bb821d05020c2412d86f10dde3a3c7858009024505061bb8c1a81ab16dc2d140cb8d1e30e202ccc37019630b402c8140819703540658c23053a016a065c0cb028330a40a093f280b3435c61c86c118464fcc1528c2700b2128c9ec474fa2123082360c0d500b609de14e8c3682db3eb409440cb819601620a0c2a507ae309a02cc0d51cf2308410e8259008a079c8648c2506064fcc13e82a5184e0bbc36082d904b61bb43788f0d1d1e3cc41d48059185a435c61c8321125602dc0a0806927661fc460e8eef026a503a02cc04501aa43246128e7918424fcc1528c270606087413e825903ce1b0412d86ed1e1a411c30886f10e9e1d4461c8613185e409c74583e90c060ec402c8e8504ed01667458e950aa613cc81385e300b213bc60d852f183a4f7c61a851103be05e42a885a70b15032e0658c23053a4112065c4a5093e12ac243804501aa079c3a88c3901963f5461340cb8616035473c8c2f00ca30d461882850196308410e825901aa3bbc0b686c11836096c35090e48ea30c8489584ad004202da360c0d518460de43608c1a8d970f6c60f418f9872195424780cb0bc60be405a84f30d96306c01f81dd0016308c18b8c2520ee1d4431c86130d1e30bc61a904f0a0e063a005c1dd007e0dec0058f0b1e2e1bbc00782628017002400590fa8d9710449e544c180c6088487b827d050e016c5cf418f88220acc1d88c3909e6178c03182f9014214342c6855d1836307401f81d72846309c0c7932f20ba30c43088655019635da0c7c5e30aba3074a118c2703ae413427685531866018c17c8465098230c4469814515f6049460f86cb0daa063c0d78fc2a8470be41888313184630a4110837b0a5d13060eb803f0caa032c260853b174514be13186cf01cd0ec661c8499093612546168c35185e141c61986210a0e3a54276858d0c6e0ec45c7852f16d50cae24a832aa84310c45cf541b98360e0c6145419870603c40a14283843e0c0c141825ca793035c5cf802f01b6307c06f8c31017202840e8814d2832308ca0d8489091608ac6178c2d04ea09ec8d4827d06e613cc0298ee12791506e05c80d7173e036c60f94191846018c050941f185a506c13a827b04fa1e74182837d1851507e06b8b9f01be50762138c30a837009c0518416a83307441818c60a82f05140a694158276306a9f8c4f309fa4fc2a09c5f1186d50461b98383281f039c60d540d98c2308aa05c61105a950262f99045082d501e02280d7016d4f9e1b9838327ce306aa02c427085230c42d78c32a807037c9ff8c30a7f7309c14881f9009a03840c28145017202844868bcb000a30849e985d921ee308c11182971c3a09ca9f4c063060a3c2a9e8d3fb173e4f4461993e9085230b29f4c135090e106c09a93fb280630c45cf93dd187212549f48c2ea807122c244848f185a30bc61c93dd23514f469fd8b9f090e04d49e88c31091630b4a00cfb127ff10b461553d1a7f62e7c0468097090e04d409881450dd630b424b93d118691bae1b98fb11a3a30ac2f180310702308c14486eaa7d304d49ff8c3527d201342438135025a04c4a0093d1030950067a0842918654ffe24b93e89ec3)) (q (ReplayFast.packedGroup 6 0x5340e88db701cf018420e40cb80c603c460d82f901c6007400681dd01ce309c1958c230622032c7ae940701b62e7c60f814d028236dc14086af1871050607881408657032c0788c1b06f608840738c2703ba018c01f82f901c6009419586f91e160aec308863718720c549ee8650819712ac25680ca81cf039c20ec0f318390cae77c86ef02563e2c37e40e781e2306c0ee82b3007e038c01286d70322154c2ac868f184608840738c2f1d2a184437b80910db1039e07180f11836077436b819105f2018c2a985590d1e308c1bd8221007e0094195841d09e63c5c073843f0f210cae2f1832b27ba30e22acc4ab094a30d42ac8c2e8d1f018c159868f0de21d3e2f98c368de303c460d81dd05f2038c012841d09e60ddc78b468f80461a3c36ccc39092a413c61746d781e2306c0ee82b300c600fc17c86d70db23be404c86db18461bc418f8487004a0ec420a46f1890e03c460d80e3004a005c00e8023001a02dc37885f51872123c61890570cd2307c20a9127173d1bc613d841d06e613cc07346db8db61bec36b86ef04420dec15b832904b51b4609285e5181a30849f193e5186114be1448b9e83b7121c0718023095a12bc2548c2d186a30bc2ac81db07c614ba366c017003a003405c8019016e128c61846bd9cf62e7a2c5d05701be4fb2297c4470752502a062c40700b203149f642f985f214bc61c80230b160d84a09827a8a5f0c3429746af80461a3e1b090548cd3005c00e80d91ec517f661885ab818630b22c5cc23061214be61482f9001a0f4400b8025003a4a1215cc30b09fa17942974281891e126424a8c31185a30bc036878684bf307c0e88793024630a41b9932483cf0774356803f00324fa461286a900121cdc18482ff1846309c3608b9f03ce3a4484141f187b2036c60f41e78bea078e2138c2c81df077401f80190002000c017812318423be483f8427185a17d461c848f061a3c2a020c0410442018c00c828906ea3b647698c1d0dde41b49f48c3503a6077460f8c1b01de3d040aac4311865032618a8f20818b0a9414c85fc809f0c1c15c4011986e1b3472d400d818a2e7c02c8c1f001a30d40fa8e78801b03145cf809f1e0603145cf8059183e00340aa8c1a801b0044618848d018a2e7c02c8c1f0032079c616800d184602cc06481ed18520c241bd804f0bc6106c81384f3185e019477d40c9801a308c0628b9f01920bf46138e7b1842087460e80111862016460f85ab091a079c61681cd01660de47d382810da21b4c350875304be178c20d902709e630bc2ac858a81933074030904d002230c42468019001a308c0e683791b6d03160088c310032079c616800d184602cc218842d186630ac61b859f1f623e7c2f185ef09e6142c61a8c391836078c9e0830b00162e8c61481ed183902468958c36809f003461180111862006404881cd06120dec027879e81230044618801903ce30b40068c23016601940308091185e30741f481eb03da306c614800b09e6105200cc0c5019200620f3c011018f30c4061c4270ea22e7a008cc3700222e7c02c8c1f001a308c0f38c2705fa031c06141e781620a947a440c380222e7c7c18c2100b2307c0068c230186053c60d81f103d607cc3348c29183a30d4377806103c641b2061c00d18461abc61a81e303ce01840048c1d03d607b460d8c2901860dec34746af8d5e07cc60d46af83de30740fa8c29001a308c1bd8f350d1f1b3c34741e3892e078c616468f801a308c0088b9f1f061d3a0f3c011173e3e0c610800d184601040e680990d8a3a3c350866903ce306a334c00d184607c461483752211079e0088b9f1f0630840068c2300820734061904d03da1a3c61440c3801a308c0e68fcc8023003461180c3185207c40f68011183630740f38e8f1f4d079e61b80c3185207d461a801103da079c60f80c10cd230b40f18c1d00c200346118041039a1abc77f8c210d7a02620f1c49b092630e40f18c2e8d7b003461180b106060bf435e4669818630a40f68c1d00c2079c60f80c103ea30d40f88c1b209a004461b800d18460734058849709fa448c54e89971d1e309c18186af184a3bfc3348c208187030c60d81e527f1078e1f4912a81874f040068c2306f60c240e680c303c6307c0608c608187003461186d10d420a240068c2306f630dc0e680b1220244d476980c318421af66128c270cd30b9c7a342778cd21352008c1e703e2307c0a68c1a801b00340088c1f00b207949d98b9e80230044378815f001b004413b86c91f92309c14c800d18524fe40f2814103c5049606380c30033307c02c8b9e801b09dc364800d002207340f881ed1f5a306c8268c2d0d7a049461c801920a93f261ee83d7183e079c61440cb819630d27d6c1cd03e207b40fa8c1b209a448461a427780221aa47d68277173d3eb60088c3705360a5c6138c211de3030c5e5400d8022003443ac297186d00360088c21001a21d2748c29b186d099e6158e6f1859078e0f281e318363bc460e400d84ce2e7c0178373001a030c02986a90d924f6c0f381f103da307c7488c1a9cb701649f64d77883630b2133c277002300440f28c1f02ab07c473c4011801a306c7d68c390022099c0aa41618be609d20aacc1b001a07340588b9f2782396c0608d77186605840aa8e8f0d5e014c214802f186e30b48768c209f5b) (q (ReplayFast.packedGroup 6 0x5e3a88b9f069a308c2f1801909ee12ac2568c3518720c2c2168c2b07ca10642188c330a16005c60d44f78ea22e7c2f18afa899b051417cc2f91835111e3368350887f505c60f423b84761ba4358441d809602dc0108416869b178c61b829b062241fc841841d186219bc17a834c883b16ac13fc31104fd0f560a2813a862f506461442f98a1604f215cc1d5183d0a060ef81e1283509fe61b829b04560582133d04102a908761478c37184217c483f41db983607747ad418d885210bc13341418bde167c2ef860880b3050461b8059096605f682b93ec80b3309c0be8c3307ba307c02c8b9f085e10a46158c2d07ca44aa0bec6610946135461385bd279d051e6ed8b9e828330dc33084a301be05047ea85ef173e30b426a84290b7630ca0a0c4a3186e198473a412787064ae2064c011001a13cc27b813d02de30ca063c3cf1839031606f80c8811b2e7c0468095012e031c065800d018a0c5476d40cb8022007c010806d185e30dc2488c2d0bde43ba063c0492819031660f8c272192307c5cf80c71846121c00680990236032c2d180c5120a30bc2488c2d0a0e30cc0be84ed11a503160068099209a307406283a906fa0f52065cb9f001a16bc2668fb30bea17c465f8c2c818f023404a809718c1031604a84870b46414c2798553191e1e0a04cc31f0642308c3518c288023004420e40518bca09fc009401783be3182009c72d0026102a008c01700a230e404c8c2301e2306c0eb82f9003a003418a86cd0022501c6308b9e8023014461c8011185a128c063401781e2306c04c8c2306f2309c06280991846004461680f11836005c00e800d019630a40938487091624ac05b9057173e1e0460f4127984e04940288c3901e2306c0eb8061002230b417c80e3001a3c5c27984fd09f630d461984af0b62168a065c0c5024a014461c8099184603c460d81d700c20044616803f05f2005c00e8023001a050435f879b0196049c36a873909e613f461283a9186a076c16a80b70c22187461783e3088e154c9134141802230b40788c1b002e00740068487091602dc61880d920ae2e7c3518c1e818b04940288c390132308c0788c1b03ae004461682f901c6003405a8321063630a4612837b07561b6c0658191092e122c2a98c351862169478d8f1e80a3026461180f11836075c0308011185a0be42f28499018a050461381250da201445cf837b087e30a20a0c0c5016a00446168099184617940788c1b03ae038c006830f06263094614822128460eac1bd82b909e613ec3c48051186a30cc37680190daa30c42ce8190818b00446168099184617940788c1b02820de4062414181e2306c04c8c2306f201460088c2d093203c460d81d705f2018401f86c50d42026461185e501c636dc3cf826304fe08746138c2100a21af2062c011185a03c460d80e3002e007400680b9003202dc61884a1093a30d43958c2e8133008c04c80c5024a309c1888e9104e9031604c814101e2306c0628317063a0c446128c29184e0ddc06540c58132008c0624141802230b4011849918720c7c062c36104f502660118141063a02641b08272813302646138141063a06340788c1b03ae01840088c2d007e0be4a098c390bee031424c8297173e1cdc61086a902a62f2a04cc02301323a44795409980c203c460d81d705f2050418e818d007e004461682811862122c04c8e8f01c600341b9941127ce36dc0a384fb183e051461a8c3301b616cc10b428182820c740088017003a003406f80c90bee0a6c7a4418d8bc6004461680f11836038c00b801d0046003405c8019024a1b3405b8c31184e17dc250849d05363cac61a8c2f06e61caa0a0c023186e0504092818c828330dc0118141031b309c14d83611e5505066148c370be230e40a08011185a12641e18127802230b40788c1b00c2075c07182f91e2e13ec61984fd186a36dc0a2803f0d7e1b541ed818d183e06bc7bc40cb802230b40788c1b00c2075c07182f91e2e13ec61984fd186a36dc0a2803f0d7e1b547e081af07b63de460f40118022032c0a08c288197049c1408c23019609ac0088373004a005c00e800d250a0f52065c01101e2306c06580e6887f0c4c18c8c27184a0494143910e819700441b980231e56499c1398c27184a0c740928c290782032a140c0f118360de4008416d8512308a095cc2920a23092093c025082e00441b980f11836008c05a827b01cf0de46114011802212ac61a80f11836121c0ef849f1862006407182f9094a30bc0328db7028a028c7778eea802303c460d82f9004a003420a841709e6178c0088c3101ce2e7c02c866901b2307c02d8eef03a209f4135814502da308a073c0e7184e009420a84f3082e03c460d80e3024e141c61a81df02563a3c0a981250bc603c460d82f91aea308c2fa80f31872307424d8ba2824f039c6138125004a105c2f1841501e20be4288905b024e3a3c6ba874f1845039e0088c31004a105400b801d001a0a0406f80c91ebe0ec2008c025082a039c61a850718660044a10432b986a141c0aa40e78032009420a84f301e2306c17c80e303be12340738f16824f03c460d80e309e6141c82d8126850303c460d80e3004a0a041888313061e308c6148c25082a105c27985e3066a1b3c37e428181e2306c17c80e3002e007400680b7280e02e406d8b9f183e) (ReplayFast.packedGroup 6 0x2c6178c39001a012c04c804120a230943098051088611947d080c7186a075418540c78a1a16dc83740c3801630bc61c8007185a127c006804b013201048288c250c26005c611822100a2004c17e8751173e0a1c00889690dda1bd478687390e3a0aec31c83a90ca6134c23284450aa6062c0634099801630bc0328007185a127c028804b0026005c61182fd0ea22e7c1438125001a030c88780990255030e009801718460bf4092800b185e01943a88b9f007a01440038c2d050e00342f18e6f1a3a06346158c330062142c7688c1b028a05347898c1e81330144009801718460bf43a88b9f050e049401e8011001a1e8c3cf800506e60dec76883d518350106614849f001a07740f081d3183630d460f850d01a9002e0038c2d204e178c61c80411852001c6168e8b00a2004c092801718460bf4279800b1eca306a020c007185a0fa424f805100961d445cf8013002e308c092800d20a2309473490270bc601042608c2b085e30cc28593591836077c61a4051801a001c616804b018630e424a8c2f090e004c00b8c2305fa04943a88b9f050e014404c81db185241441d88e8a8187030c61a8013002e308c17e81250ea22e7c14380510132076c6148007185a012c0658e868187004c00b8c2305fa04943a88b9f050e014404c81db1852001c616804b001a123424d8493186230e461783211df902660288c1b090e001c616804b00261d445cf800d1e6230e40618c35091a124c6188c2f1dfa409c04c86431ef6307a061cf311872001c616850727ba419a060c751085a2e7a028c007185a004400680c100a204f2060c007185a004400693d1028601462868c35091a126c0a38c30800f00440068007012a032402884f3027a4f440a140078ea22e7c008800d085230cc13f800706e6030460d8143027614240b782b918690306003801701cd013e1b98011001a051408e9414800f09fc0618c310ea22e7c009801718460bf4143812700b230e42118c2b04c21bd438e8007009e368c617849d250e03043088fca809f0514008800d09e6047c0274007802e308c0618c31024e1d445cf8013050e0bf41308eed0d521bd4397827f024a10a46198011001a014c00393d30816307c27982811836077c61a84a11fc50a060b7813c84ff005c61180c31862049c00982fd0ea22e7c143812500220034064805109e6050c09e8373028a4dfa093c5e5028d01460288491092e30bc0938c3480a3030c6188013002e308c17e812500a2051e02c8c38824f030c61884a10ea22e7c211940527c21342064c013002e308c3a88146809f04f460d4017802e0c74614804387ae004a020c0c126f64a1a00bc04900261d445cf800d002e30c477e8c2f008630b414880408087005c6188049001a127c05b8021186e17cc7ed4041802e30c40248013001a10ec0208c3509423d2c05b8c2500b230e4309804309421d445cf940509a9010e02c8c37184a049432983390c46308414b87e48083005c61880130ea22e7c008800d085230dc02c8c331872010414081d503be307c60d816f0275010618083e3092201940928751173e00f4008800d1e161ca402080430816306c09393f080830c040928751173e00f47f686a9001a178c83a8c211796051478990fa802f005c61b401987064f6a00bc5ab002604943a88b9f007a004400685f321da099c6108c35005e0a342468017187208ac180827b08620dcc1408c33204e30bc032869d099a3b4200bc5f3001a12b420e4013984e004c00b827f1845005e3a88b9f051203246188c270026012c00b8751173e003400c8c21056e30944b486ed1e1a013c1418c2f00da02dc18a8313187230a424780408507006461082b7184a309c00b89690dda3c340278283019230c4009804b186e1d445cf800d087612240208c29062602dc3f185ef0c4e30e430987e4809f08841418c27002602d425284ad185e30e47a2804e856f03246188c27186e1d445cf82a184a24ffa00cc0c91862309c009804b002e1d445cf800d00310a0e0648c31184e004c0258017186e1d445cf800d04fa0a8414d8c211846006600c86a91dda0a0c8798c25187212b47af40198ea22e7c00c8011001a3bfc218814502a60be461940c9984e004c0258017186e1d445cf800d00b219bc24f8c391ebe135461283070192308c11082b704fa0a8412e8c211dda00bc354890d0617170460f42b7801a30dc009849f0192308c0258f5f184a088433780591872005c1a8834b06260b5c614830b0dda3c3402782b7185e307461c862127be3852185c751088e2e7a064c29b062217cc86a4013986e17f4337801318460a6c8fa4013986e17f433780c9185a1d445cf8013185e03042118c2a818311d42694013985a17f461b866f01921d445cf80130182307c3a88b9f085213542de8c32802701942fe805918720c2c6168499186e19bc06480170ea22e7c008800d069a10a426a8c33280a16f461a8c1f03aa1e7c009837327e1111e1448968869b1d4429740c9985a005c06480b5088e30da064c0b5015e02a461b8751173e003413e82a105363084611802f069a30e487986f51dda1cbc354890d183e109c6188edb093a30d4617804320e2032460d434d8ea213dc5cf40178ea22e7c1a68c23002e30b427ec5e5187213de02c941c802f30dc2f180171862419473790270905)))) (q (q (ReplayFast.packedGroup 6 0x400380b90022004c3d58c21005e3a140298c250d5208a4364800d209a097a009c751000a00040098006801f1d440028001000e003c009cc2701c20c040a3400f8012308c000800b1836001c0078c29002630947428c2106fa1eaa009c00f1852002461180030016306c3a88b9f000a307c0a6800701720044114800d183a3b8c0178c2105260b9c750400f800e037c61880091846000c0058c1b0ea22e7c0028c1f029a000404b809301720c340778c3900a61aa40f38bce801b41ac607903c80130014000801106120c0c6148c25001230740e5906a8013002c60d837900020c0c612800705fa309c0018751173e001460f814d01723b8c018802f185630841288c3680071d445cf816d00021d445cf800318520bfc1868c27043a30e2002c00720ae1d445cf80db184e078c00082ff18520bec612830118720bf4611837d1cc100060058c1b000e02e43a88b9f00020254002800920ad001660f800d184e001400383db264a30a2006c001012a002c60d800701721d445cf80df18620026004940c800b00040028c2d06e60034611800f091e122461c8c2f07d20242007c00b1836001c3a88b9f1862415c06f8c1f0f02309a006c0070012162c6184009800a30b43a88b9f091a123c61a8c390bea099a002c00b1836001c3a8848b0932125c61890571872023461a4001801e0014611800100070df413e800701421d445cf82791d9e30841468c27186e037c2f981e3186100060058c1b0ea22e7c0a98013001e001461180010016306c00380b90ea22e7c01e8ed1000600bc6db8c2106e60192000c00b1836001c05c80a10ea22e7c006806300c2023c0008009184a307402983b90d521b247c78122800b1d445cf800b1836054c1a6800f002e0014009c0070016306c0e88c1f20ae077c61a8751173e10b461593ef086230b47cf8c32800b004c613834d0016306c00380b901461d445cf803d1e163b4454e86ef000a13cc12e84090bc635da00bc00b1836001c05c8751173e018c030808f184a307479386f28027002c60d800701721d445cf80db183e0744630400f8016306c00380b901461d445cf803d185207740078c2701be036c6188c1f029a004c611837b1fa630dc00c8c208027002c60d8751173e001c0078c2701b6307c0a68013185202e43d58c21005e005c3ce80530012411a00bc27d04563caa007c0130ea22e7c007828d050e013c61082231845003e00380b90ea22e7c01e800b183630a40ee80171e161bbc77c87370d52004c051804318560164611837b0f3e014402085e3001e109c19a8c2d09e63e3202cc0130ea22e7c02c802f184201961118007014221d413940598016306c61481dd0ea22e7c01e80070172005c34f40438ea22e7c0188042802f004c614800b1836001c04e8751173e00440318065000200246128c2f002e308411290df1856013c02186a90d92054c3c9405186f6096a027c00701421d445cf827d050e09cc6114043800e02e43a88b9f00220034216805320ae10fa00bcc290ea22e7c0058c1b02a61d445cf80090016306c0ee800701720ddc02740139852005c6118013008630ac0088063184a08a40328c2f21c2001a027c1231dc22f2a021c0070ea22e7c0218c2701be10b46184043800e030482b86ca8083001c618905701be3f0a009c00b183607743a88b9f06e6004c34e8c26803300647858db70dde003c21682631856109c2f1859f1859006600380df18621d445cf80630542309200bc00b04b20e12005c007002e037c618800b0ea22e7c2188c330a16078a00bc00b002e30b42858c330ea22e7c2188c31184e001c06e93ce802f1d445cf8007084e05f2005c011001a050c00b8c2700160064611400b801630b43a88b9f09fa005c61382fd0ea22e7c143800b185a00440068143027a4f440a28373000e02e4211826126fe30ac2138eed011e30dc82b86a927f6307a00bc00b185a507c003401383e2001a005c011001a001c0518751173e002c1408fb10026500c07040138022003409e81450286001c05c80a3013a1d445cf80df0dd6309c7b082ff062e308a005c011001a04f400387510016415c0c2400b98661d44a1040078ea22e7c008800d000e30b40058c31002601042558c3503aa077c60f8c1b002e0a040aa4041802e002c6188007185a1d44a008b9e802f004c0058c31000e30b43a88b9f002e306c0ef832a802f002c6188007185a1d445cf850b02a9004e0058c310ea22e7c9ff8041184a01ac0058c3100a2001c616804b0026005c61182fd0ea22e7c092803d001a0f940218f0b00ca30bc2529051016e30a418d804f031e3a2a027c007185a019461784a50b3d010e0208c2500d6002c6188007185a012c009800d0086105c82880b7082a30a418d818e80871bbc3a88b9f007a004c0928051002e308c17e8007185a129461780650d7e1b5414380b500823094006804318520f4c7fc837307520ee412d8c1d001e15640c84041801630c40288007185a004c00b8c2305fa1d445cf8287024a00f40068221221e41dc2f186fb085a30ac1f290271fa2105c6178c39016a184c15d83c31e9a30a2005c059000e30b424f804b0ea22e7c009801718460a1c092800d013201048288c250186178c7378c2b0062002c39d86ad0dde014c0278ed28017001c616849f0186178c20b83e11a3a) (ReplayFast.packedGroup 6 0x17f604084808beb01fc8ec45eb8b8a432a2f2c629205116de28c817e8b5702442a183d523a60f94275459f8b2a4f322cecc470fb1162e16086228ab3009408b450d977e1432191c6470c3d022604483228a5f491c48a452787861e2a07ec23d005103ee74c811681f3029c1e840bb8176422a07bc0fd01f603e407b8a6081fb236443d80fd114514561cd89228a1b29041cc88be874f0e9c54245098ade247a280d1cd152d13fe1cd8a4a89fb21bc90783a5125113de4e68397151513ce1cd91fe899b2e3492c8b8e8983163424d44a58536452417744a1943e482a24fc08305dd126e2b08fe50a21125e72a827b063e188224ac3a51141124e8ae8a88892314247f2856089131224246c39b1135122647783991515121e1169149256217e223cd12f1ed6170a079c0f30355118626e858509fd111e1e38eb2888b0e6c53944438cf64702148c683052105460a893c6887f1a149254417889e4e9a13bc0df04ed0f8e14c920887ab150c99543b98952239a0d6c1eb0359034e069937687631ed464343ab919e4c821c1c5a725f500b6658802d19ed0dee1f284ee805b00b46c943779d1644b42404289a6164c22045c15306f20a24771808b1f5d0d3601291b502750ae61f384790801030e0618bfd085210942108bfa8187030c15c842f0856300a15cce0b08622fda061c0c31c190806086809083f32a540fc8a81057229ac292858304010ae654a83a50572227a100c20115290cde3149282863b47ec2af4303864a0be6259865c85cf18bc13c42b983f22a042b7857314ba3aac492420186061e820fcca95235a19ec0fc857d0d322a4c1008a5d05ce146418e85450f1a29ac72e84d90f4245ec17c9153077e467c08d82b885cf080452e8699152607e42be880b101e0cdc5358391145a0534546862f05cd0cde19b820114ba147c26c81f90afa45ec17c839102360d34516433784022974105857712490be61c88a2d03f215f417c850084030ddc53582010a8e0cdc3ba84ec86ef0e44516854703f2202c4078593029a0ddc9954337872228b48bd81f90afa1a6454985290f42397c1df862f05730e141368a8c8403151c15c818302360e44516917314d645ec33d81f90afa080429490170f421e341ec874517b6109c28242b98572451419b90b102d2151c0fc857d1016203c1a6852914d6144c0a683778b3e13aa1a6c7a1077e0f643318385053635c219bd0b1021624940fc858f0ada29da19ac10b03090cae745847c83f345ec54a83a503f22a54405880f113e0804535854507220cac516814d1519080634c8a93152a14a45938a8d04fa0e44100826d1459080654a83910cf61a64549880d0a521a343ca86a50cba195c193833707ba0f5c31887a10b121e7c10085c10b7634d2100cd330b7e367a0fcca950cf61a64549880b101e0e941c8832b113e28b4546820114d614a4346879503f20cd4764433987ae19620fcc699152612fc25a84b30c6619540fc83038786389c51e42018a8a05320fcc89f152a19ec2d38809101a14a434687a10f32162439287370dbe0f7c0fc82010b8615dc181432b8d322a4c3178a950cf60cac53585290d1a46843ca833587ae1dfa195ca95072228b41d2889f0a8a48d218ec5190d190be61e182f8862f1064717430b8a8a1452181c54714b90be61ae8a3c85cf14cc72f42df8b8a179a061c0c31c490b3e197862f1d96454a15dc5d30e220db215cc39b0d690ade517838707362bd2150c2a1173618d45ce42a18c5a18bc5cc4293889e0fe4241403d80be00f405d8f5484ef128c13b42918b9618d42f4428d8c0e34ba143c5c522a6427c39a42838c5a465c86842818c4a187c13fc31b0c9d09e63a68656818318bc06041df89d2077a031c0631dd1076e0ed8c3b1879099e84985410b1a4e147ef92870a22170c772835d1fc9098e28980e9266509862be923484bf3b1c4f1425d846e1c341b6425b8cea425c310425187da4ea2115c3c31e5108a679f8256843b3b2c34b40198062177c861822505d600620f8c68920fa17aa0f3c7a50e2a0eba0d2c1a5035607bc2af41e397f611a45fc41e19882340a0efd1cb0805076e0378c3b19b60b7c67041d58046044a0e9c0a12471069e01385dd08050646967818f9e2243420c6c09b014a08520bec2b5255505b62c985c3093e14520b1c10d09d9057664b861682ab03ac0d340cf819e020a0a6c1350a2610444f1414796e2488a095c62505ea12a487441278782395c38983de824b009c16682d3063623da091c63f1f6d047e20885f6823b150427540ef865e1184391865881cf009408840dd81ba32340ad8bc881bb052c0a98bbc81ab2dbc2c18b7e81970d745c040c9819233540a98bdc8193057c0a78bcc818f10242f640c397fa10b460240c18b8a42b204cc163178102560c383ab0aca10ec91240918a8613b2047c62b0cad02361f6843b12bd01961f6872080c318841788629215d016607f903680a7153c2764051a66205ea027c2c70c49010e86183f7008300a4165803188a6189200cc0810142034c74d82ce802f2bfc2bb924280274c640144011a4ae49aa007c47d0906003606980808017092480e40098a4e055c0b2815c800f12340f08736800b0f1445240038c92193c25486248003002c60d800f21ee003c1b980091846000c0058c1b0ea22e7c0028c1f029a)) (q (ReplayFast.packedGroup 6 0xf6c6fa403f852a016c050910b044609cc2fb80371e9e0bfc01f842b18ed00fe14a805b0142442c11182730bee00dc38982ff007e10ac680403f806e0a54111827300b6028488585f705fe4fcc01f842b1ab100fe01b8e7b007e0f74368403f852a3d3c02d80b9044609cc1b9805d028a024c050910b0bee0bfc039803703a200fc02f848f1b6e1cdc07186df1f4606bc04b842b1965025e01b8519052a088c139805b0142442c2fb82ff012e13ac08b4097852a088c1aa8272806f0a5402e8e7b27e606dc01b81771ba60f746b24037860206dc08d82951e9e088c139805d1cf6016c050910b0bee0bfc049814506e6036405c93f31c3a07ec01b8c5118fa319400081d124fa19540728db710d60e8c3f34037860206dc08d8093052a016c02e822304e605141b980b927e6017c01b8c9b1ad203942478db703ba0df46a64037860206dc08d803f052a3d3c111827300ba016c050910b0bee0bfc049814506e602e40e88073197232cc247846f006e025c487407383a2017c07280731b6e123c37c4301836e046c14a805b00ba088c139837301b24fcc7a78c7b1c4a358c0bb8cb71fce025e16b8096836f0a5402d80a12216088c13985f71e9e4fcc73d80d905fe06dc1808c6707ba314a180c29500b60284885805d044609cc2fb93f31cf602e406c837301260bfc08d81b70602051402f8307193a35bc07284991b6e0df437d430780be0a5402e8145044609cc1b9805b01b202e473d81d107ba3774655849927890c060bb8dd907ba35b217fc22321ad06de20f82ff04460a547a7827300ba4fcc73d805b0172024c08d81b707ba313a17fc223052a3d3c139805d27e639ec02d80b90126046c0db848b028a0dcc02f841f05fe05dc1ee8c9901ca36dc0ee837d1a950bfe1ee8d5c836f06dc0bb841f1b9d06de0a28373036e107c63141b78916017c20f8d3d194e07449e2411b852a016c050910b044609cc2fb80d91cf606dc08d82ff19da38742ec841f19d10bfe14a805b023603649f982ff07ba334217fc1b7052a016c050910b044609cc2fb8e1d0bb2046c9f98129083e33341ec8cf2836f39ec14a805d036e33ac0b88dd2836f0a549f9811b07ba333a08dc29500ba39ec9f992c102e2198a049c29500ba088c13983731cf64fcc7a78093012e0b5c08d81b7060e4b040b88df705fe374a0dbc1b7060231f47188d691fce05dc65c41b79ba634fc63281770da9046e73d80930dfa0a5402d80450136088c139809701b2028c04f93f31e9e14640db811b0a260f84126835d22921ba409489e308b216942e1840b061a0c046e0440b9c5613e471943e184463872183cd0f060233aa0dbc093052a088c13981290702343c1868cf48253088c14a837d04e5025e1118295012e09ca049c223052a09cc049809786aa3ce2049c045052a016c050910b00ba026c11182730bee178c1b980d91cf64fcc7a782d7036e0c1c2d68093012e0f7470e85d9083e358204bce411ade32040bb8fe71975024e04b8093028a0dcc27d81290da61cbc210840b084a386c1f085d9257e094a2d6cddd084a1c82183c29500b6028488585f7060e036473d83010b5a10942108dcd0bb218722d6c1b7052a0174111827305ae0dcc73d93f31e9e0df4180830d1fd634ec6e28fe702ee32920dbc29500ba39ec386830d060206dc2d692c102e237122d6c295044609cc73d837d19cd06de3868301052a016c16b80d91cf606dc2128cec836f0c041868093052a01740a2805b01b239ec9f98f4f258205a47f58dc31a7632942d68033036e02f2386c2951cf64fcc3868cf11a924b041ec8dca8e1b0a5402e93f305fe1c4438692c107ba355a386c70d052a016c06c84251a251c460b883dd19b11c3668c92c11c0d0c1e16b829500ba088c13983731cf64fcc7a7870d060e1c4438e81711ae60f746f143078e460c1c1808d3718b636a47f3817719411c8e39082fb1b76317c69c81771fce328a390cde318da35240bb8fe7195d1c7673d87110e391c3614a805b0142442c11182730bc601740a2809b1cf6011438687110e261c7667282fb19e11c4e14a8223070209ca388ce7b061a0c1c1808ce125823692386c09701260dcc27d81290da61cbc20583e113c51bf637e8dd7060e369a37ec2fb060236d237dc1d103ba353a37cce1308de31f2374c61f0dd11bde4b1858512b91bd69a58b028b5302941ab83d089f313e42d48a6516ea0e744e146f386520ccc50d46f18de20e441c689c48de3268c1d18ace8ddf0e8c4d046eb87b20f7467346e9a2920bca36dc6db15d20e8c4d446db87220e344e646d98ada2d5236bc6d7071a0e8c49f46d791f60e4448341e198820784621846f1a211b567f38ca88da310946eb46cf8c5a381a366ccf709f637d2365c9d3065e260a364cced1fce319a362c4090a3a37da35fc3230501038602a820f01c11af629f852911c51ad6358849587361252358c8f507322a5a357ce55054d1ab61cd8a7e83b30b1431041d783b2075c0e881dd1a35076635681cf03b2332a356ccc719851aa60a9814b176d1a8e16382f28d43091c1b8469f853a1fc42f9802700b6028413a469d80d644ea139c05b014209ca347c37919f919be11b8fe88cdb0d5c7d44669a45e15dc2ba89508c7311643134633a50a0f32318d0fd01e602ac20b92be8c3b088c129835524cd) (q (ReplayFast.packedGroup 6 0x15dc284433584160cd23f4c0eb03551f9e2c28bb28fcb0e6c54147e38b1a143a3efc10700511f5e2bb856912c11f1e08280288f83041427747b78ae215bc58b47b5845e408a3d5c39b14cd1e8e1cd89208f3f0e6c544479d87362a1a263c4c70f3712ec92d8bb48f33466c1f5479388a2003a1a4c4110a1d079e1e383490312079a3c8c45325b91e2e2c685108f1310ec7ef478780fe071a3c1c62d056a458a3c0c7151e491dfe2be927a8eeb405413347538566096a1f0c62d07c11c0e10581c5035a05fa30dc6450c8e02da235c5c70e2e1c643aa87030ee2175489c846b0c351d4621d85648e9f0cec39dc341016d1ce698c86d288df028473e4467814602cc10840af83c2054c0578baf08ce11bc5d64307860e0722177c35105dd0c0e1818bb48e6f0dec2fd472fa4ea157a396c2f105ea03441a8472b855a3ed415447298e46145c2a7405185460142391ce3d23bd1a760f692a28037006c34e45ab803616aa390c01b1d6903f600d80fc8e3b006c8e94633803618ca12fc01b04bd1c4e00d9232829b006c0a647118036457a091c01b02451c3600d8efc818b006c06240138036004a37ec01b27711bee00d91908cb7006c32d46b380361aca37cc01b21bd1bd600d93788dd3006c86d46df80363ada36ac01b21891b4e00d92be8da3006c9a446cd80363e4a364c01b25091b1600d929a8d6f006c91e469f8036475a347c01b20a118ae00d8ef68c3b006c7fb40b7803602da014c01b005116b674585fe89f708bc6c544f98b8e126615a815c835306a42b1448f821240da225c07f05e90f863528ef30cb10f6e03f81c880830fdc02040438036010a1e5d36b01a20d3a1c0c4031d350d1600d90110051010600d84012012068c020433d873607e2183d07303950c061fb84ea84e7006c8c6405d803601fc17a9023067a0d1481b81c900ba131425d844d094e112c139929d131109ce01182c320e5036e06d830f06a1086688e868c83c7037c7ae413d81e204f2057c1e3175502b62e5916e8157093417b409d8b8a4842045c2b522ed012e7319102809318d48b140478c564b62022c4d909cd00b631492d88037006c016839107021fd404583a30fbe012441283ed07ea012c40c401b870200b41c887f50116006c0258819008a15dc3e34045808e0114084817b041615bc400404b8702022c02587f50156027402380450a8e150c086817b2542085200dc02d07220e043fa804b0a32022c1d187df00922094055809d008e011400d8be7080605ec2a38543042a09cc68a822f21cd01261258d150f8e45c424c402d8702022c02587f5015e02b4055809d003620ac1c687e906ae0f2c41a83c107c20f6c211842706020864016840910a2150c2a284031d8220043038d15220e135410a8d4e805b0124023804500362194302860317ce05ec183802c84330124023848f19e5012e3fa804b06ae2782025c047008a022c02581828117022c1c883a50f6d022e415838f0f81012e10c87f5008e01140c0820b021a012c82c858d01161f5c2b6885881170e443e3856d1039012e3fa80ad0156012c0248047008a0d5c7f0836f079613e44158851109620d428e83c11a4635fc3628bf11b2a33e4017808a89f30e443e384998aee206210cc7f5008e01141aa8219015602740238045042e02643e083910f6d0f860258049008e0f82247c3791b1d122e2e284090ba240c439a440b99e2375c27d8de287c3364467a43db8092011c0228be306f22f0a1c0c35d13c10df60a78bd4860f02bc04e8f7a86030124023868f1b310bfe16383bd06ba07d476f8ff484e719fc340881a849f0b3431041dd81ca304c7848e2883a30a8470441b78bf64b9c2fb41b1852e4e4a0a8c61f0c4a0c6c95b4129863245f208dc3f321cd03965ec93b51811038e2048e34812f38246fe86131b61024e2a293bc80eb13cc9024073a2920bc202fcd5f1a5a06c465a405d80d2455a01fc09f1f0900ce0228223052a016c139809b00661a7c01f83e513c500fe1aa92708067088c14a827306aa00ca01bce1f1c5e107c71f4033808a088c14a827300b6026c050910b006e094c2f89271007e0d74019403f87f6278a019c223052a3d3c73d805b01b202848858037049e17c4938827307024fcc01f803305ae0dcc02e83dd0d9101766a083d706fa353a019c24f05ae016c05c809f01424fcc7a7805d19ae3154019805f00ea1adc77c90e307a2355202fc46508d242546b5405d849e0b5c73d8f4f06e601747f383dd18d501761ee8cee807f0a5473d805b0142442c01b85f100ba4fcc01f8177193e0f74656403f84460a54139805b0142442c01b85f1007e4fcc6b883d906fa381201fce7b052a016c06c80370142442c2f88629044609cc04d93f31e9e011428c8355049e094c93883810a2600fc4f1835d06fa320c1f3855f0afa0bcc159805f00e614a474f40738dea14744c086cc80bf10946b383dd1ba900fe0228223052a09cc02d809b0a320174050910b006e028c2f893f306aa0e042898253049e027c28c835d13c60d840bf8c83022e4d245a2403784460a54139805b0142442c02e80d927e617dc04982ff006e1c4c01f842500be10846ad405f8bc605141b980b900be13ec0a886d30e5e01cc24c8d1f1df501ce2108e1a80bf1084682403f852a016c06c803f27e6358c73d8dd10252) (ReplayFast.packedGroup 6 0xa5600a824700e60a543e584870da61cac17883f707c613ac29b854f0822047c13b81dc8a6f15042dd847d1d160772039c34300e63e0417b4295802a091c3668015048e002c7cd8295187e0d0c8a492770a6d0a5600a800b1f364af4123835b0d421cac5d684e9090e0f9414a92a70bee0f8c25187728d9b3cf424382950682483214ac24713c6429200ac84106aa0d5c3c086990f02181400a83cd0e520a5433d8a9d1a2a08bc5a285491c0a2a7c982839116510a563948781002a18143c18a9d021234543e6835b0d9a104c8a5826b052a1acc4bf81c503d61fd23c1c391154d1ca63c08015021a1ca439c908f189a21543e785670fa11ca63c08605002a08048ee8ac9189a080433d868d0f1e1d640868d1512461b4c11783ed06f6175c2fb8a9f1041014e9768575155e2c8409088c6802b005434c8780802b005402983891555014e00a87810c0a2a7402985210a960f3470283a50009014e2a88afb08222ada00ac01500a6208a00ac7810c0a1e0c00a8823021e2adc1bd811f0e5218a42be8e5e802b0da427684eb021e098c109801522351e0e28c8f5109da13ac88d82628f030d543c042518a5209423c0c8d70f061e045a3896b117a2564346878f0eb21c541ab91c5245215dc48881091a2a082c11781c51b16061c5788f25161925664ac922892d72d6c1ab8b4712d64714346878f0eb21c544b989111a2a01960328f3c92e715cc56f496b821a40623c0c8d70f060d5c100896b0cf648a42b4853315aa4714346938526521e3c0c38af10f022c324b5c2011179256628f8a5c91c314cc56048d786aa235a46fc959265225ca46bc783116d23565af857712d522f656f856f2451014e08780528b53029c2d4478386aa1e0a444c4110bfd1e0e3c1888906ae19ec45e88bb11ae2d6c1c888d491af19ec346878d1cba0e445508add04562b2a45ec5290a662edc8ee48898f060d5c46b85290a7e22f4455888911be23841e382b50c5a27162e3815c91af22ec443c3910e0d1e0e34d888706ae2b343c1867b072222ec46acb7f157e2b9468a822f21e922ee8b492f5065e279a3c1cacd06ae14cc33d8391138a2a644f48abf07861e0a443c69b177e0d5c44390170f1e1d641c889c30e0e434c98148878a6614fc44388d511ae22a445d82b50d020f1c9804bbfa0c6150484984eb04c6099c1ab911b0136029440b82111dde02643d7856d0f792ade94b86d2925f24bc2bb8569126524be55b856d125d2ede1c88b5b15692ebe62686d307ee3cf2569c9370ada2b4a56ccabb0ade2b625d6c7df0d9a0dc25d5c41115f52e8e557857115b12e7e1e19168940328042b79292970318b496c4b7f927615dc55f4b7393d215dc485482387220e944388573115d1f263e48573104526de1a393f71c2d06ee0dd85c2901f203c4df8571136d2dc653f856f14b52b36086909286a716342cc42ed85da0d4a4a3d18109d9244649e8973122244644a34a5d87222b324a7c94f0af229725b7c92f0a3e24c2532ca65123215d448b4a658aee15e452145318a62147c5324b59955e15e449b4b559576147c5634b478cfe1a045664a87894619320f6c1ed1dbd0aae1e6821303ed07ae0f581bf02f506860d0856480e701cc155464b8c960aba4d4c9a915751ede33e8a8681ab03542c08b728c471edc3118b32965f0e44546438b95260e2c9294ab9957a15dc49c4aada5a2292652b857514912a9e5538aad0aea2ae2594cadd0ade2afa553c5710ade2a9a58bd22b15ff15bc0a345998b324db470b4afb86b64cca564c39115272a4c2b9857915592aae1d28391115215dc4384a9d872228b65168ab90ae624ba47ec5730ae223f254ac57922992a4e4968571126927561cd89d4951b2a345538579125d2a362bb8575125928f651e93bb137d2a2661f824706863efa543c67f0d022b22515c39b14552a0684980e7227d22de1c888b694ef150427583fb0d9129ce1258d1494d70fec1ac87de94d3150c180871d0121299e2bc856d1555168e0f785a292c3424c89f841104c5217e42f87a4929f25842b5894e94bb15b45944a4b956e15ac5534a3d8aee15bc4814a2f8736288a516c5772491286e0cf8564941b14a42998b4693c73e0415849e186ae121c61f49c58a662aea4e1c3a51161235629f853311a926a62b48ad28447088c13a49a3819a072a4aac0a3069d0e0e1c189550ad228324cbc315055d26261a080550561233e84188ce92ff1acc0e5492b8bf60f9493645098a12490448c430b826a0c2a492c3fb1411248e9c092a0817f09b42fd80bf18d1248672e843e923f49644739230921f02fc47d490d87ca144a47dc2410051239e2be928891c715a42ba8b2e919f09d418882f0914b412494048938736224a451c71d216122862a0859e913f048c3394893874a224a44ec3851137420c8a7862090eb18ac17943c982620f241c2486f9fae0e12435d36f0051219642585da86ff0dfc331485983024fcc0bf48518a864cea262c4cb098a02da425c3f9141120d61cd8a5a90570e6c44e4825873629a240ed1c70709206e2b084a72685188e2ba8b5885a30b4431148199cda060a407c56f0aea26e2406c97f131d202e04f92e4901313b427583f70e3920062d181ef0ac91fd603d80b68a6f19cc73582aa8a5b14dc449852d14a514de28f853711291fc608580128a13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71411790430b6e4c1203bc391008e210c03b8923145a2c5c5008109210e00e436983f90526113c4d5807b1cfe157a491cb1b10a20ff40a38573124614ba3e4c9e90ade27aa100c9350ada2b4203bc391008e2a4c3e4820100ed1f265498391008e1f245168ad91a2a08bc982867d148e15bc56d83a3002a269a523c3a316651f2654988430722011c0869319148e1f2436942018402394a549c391008e2c5c0a388810ae614bc755810b145e094427748438722210c5538a93076a2d1e0a38571143d2cce1c889a1002a4b1a3dbc67f0de200543db48438722011c5538a931d56042c421867f09da13bc28c83ed23822e8a590d28d2475231e59688c6963704348094b0d878e4562571c66b13552b7e12692cd21521b4a443c3ed110d2b563ba811c841308246074ad3a65248aa566c54309d52b168f5800b04920d0c90b86071f7d2ade2a28fdf0b1a4be46e34aab80d6019c9db82f2955347ec2874aa3a15618ac9b080b6953b00e434d448f8416123a533c10d12b129761ad83590bbe0fe4014483ba11e20ea523cc4d146f043439c4a358a6614a452949fd8aea27f248bc9170ad62472298c53114a6149452b49e3946a15bc51b49e18136029c1a749c38c5a365a4b9c5c70f0925ae2e38edc92c3092c62e4959a1524df4369493987f21b4a498c3e70abd229e47d901c910f08bc18148238416042c2a392b2808f221c0238391074a208c29988a890470e441d280470a32208c99d88a7127215e4438482387220e940238519116225644988871222a262c00a88b3104604741f690250ada10ec7ef88ac92b30e441d2905f008d24e628c89319d62445246bd0a90dbe1eca461c529118522ee1fc89aa8e0f0ed4383406580ca3fc245bc6991459011e023887e8bc344142f047f58aa24cca06dd02301b6112a3c4cbb50df212ea383cf991fe1011e1c880470e0d110e0058249116d0c0e1819022808f0e443fa844312621e244ac8961222a005445d879512721a945b98ab92606011c2bb893c8f130e444ac9115002a1fd44b08931088625ac55c88d70aee2b043c4892e92d742a436f811c92c30e4488a80151262110c3fa88bb0f1e1d64555811d07da43445ac877515a5256634c89309273150408e933b04ce22d2498c443104522ee76189308cb7279c8b444438722110c32d9115002a405c1ab878d1cba22ec5518aed078647e2457cac1157a4cd454c44438d320e442219303074a15bc457465b88860e4488a835726060e9432d8575114d24c61d288b288870e4488a8f3d07da0ed422189c28f131e248ed492d897a023a488c54112c1237e25e8b328feb1fd444348c7963615ac5a947f5a22a00541c887f5118e4c0a464c343116d231e1d288ab116613649644311862209ea45aca67125a15ac49947f5a22a0e4445a87f50f6e1a343ca87690f1e1d6408783b509de13b41f6854f118e434434c88c8918f1e543b48ae50d32231a45bc2f105ee39548cc48b58fea1edc34687950ed20e441d288ab116a22cc05688b70d32208a46bc3a52595235649e8931015a24e2464cae715c62b940568ac6918f2bac5788acb118317148f243358a8e0cd236cc5410a2111863428460876b1b6479e40938b2a024a094c3b5025104ae0958620917b00948784141895a0502021d08f0085223629493a8911328ac7b74855a5321b22056c6890159210e55485711589208630181bc9037112c991895e8feb005488a47d1897239623e6c56d148d1e66117867b26091b6662686de80a72a7c815401580a6005435087990f961b4c123829522e24eac1aa86d908222a742a291a50a2616542c991310f9e02da36cc01500a6091c8b893ab06aa2a7400a8053048e45c41aa8781002a0d54029835700164eac3cc87cb0da6105c1239171128624bc33d87cd079a1a343ca86a50fea0acc3e888d511be15dc36c47d1848e0bc419293ab06ae1f2c369841722e2250c318800b0fa2445c14d865d0cb212cc31485ff1e020caa3fac68d0f1e1c5472b47d18d420d5c9d587cb0c621b4c123829502d605dc0ba85bb0b6207dc3e7917d016e0bc4224840f064a479c25847cf84d60cec15347cd8c0a27823ccc01506aa014c123917127562cba3c0c3910a661ca62948ab480a70d5c029429580fa4d92029c015052a014c32d46cd91121b4a32dc2470d420d6429b8fba894b0bdc25282f48a6f112c81184a586760b52029c015052a014c25287cb0c0a1b4c1fb811d0d35129600a835b06aa04fc14a80530c0a0d541e687cb048e3fc4369863107ee105c34d90bd09d601f42dd85bf0b6211f40fb84491ea609ac19d86cc852b129400a800b0cb610141aa835b15560a54369841115f60fac2a885371119129632d80530a9a0eac00a800b080a18141aa82470cf61a3414a87950da61a9425286cd064a22dc1d2865d25ea12e446444a58c0a12942f9829d07d64e2c061465b802a091c7f880530cb61b341a0833b010645f417a46cd848e0a9c7c08eef214a02848be465ba2920a6c9cd45379fbe47ec1a9445da6861174059902d10350f8e19d82a8852b423c42140738c3a0712029c295002a091c02986a1090e112c7dd4053802a002c1aa8295048e01cc350805306b210141f18aab0da6196c4214053880a0eac2a691811c3e345c1d2805307ea0fcc46043e3a296104408f826b0f31) (ReplayFast.packedGroup 6 0x77409d865f0162093a375c2130a76198a32ac655029e1baa32acd3b1aae19546a74aaf99fa053c6aa493588364d7c49a4aa987d205424abc60912ae1caa550c45926852a4e4f486d29073105c09780288a3720e442688610a36214a525c2cd0005078622c90fe824322e465e8cfa815f078405781211649234643d857711b121de46885770ad221da523c00911710b9e34182e6945f4abc2b049ed8fea104430448e19dca33721bec8e106f927ae2a0811d07ca44fa4f4c4510c4926e62b68b82935b0dbc4d4c2b10be60a9a4b9cf850a2d07760ee89730ee5269e20281dc92f710440db450786b604ea18ec5070639184e71c86131b7125ce2748cc8928337fc2168dee916f1dcc7ce843082cf22dc0b341b5836a24f649e8423085a37d20dacded17d6109c6f44001974e2e8421181b5000225040d98c928d771aec140496197722ef24a0cc990846326a218c941086210bc2158c12886330042188e1892b33134448495786220ac24a2ceb10809250670f8e3f085a305a038c63b00e124f65f6841f17dd23ae5f48624918b01b41f386d2896f12dc47584b9118924d6745893488ff11fc55980af117123564ba856d170d07860f0895115fa27fc59882b503123312465cbc511aa232a1becbd706fa053c465d11f178d12de25b84bd119514ee4bd853a927701b422886d2915b101420183e711ee189418d8357059922ae4558585115924de37c86248e1b134c251870d0c4d24d6833862687730ee422893a090e72ffc8948c0690e30c6c166437990f221ec43888730d0243d2001c0030c410dd649a837906ea33e249accdf1b29248e83383ea923b2d245bd851d16d5246633d90f4922f4c7c2ed490b92ea15dc5b546138c26391a480cfbb201d23fe85c8d8a91c3054c46a8bc486fb0df45e248d5885a108c685415b82b6054c64548b7a1ba4432457ce491b7a184c71d48a78c5a09e2448c3f70da514ee448853b0a462392448c8ed0a562dd2413c2b5140d208e2bb856912c51f5e25b8b428f9b2f9c01281128f6f1ecc27489588f6b3eec1b847758a8a04d43c5472991c62c72133c8910ad6225a0ddd093023a3f7c9c2858d04ce4a1c0dd4727922e15e43e647018e0215e42b589448e032bdc2b689408ddf1bbc48e856912311bbe2bb856d14a9196e480856911fd16de3ac876d21a24b6c96944778fae2d3c2b68956888326e42bc890280ef15ec393844080a70d7420b8a08808f01dc1c88053002a011c23b8b5b16fd01de1c88053002a24ec2b98adc802b0e4402980470b6e196c029839100ee011c1058ae508ee2d6c084848f157e1dd40e589ed23162b2c03786991542147c57883c3202e46843c78aeb0e02005485989ac8cb7014c1c88ab100ee011c128865a8b6f478c1d18a73135901de1c88053008e01dc2db8aca80ef014c1c886ef156201dc5788add008e19fc292868d0f1e1e543ac86a51652042c27784bd07da0ff432e8e5915ca0c944f687b50bad1bbe1c880530ae22b7232dc575157d01de1c88053008e01dc2dbceab165111de02991e280ef0e440298add104e011c565867f0a4a1a343c78759165215c40858ab1263213bc1f683fd15ca175c117805d13da08dc36981f880a70e44023807700a611dc32d85450dde16dc3db892f0b1a3f7c847844f093610ec8fe8729114e0d5c8f547298cf61ca4411877b0f1e1e9480b869306722382411c76d24622ae23dbc077008e196c2a2805304161edc0848a73039607147a790c08f6f1bbc23b922b056e18b4299931d1d911ca6316863515d916de1c88077008e196c2a284770b6d1bbe34c80768cb711dc1c8865b115e208c3db86ef0aee2dbc36b868d002a1e543b488d48ddf196c3db882300a611dc1c888af116e2b044f487290dde1a3400a83570f1e2af454c876d02f922de56f8a8c915f196c23b80530722258401c86d70aee1bba411c65b00a601dc023820b021229cc0e281cb20864e5a32dc4770722196c91585770a5d196e23b805300ee0e44023820b23d628bc915867f0a3e13642b4868d26161e3c3ca86990e3e1da435282b7015a28ac00586030bb60fb427380f50fb62e0432d447780ee011c5ad804700ee014c128854707224cec297857909410946755882280a701dc1c8804704a22d6c0298545115e2aec4d485750aee16347ef8aaf126e371c105810908ee072a457c047072201dc1288b5b00a61dd4497858d0a8a0d5c24d47758a8a082c08481cb0eea462c55b87028eeb151424785b790860b3e2c68aa91fbd014e023839100ee09445ad8053059e2aec2bb8936859f16dc023839100ee09445ad80530d320b3c2bb8b6f12164bdc49e42cf8722011c03b825116b61a642db87b707462ad456089e9134218b4197801525b24bd455e877b059e13d44b945b7808e0e4403b825116b6014c1d188b70b6e15dc5b787748b6f0944023839100ee2d6c4d085b7002a0d5c3d488ae8eeb48dc49e45b787c22b02029c047072201dc1288b5b041604242db8ac713522d5433f87db0d1a1a643c68ae71cba014a2dbc25100ee011c3db85b684a3220403b8391008e171c12885450eea48ac2b48577261614bc2c68fdf0d32371c21d82b7096618b47ba4843a3da292a3baceab023a14bc2bc856d143e1dd4985425180ee0e440238a2f0cfe2b4c2a3825109d516de10581091a2a)) (q (ReplayFast.packedGroup 6 0x477780d91f02026c369809f1fc201242a091b901ae3da427490bd01424adc04385b10ac21682043c0a309d242f499280a1010e0fa49a18fb90c4a011c9a38ac10caa2b244bb408789d24c942d8856100be053c560405f8e020f0445a400186ae0004052809b0422205c02f80990f720e443e1405f80020084054801d079a029404d82111542044c0248541082a13a440b806d00ce037c155848309a5000604381d303aa0dc4369824b047e0004043804900be22b434c804703ca0024468405f83aa0dc43698001010e012434c824b06b608bc1e681db03ca0024002837900be0eac6f78e050f260a5c1fa83751151017e5d5878b0a2218240798e8100be2fcc2178e0483cb0d6c09d813f016212dc5d58abc83b70f3421880c30c12104409f83ab001225020eac0871f750006043800103a73eec3504165878a2a320a5cab50369000602485bf000104861e681b5119600140a9814b12c102060f28506800304841ad8371047e00a4125808700921534040850b0276000405880b3115a1a641a384b703624a9c325408182b221dc2c68fdf07d2145a000ce3d0a1604ec04f80810b760002090c0871202021c3e680870a9a04840b280490b760aac242847d22c226b48134165892221dc1c7892e8243021c09080470cd104860438e830a9a01240ea8121270a1634075834482430f340578ab110ed02be49783c71285021e1e68049010e091c350869906b21f7c0578abb09d60c0488d81dd04c6251c4ab81db08ce033c7bb82f71f8a1dcc14d85ff0c52059400281d3024105961e68165268e14fc1ba88b483b701240438699015e1a84275911b04c6251c04c824715760d643ef830103ba0d6c37c8107000a0f34095861f056618a40ed85c30afa074c9a588be83a719ec0e941db81a64a3c06282f683a7056c35e88c3035712e413c40af810e0d640248699048e1edc4ab85bf0d321a842a091810f6e0d643ef83cd015e011c9a38ab111e623bc43d88f50b8e18b42b690f911d2105c46640af848e1f3c3508541230213a41ac87df06b60f340f081ab0b7616c415581f71352103c39d4087810e13b404384eb112229ac20081dd1f360f9c05781d31dca0b343128047079a4cb49a3815782ae33e40a98bf082cb056c0abc15702ca2f0a0adcdff17e2109c6fb40af8092021c275889114d610041f383e51f360774057894701321a6400283cd02b6041c31283230599041e023932c815f041c0438049079a047444889eb122202bc04c80050d32056e3048bf31bf210a470240af9f0a3f3c2e18699251d021e02485190a8202bc1b884ef045e08fc125835b0da60fb437c889107ca021c09f90ff034a076c2de83cd03ce4d1c99680dd8d5203740ad8bc283cf19ec873894e83b70f340ac8005105221ec43c926921cd02be02485bf00921a6405740df8d320122057c4e9015e032612585de815f0dbc0248541230213a408383590da6255c06480af26860fa42dd82aa815f44940d585bb008e23548c082ab07d226a48b0848108fe02bc99640c986b21b4c2a0918109d222c40f080870192079c05080df059a076c2d0d32d072222d20edc3cd1562279c5d2815303b5079e94784d3016a0b3438640c995520aaa024c04901360d5c2d48eef211e205c05480a5042616840f38ab101920f0c418883283cf1ee43df87bb0f5e079c3de4aa1902e019c0348159000a20a43d74941800a25020eed27526850126550804903ba011c00b404986ae01240ee80470da60c04939404983ba011c3698049063b4c64939404986de0f3434d81dd008e084c1b8835b09d20d64369923f224a153c55f8eef1f02036406b80a1013e121409d8fe1268e2b1c13d831d111623bc47988f118ae1a0c024431d808e2b040a783e9063a2b244ba894912c624fc4898ce312a12b2622a8c71159111562b68b30829f11540a7841f15933484637414f9a9a053c67a4ac78da6181436684110c52145c2be8aaf111622fc62b934a958333dc0a78d4e957f0dc42748359157e2b048b0808105620a9c05090989583011c2429272957f19ac33882b0957b18243254abb94d613aa366c6cd053a047a55cc0a104f507760ee8aa1848e27b4550869a956b2ad4002494192822fc255ac3a5268d2ac6558815f029e2f0a558cccb02a62f4a550c247119218146a249ed9dde3e0406b82f691b7098c1f4840d08220a020eec1dd11630d5c389c6d3024a2a4a155c3cd036a0df400241dd83ba08fc389855111a622c44f68aa105561b4a336c60526c50aae109802502260d5c33691f311b611641554aa183ba1c4c2a888b1047e1b4c1ab91f307d22bea4f6c0f106ae1b4c09f8aa915f522c610981dd04961c4c11f88ad099e22c47dd824f91a615441ab866d11b6001412748db82b239ec33148b18aa203c4369813f13da0d3421847138da61c4c56492728f2723bc1c888b08e270fdc3c946eb8df247ca0f0c02503c10aae00282aa896f02c404f834e88ab0e941c7893e80030f340008527036907761b881dd1f750aae2cd88db1c05093e267855111a612dc6ff41dd86e203b41ab83590fbe2a840d5869b02a2115422881dd2302166c1558713079a153c37541dd86ae054473988c5079a0dc40768213049e027c9718eef03ba00140da424f8276168428b41dd86b20d5c0a888c506e203b477784d106fa) (q (ReplayFast.packedGroup 6 0x3e8404283151bda31bc6df846905b627fa0edd29523e6041e12393ab119100de00080df07ca3cf40f583cd006e00543249347082203260ed8106806f037c1f280c9000200dc9d580df03d6054201bc1f30002037c1f28f3d004e415425685510e5600dc1a68f6906de093a0f9c0df0bde18220f5c06d07d21b4a06fc6290002037c0f9869b0cbe199424084bb08fa019c03d89590da608449b78015268e085c0848d1503d64c3c13b856f171a2c1c5098b8f0b8a126213bcb6b160213e4503423f9aaa0f746e441eb80ce190432185fb0d6602dc01981eb0389085e7c0933e8423009c0128113048e1e2413b9022840f064c4af8712824b04944f441f3800201b436980df08a200541f38f3d089e00420f3c3f51be1076e2af8565095e168a0e1c0a10146193a06fc1c3079a000406f8a73275634541ac869b23e600549a381e7128a081c0ed41e78002037c9d581c306b21a6c8f98015268e0f349d5835923e600540848a730cbe076c20292bd1d563abc333904302660abc0bd831f04f6190435941db9e7a03c46f84167928a076a099c0cd02f2072a081c3eb03cd037e06f824706b21a6c61f92771191037e00081f3079a037c0818eb1007210140b38e6b0069040e75886610c0e234c20280c31dde028c09940df81be040a0adc315069d040e00081f31d62133c01a833f0809037e00081f31d62070c46984cf01be0a8c777837101360284824810306b21b4c166893707d5037e1e680c302b6101474c8b15268e092c06f804683e7000494b86d303e6091c7f8855083e707cc34d8025004e00042a8854f021e3cf410886eb169a145c87581ef010a085c0e541f38d36070c31492950c8207ca108c0810276261c0e541f3800200549a38605079a15442a78039021e3fc42fd87230066145c2be821101ba23cc44588bf11de0ad497f41d583aa0c7c4cb41d58c9e255432541c38002075468a810900da1b4c1f384a90386076c2688ed500aa06120e1c00100da1b4c1f38f3d0a92146400081d51a2a08bc08493ab14e601b436983e71e7a12a41e681f3038606d4108d01f1daa072a0e1c0cd02f205c40e189050a2d081e33082a3036907ce54f934704220fd40f0c67b21cd012602489a683b7030c151803483ab000403686d303aa2bec1f38f3d09520f3429081338266133c268866101b2059a099c0c3006a3da409941d5800201b436983e71e7a152c000806d0da60f9c79e80250fe905ce02a820f030505061c8892e810f14745b04037916e4ab41574035806e00d470c84251c2100061ab8000806b10ac2108e2880030004043824722e200d456f81da82670a943314083854219243048e08806b0004043824722e200d40418047047d02f615286c10bf1020e0008087048e075401a90ab0da61a641ac86a1127623dc04186090502074c25784c302ee05cc2e140838002021c123917103aa00d485586d302c623dc4f4893b0c620a5430d823f079a1a840418207048e42ac3699171017a05a40fb85950b6a120417487810cc502f6103814504fa060c09981f3277a02f4174847b13520faa05ec2d7079a1e04639909100562fc2041c2070b6205ac0fb403583aa1a640438001048e45c41e6840502ca020c02380f1006a182415086491c4500d61ac8247028a0da42f181411afa0b5c13e833b273e0b546378dab006a087c11c86e50dce3bb435589690176363c3608bea81070004043824722e21a840b2840503aa169c1ac83cd0f961b4c0f087e9010602f4334408385ae0514304898903a636046938df1010605cc0b4803b18ea35540eb8c88817b059420283cd017a050617b9133242626a40da40bd817a187c1f485ff053617da05ed39f0682098c0b284050b4e0b5c1e681450772191430d83eb09a6073410380930282398415681770f0237bc6398d7f2122354401d80bc84c74e8417841d5810e0004123917103aa098a0e8c60903a1041e2a48b450b36259c70140f181e2041c5b04263810e091c34d8343187e481c17b860522661aba0b1c5270aee0842043c00102c602bc023808716b608fe0f284170da621342bb87d883cb208c5ab856d12b507860f086d282c700040f2816303b508461e183c51531079e84d86d283cb021c000854703b72cbc33441d592a6105c09786d283a70ac418882ac829f40d48308b9882271894438861e820f0fc41fa8b3881e30fcc1fa8b1e810f021c00b8047015e252a06fc5df0df20542057c93b02a1021e1e68001021a45c411f835b010e4d1c057831d175902be0c6859c810f00040869171047e011c34d91f3118a13ba02fc8f3117e23d481c888a809300cc2fd4001809200047778f811ed2027c99280d900be170c05787b506ae08fc123824b0546021c20288ad0806105c384408786ae1ed40438fe1045e037c557848502c902be02480011ed23bbc06c805f0b86028c04f809b015e0dbc27640af86e20d5c1ad8abb0da613ac180911b03ba4ccc2d2405f80023bbc04f805f0f6a0a8c12593251f023da402483571fc21ed411780af01bf00141bc8d5518ea06cc69340af86ae15340438fe1270a02bc557408781e204ea02fc35700023bbc7c080d700be091c17b405f80921a640008eef01424c9495b809b0da60d6c024854123723da4043837109de0dec39c82a3006623142fd90ff0006041c02f8aae810f) (ReplayFast.packedGroup 6 0x6bc22189ed094a0a6c5fa81bf0382366c6948d57039e057c37140498b1a0d12004c005006e000403280092756042468a820b00a202bc0f540098002001484d86d300e6012422c824711620dbc125806506b224d430481030012251431c81e71b1a3994157407b9b5635f416e8c6e80e700047f8835b00ca04fc002909b0da60d641e680730bbe4b3424b83ab0a9a0f9c30f828106ea12bc1a2884280e700141ac8035000a1822032c001213600dc0a580491a2a0dc400080370296001484d86d306b60d6401a86090bbe4b341f286bb11b616c48e8404986de091c1ad830711622d3401fc085013e0f3a01ac1d30e562ae47774009812e00161ab83cd006e00fc0008049000a4eac0848d150416072c0e2904302f60a7c06680af002a4d1c11f40058092000400286d3213602a405380150c9a01ea002c35b007e04fc024803506e201cc1bd83ab0a9a0014004829f1ed20192039c03506e2092c3508049006e00fc00085f70bf60c7c0198073068e4fdc8cd855f010101ce1b885fb006601cc2fb403580420d6c01f813f00920d6401b8001021e0dbc01a840f07561534395800520aa09ac30e8065017a026201ac841009217dc2fd831f006a0004543904906b20dbc777810f20920ac40ad8207134d00d602485f70bf60c7c1b78001021e00841ad803f06b200dc322861d006901961e68662806b04fc1d5854d000a02644f68eef01b2399449b8034800b0f340028e04809300fc00080370c06014402486d30136029c0548c4d211e3bbc20a854d0806030c269909b0bea0054326806480a3042468a820b00a101261ad83cd007e000409f804907ca17cc2f78f3d075615341ba9399079a00549a38af30d9e2bd2024c35b007e04fc0108603079a00dc00080490d420dc41518297036201cc00a904901ba1ce41d5854d06ea291a06ec085039616fc2e081668103000400a93470d420d6c09f8021079a00dc1e781c5169a170439c80dd04f501ce314835b027e008432286471162187403981cb02b2407c04280050242027c1f38945079e157c28c857d0f42222c47a832f043901261ad803f027e180c1e68001021e0eac2a680490bfe0a740408015268e37dc5f88157084e108c4798793050623d2040c8f7080a04ec1f5938b093a4a3c7b984592285012601f8001021e15341d5835b027e0f342f8837500920054824934711723bbc0ab40498be20dbc000810f0042180c1ad8359007e00dc32286470c3a01249a28459016e0fac49b8405052a0b32024c3cd06b604fc087854d07560dd41b78021009222c422884bb13da16d404c80051156380a024c3cd0a9a0eac1ba8842807f0d5c01b80010296041c0008037029602041ac803f0da6075404d8eef109e41547de801500f500fe0008037029602041ad811f08222eac8a5831f136e012419f803e8093008445884510b7612ea01fcbab0822418c2dd89a7009216c436189ed03ce00fc28b414ba11e3f7c2c686d307d246942cc4081806e00040838081006e180c000906302961b4c0ea8fbd1e020054032884d0bea116a0a5c081006e180c000906306b20f34010841117561b340d8837111c2052c47b8537002a4d1c0da8517156215f42d788b911e623d4477893d032106d647b8015268e0f3471e81c7036a0fac23d82ab04ee09ee474856911b109de0ed862d071e2bca0edcb6d0ad22e220dac3e725f206d20a5c405027616bc947897282770f340a540818c0600dc00085ef03aa02041a9858d23490206040810782121514381408180420d6c8319333020e02042d8851681030d6c71e80810276071c058834700fe4adc54941d586b21b4c033881719ba1bd2083c405079a00841f584a908be191c30e85bb0b62145c71e81c71f02052a01bc357006d037e0ce84590ac9025e0e18eef03a901ee036806b079a21a49a3809680cb01ac1e688690fe620dc4369347207100de00081db00f61a6c01b800101be019461f848715110196000869b007200dc03d80df002a4d1c0108027079a0b4c08383e707ca17dc0328e091c42025c2b78b8e80cb043c4488b4d030e019470441e7819a28ca083c02705a600541e68f3d1ce24d1c98782e9020e047c0f38e20820f2d142a48def05b636ba06fc0df0c3e2a241f485f680f71a6c01b83cd000218143038277020e037c00a827b05da0fb44ac83e707ca4c3c335848100f60c441558e21063a440c3ab8e5d002215bc2af857d09990c762b78b8c86230a8c68a8eee85db1a6c13d8001020e00dc06f80151e7a19ac4d5801085d337cc6d982db87ea085a13dc0010d36041c01b80df002a09dc3038605079a09ec1f28405021e3fc43358b4d0546061c155806580ca2e4c31a8b9480cb48840328f970ead0aae6fd8e01084e2fd213dc0151e7a49ba06fc025004e23dc8f9862108b2037a083c605020d037e16680a10162021406f4277a68e011c47b861f07ce116479e8b12849f17142f390310ba5085e5b58827160108465b28b62840f091c29b41f3a13e45620f5c1cb019a021417680a10c95037e1e7830726e2071a01bc00101be07ac01b80c90da60f9410381f30cca11f20f9c3e5114a11f201bc001006e076e36980c9908a4a5a01bc00101be07ac01383e51e7a00dc0ed8027256230fc00a9347004e4ac41f284ad079a00e40788deb1b56032420890eb0ca2)))) (q (q (ReplayFast.packedGroup 6 0xd5413b41dd84ee0d7400a83c5086215e40ee84fc86f3151c1bc446787861d4a13bc3a308ce09dc23385790dad119e1cd8001152a128222ec39b0722288a215d27f083e1cd2211c5c50eaa1d6c8d59034836302c418c81b083bb151c0ee90b087d318a49cc437f880e17fa1adc0d909a506ee2a081ba826f009409b4353a10e25fa155c2ab1f110d1611b846a859b31141a241ab81d611e2028c62f1b2d005602892010356002c16685df002a249402881ab02ca002c1e041ab82ca005402881ab01ae1104215434d924a0472108c92509d506ae00a805101ae05941e040d7a402180c1a6826d25060ab406b815a80a300540b2805103560ec421541ab87d201449c08a9c82fb0e6c952405180a2177a0abc39b24c5040e1cd842280a30594028842100a200540b28311092e3782028c16508fe119c0288b151d320fa4081801502ca00e424b840f0bba1a3430687950d4a0d74252817d06b606ac317815682fb423410586f905da16442b285b10b1e06fc3a7837f02fd01461f480390d3600541f4803921362c5474c816500a2103c34686f90f2a187c14086a50c5212bc1a281aa820705941a9801509220e540818311092e1082081c35d162a3a6423f8497081e1a343c787950f1a1db43528e5d042215f4176872902fa040a176c6f90abd084617685750422397a176c68d0f1a39743ca86a50ed211745d982ec892f151409a890d07fd124601c83e887830f04753439587362ab21a9c3e900720e541a9447f912611a62ba8cd288cf2a741f441ab83560ce4394417d8ad215d44fd88e302ae2cb40be8af688bb2c8c59f924516750d6e1cd835a88ab163c22b855e87d305941f4842f89fa15e466943e988aa1a6c1f481650a8e10bc1ca8379086110be1f4842f0029116e1cd8529148a15e448d445582ca40ba221c39b24a50b761cd82dc88830e8c3ee443187361c9a217d09b085724942ef442989d613bc38e854e83a741ec0e9442393ae293c0838a4c884314cc44940518bbe1514028932a882f0e6c296440f8cfe19f441243e982ca0f121f3c53304210f161cd8a64830304d42a28180878315d427943b99d4e147c74f439586ba00521c9c6990c190e3e98f914709610de69a784ed09d60f9c22e437587f613aa1b8c60d0bb90d660c293c302f50d363018c48867f494c1ce826283a7424c2a080e7026e0442099c177026506ae39491a102ad00560b281ab002a445450f8251067d00560e981ab02ca177c74c8b15002a4a2c1b3433f8ae2051a18ec2dd1d5614e444c41d383a605945a341d38356005419f81ab02ca426c4c2911504a20c742ef8b15203a0d640e9431d869a0c721b7c19916990d6e53c856b149d0d6684d85df069a40741a9ce99162a292c05a86f90d7d0d360ce80df0c661b1219fc03903550c7e8b491a112dd0b7629c931a835705948f58047203a31742ef82dd07fa06ac0b2831d0353114c814804f050212bc05981a882570b1c09540bb8eee02ea16ec2dd165d0c461cd8a3485bb05948f580470bbe0fec0d582dd0a32059462e901d063e1aec27680ed06210c7e28c80b500060b1474680ed09d90c46819836721fe0b140ec8457038639d424f42dd82ca47ac0b28c5d203a0c420d5c5dd02ca06ac30191ea835717740d5860702ca26120d5c165008e06ac16e813b06390b7659781ab82ca011c2ef909b200e0fec364867b063e1a6c188851909da130407682dd005208b43108629056e06ac50f431f8d76074c05a822d000504ee229813b20510c76915856905110c4680b878d1cba1e543528a2b056e0706317833920d105961aa81650002345443f4165838242a41aa85df0dbe0c4449c8164862300048c3416586aa070485485df0dbe011c6bc861f0c52059476442ef9efe072a0e0c35703810bb64f88af925b107062ef83550382011a174d09b008d01c6745807085bb14a454d42db87464c42169c2c502550b4637986ca859b01ac033809b014e0bba155c0011f310a7e2b8856f13f10a6e1c68aee852b0004383402b982e00ac642427b800218349a042778722267a135c26b12c615ac4a8426b8af21152131c8fd0881092e1c98394848f196c2b68577137900260048b4c847f1b54240421d92ee15cc5c84207a39e3f5c0e341eb8972237a0f3cb4b08122d9a0eac22b16f5074e52580b50d7507461628262839f05ac06141c1a1361b4c1f38150836b197c47b41b1824618820c8c0210806064a0b3c1250051057e8e78c150ac10566310806b10fa00a2000c3550001055e58c85690aea2caa0a9c3a510ed052e762808e827f17142f4413b8502070c25185fc824312bc140411f889e003a087c3f52205041e31792d88207084496c89f3266a281206ec657017b12cc2db40998132395a057c62911ed02661598030812f49d49a74081a4b218d478387a480e73c6427540658bfa02840e182d080bf2c942ba8b4a80a3409c7c3861e807f15f47fd40379a122f342118d0c806b0c8c4754001806e1a640004009807e0c1a000c357000100161eb83d917a234fc2118d3c8003000401b80350da6423404d8009002a001477788170c920f349a382a10f8633fc0a98bf4806b009c00280090c92000400a83cd006e169c9a382a103a20ed41258a73259a00d402882d300be36cc10b91b70a6a052c2a68e0680a3092c6c1837114e6) (ReplayFast.packedGroup 6 0x77c1a1829705e200042e68aab229206d450440af81ba077c34d85cd00022aac1a182911bc20be405782f085f30d7c1b0835d05f219ac3c440af9a860efc5048129015e3b2217cc001052e0a8c6a1836105f10a460ef80dd000212441d8817d0a721a6c30283431056405c2e2867d0f2a1da426382f71f020a9c12c82910bd20cf4314853f91ee2822263c001076208bc982833d0b522822248cacd20f60fdc302881f1411077e35e81df01ba0004755817d04ef15c466941df81ba00040ee823d052e0a8c13b835d1a860d840ef82f9822e16dc1ac427783ba08bc0be849119a5077e09a8543030606342d540dd8d3a16b42d185cd01ba131c13b80dd000228fc34e85ad0b4612540ef8325202e4bd43ca833d0d4a0be410241df8002224c811822f1231037634e8699000209dc51f85a30d3a16b480b87950d4a1e3c1d8807f0b9a182424a826d01ba0cf49cc86290c8e191432b861d0966077c29f469d84ee168c2d68001076205f434e86cf8ade224a34ec54f06021a6c1a19023047a1ba22d6c2770002334c000827707e628fc2d68605013a20aa2d6c00104ee0fcc51f85cd0c12125413684b90cf60a0c10c83e9067909de34e85a30b9a1aec36f84c70b9a1a742d186bb0322000418886df0d9e01fc304826d202e1b343c7864f0eb21b9481187cf04ee16b411f46e5800208bc371cd8b06791b7e35d869b0cd61e6a367c2a50546408a366c0b1079204c410383848d7701fc9c0810b17ca40dc98c820305de0d0c02e90b5052e03f4364812d1ff20e1234ec5a300021aec302826d0d9a4e0418890170f1e1d640fa825b21a2174c1a086610679174e13687590002174c11782a700aa198412d90d10679174e2eb825b87ea0fcc91641f580024e0418890170f2a1a9405883c902624a3c1c283bf0d3a07d4103815f1b8e05dc12d82a7064a1ca432e84b902ae48b212dc311202e1e3472e878f0eb208bc1758d8b0ba6096c46346cd8d761b2e302869a8d8709b41ae86c117ca042c276817102f20e147568a091d764a7c49880ca8d83042c098869d0709082608582088d77173430486990d761af600083948d77168c2e686090d32042c35486af80020b74207833d23821aae1f6929e8d53197c30f91f109dd198684d861b2731168e00085a3147e1984302826d092a10bc80b878f0f2a1e343528e5d01ba1a86350833c81bb18b406e46a18cf64e6431483390d2519862e686090d3200042d1865b89fa15cc0be45a3800217342d185510cab0644029858a8c9f4e6432386450daa02dc3a7807d01c115662ac8a088b47168c302826d0b7a1a6c2a383010bfa01ac03680a701523ee48b545fd8a8e0c042fe464d816a0c848b545fd86be228a2dec0010886151c00085cd06ba025c21845a38b9a182434c85a30b9a1824000840f05ba0e6c32685bd04ca192c0fc91c107da29c457184288b7b0d0c2de85fd054d17c6275817709dd16f6000822f05464c140fc85a90be216f2326d08f1006159c3ff464b86c200a4318c3f711ee114449145fd86be20240bb93190be70d8401445f18cbe3fd22dec23d01fa1c74096817b070a16de2378fd68b5327a41fb845105d6120a2d1c5cd0c12000481745a187362a0c2b78a5e8607103c298868d0f1e1e543ac86a507362dc42d09035220615bc11783ed06062a0a2d0ca5f14b640d444391028b3b103c298868d149216742ba8a45149a13642e287968b3b15c45214599a11e4e8c05b458b87361bba2b1c39b0a11154600083c48a630e6c298422989761144036807f20461b4c114444da6f618ec94a824705921134359453787ee114423e4205a136000425d844d0a96081429b454b80fe3afc81b453f8602422481b81050dd203f4162c2c5089514de30e874f058242d20b1c48102c612120efc48503be072a100c2010b22186a06fc0df02490486090861e8a6b01fc06d844b204640dc0e382c1058a46540758351260e1202296c7c101f9149e0bb8179206d091e1a382468a4349449788a568a3f4db416644e586021ba205ec62d2056229c05e87a489a3405c3ca86a50ed21e3c3ac867b0b8a440c93f862f083e179a1a3c19901fe071213bc347018a466c25d424791ee188416580288403114c81482010c360a02100c453032e158a0b1c45108050506229934e801b0e44006820102c6000443f8b5b001a05020b1c391001a0e6c26840438dde0e74123400d84ee17340b180470a3e139484784a3201201040d1800d0085147e1ab898489cb00049158aff000248ac023816304ee405422e84a30a3e405c3c7839109ca2752142c2851bbd142e493857714bd058e13b804708a6058c9a7855f0a3215f42f28e5e82c7058c00086d70aee0b6a0b1c04704ee48ac2b78147202a117428f81630a0d13963ac8577122a2eec272825c8a0f1794764446b813240a438d862908d50cc6229812f066215947fe81ef0a0e120403e86fd0246162a283c6650b161312269c9d90ad2276a268c9150ada2892020c0411d3512c626290008953114c87f80230225128e229804e840308042b985671265127e53c856914bd1276091815889330e4497044979f360952248c67b07e614e4873447f87362d42235c7ad2375077623583c50862077466984430a8e09dc00a847986ba025a0eec1dd088615c42bc80010746240a0eec1dd08d7)) (q (ReplayFast.packedGroup 6 0x4efc15487990679046e0158037036a05f441580b91d861e3c3ac85c52196334c2a787950d4a0ec44418301083238bc204811b092a0d0c0a684e5047a408a0a6c21303fe35c208dc4bd206a38fc32e822f064a39ac15840b9873614f2015c0370b9a00ac05c8441023604d40a6854502ee3a9c29983f51c3e100c208851282ef1c4413785aa829b02e48c7811b270e463c220835f0ae229a403a411b82361a6405c8441005600dc74f867f231e14942c1868d1cbe1e3c3148759029a3a9c06e853f22f643441f6929f06ba17dc24380531d16166c457414d8cfe1a343c68745213a3d0a08dc0b91d3e19fc220802b006e1a6c294868d0f1e1c7c08d814d1d4e4ca41fa84d922f6139c2bb90e7045e0dac29a88f8829b151c09fc30124da09bc404411b8a5219fc03a857502363a9c117938103b904b62b88074817300ac01b85cd04da02e40968aab0e2104b601b802b04da02e41a182a9045e4efc34c82dd202e1e3c3ac86e2817300ac13680370172452c6a1835d0bf20c8450480a507a102e6015826d006e173434d80b9270204b42fd8e8b1e02257a096c02b0d3602e48469381062209b401b85f90bf612b40fa90170e9e174c3c740b98d3600ac2e680b90caa02e401b8547060231a205cc5bd0aa1012e136836117ca042c02586c30559012e39b80fc805702e434c85cd005604b4220814d00963aac09f83c0825b02e434c80b9005604d42a28173006e17340258eab041642340b692350b2a02dc13480d50a26350c1178407204e3c047ca868f0c4e257c0cf867d049e0f9c0a9404b817200ac3ba81d30b1500ae05c8699081e02e4096802b1d3e064c9c085291d4e1a341fa804a805702e4096908d041606bc0a2803705ae09f49c0831103ee01fc81b81c701fe405c3c787950eb21da43528177045e408c06a81a50056149c63c81a70df21e2411f84c305020654252402b84fa42340d781451c3e00ac0d382990df21b3411f41f7817204b49c081d78622096c80b878f0eb2440c0cfc0af0aea20d20c8c26906760aba096c40f017200dc0968e9f0a5206440c984092432067c2bb8ea6833f151c180831683270e6c1d18994832307740b0c22f02a504b620780b9028a00dc16b85cd04fa04b4232816100ce01b40c881930902151c1f684b30ffa14a4642868d017610e20b0c12d081e058418890170f1e1e543ac87690d4a05dc0cf81a58b9e0fd441a842b2619067e8e0858b03520cf20bbc17707ea175a0bbd03510690386264807d068203820b0c5fd017104b62a881dd045e103c05c854709d60fb42eb875d0f2a116c34640b9817204b47558161271104fe29a844b025204fa0b0c12d0172173434d8343155605840bad0b502d609a418c8d4282d70d741a19023047a42d416a83610a7e19943c44161817204b475586bc827f350c1af88ce825b02e483d856281ab09a41f140b98b9a103c05c801f00d6007406a8be5155614c409f868d0f1242d43ca85a109660c9481040d581aa02e42e68aaa81ab02e440f8442817302e49c4812d0172463c74f8525081e1a343c68e5d253e03741f680d5238245ea096c0b9231e3a7c292840f0d1a0cfc3c68e5d01aa45ec21f85730c6a145206ac43f1e5218a41df81d911ee00a4096889c8173103c01b80b90a6203540b0834302d6408c1178175260a0cf20bac343216a01fc29886a30582081c2a4933c82d702e429880370b9a1524202825b1c3d058606a80b9060604fe1cd859c81ab158c05cc0b90d5e02e434d83430412042c01b80d5206e42d410182c1098a227a06ac0b90d36082408585cd01aa13bc75e8f9b24f2127206ac5cd01aa0d740b040d5881e0b74346878d1cba1e543b48343006e1734154825904ca13bc93c86f90c3e18a409f80d50d21058611e84ef24f21be418382eb0c49054e346878f0eb240d408d80ae817300dc16e869b0686405c3c7875901720cf46c590d1045e0fb42f882b081e70e6c53840b988861a6c1a18037017240242298ffd094606940cf880b1f56227a05cc4430d360d0c01b80b90552099432540b98b360b7480b878d1cba1e3c3ac84430d360d0c2078037045e08f42d4871d09de0fb42ea85c501aa37941eb8694815f0e6c52640618aea01d201bc061006e1734749403786aa018444180610882173401b938907aa182c2088a08806f01849c4814500c2110405780dd1d3e463c16e81530cfe1a342c18e5f0f1e1e84314876d077e0c3429f917b0b8e22347f9863707da13bc275816b02ea05dc1c2835f141209c40b0878507d6137c224881b06ba0dcc02980f30b36075c01b81f71b6e02e405b41538b9a05367d28a0881bb01d42b8918e815f1734030860a80e728f41ce850880c302bc34c85cd0c1202bc06e800101f20ec424a8073029a19ec14888930a664ca480b833d0f2a4054352815300c2152c10282c109861872148c3b103bf15041808a08829b000406e80af01f20ec4117823d0cf643d444985412126139474b4073800203e41d885cd19a612e41f9814d03ba15d41418893067a22842a0811d00e60d747cd92790df2143c3f183230b261b420a6c00119a60fcc25c85cd045e08f42eb875d0eb21e543bd86570c52405c2ba89c30a32224c19e8a810d3e187a07cc26d0a8a350c1ae859f01f20532057c001052202bc0dac6cf02f902be1ae869b015e) (q (ReplayFast.packedGroup 6 0x67e0cf80f920f5067e033854700021fbc035908d03ba36b44f08c590a521ff2079c03b0002012407981338ade1fea079c03b211e2f9407940498736200a01dc355007604cc024819f03bf13f42bc857719a6077c449419f807628fc1cd803b074a012427e856d112e15e4669819f026507fe84985411fbe22f450441e18eb209748a88bba809304cc01d802b07360e944428049112607841d2839b0aea15a46698897202a4b7c7ef833d0a1a10ec15a918483c3224c1cd83a5082e15d42b48cd3112e0e941cd819f84260f0c28381ff06790126015839b00760e944428133033e424c08e810507da012419e81bb21a2225c3ab918b1cba3c542868fff0aaa2eca024c5411412009c180804904cd067e01d8a3f07360e9401d88950cfe04cc346878d1cba067c0f0839b074a225c44a87e704270d7444741e1807600ac0f0833d231614340ffcb9f03ef1a6424a41e1a016141c1e1850c833f00ec669839b074a225433f868d0f2a1a943c787590056221444185eb07e620ac0b0835d0cda1f4424a4133807605f4099819e82e7037c5044133807605f41cd83a50266159c44b4133807605f4367803b02fa09dc015839b074a0c741cd83a5110a075c80b850d0f1e0f0c38a87a10a0e15f419e8561030e3ffa06ec26d0c0a17e201dc35500560374099803b0eea17340268ea707360e8c2b4898e826703748c785cd005600ec026938701bb1734015803b009a037409987750b1504ce06e85cd005600ec026856281bb00ec2e6802b01ba043e1af81350a8a03e40b9820b0d3205b430492350b2a095405b82691a860d7479982a881bb00ec06e85cd005601346f0802b0736148480b878d1cba1e3c38a867b03ae278c1e18bb30a0e15f40fc85612652061c7ff89d881bb00ac2e6803b009a043c3ba80dc821f0e6c2e6802b00762ab4026c04d06be29a2026ceab0556077201dc3550266013401d8e9f07723a9c33f868d0f1e1d640f0810f03250786015867f07360e8c34687950d4a1e3c3ac867f1d4e173499483f50ad215dc8bd85d7101a08c422980df20524a541c08629133212cc32b41a5873620d44ec8107261900ee099804d005600ec0f083110736103c346878d0e8a1e5435287690f1e1d642e681a507ea434c2b485770bae440c0fc8a750d8e114c28383c325de28ea0d2c40f106a294c4d29103206a491452a83ed034a1e440fc41e1807604cc026826d0d3200ac18890170f2a1a940f0839b0f1e1c7c3ac90d30aee07e49cc862903ee142c96c890883ef082c1cd802b062207841fa90d30ba207e433b84e7273203d431481f709a64b6424f41f788a61f6c0fac35f022507861cd930d13b24b640e7c6290c5a4e640fc403b8266013401d802b0622103c346878d1cba1e3c2b1839b039e075c29041cf87361d645b8910307ea294c0e78a5683af402c8c541cf873608ac4f1403b8a920c4413e826d0d3618146d093bf0622405c3c787590a9200ac1b98563231644946dc82211da61bb4373839b03f2278c15a8d8b21a200ec11c41618d1a1e3c3ac91c1177607e2099c04d0bfa04cc026805301e504ce026802b0266073c0b04071889a01c494a41618d320b7474f867f0d1a1e3c3ac810b074605840eb876f0bad075e33f8699231e1aac8e0917b0ace18ec814880c839f0134099815702c30e6c34c82dd081e1aac346878f0e2a1d648e0910303f229fc2b38a752016402401893751475055e08593190c0a31a20a9c59b1a8e3622099d3810d3501361aa804c815f18149df404d815e0f14057831104b6075c026822f03c103760ab839b27050136057825b0622173420283c10056037480b878f0f2a1d6439990d1073607e4136804d055a18141ae8132809b09b402680cd00aa10dc366861b06fd04ce136820b055a0a9c25b8f33070a12dc9cc83cb039617bc06281ce81bb0d541ca40af86aa02bc01585cd01a207742a3849709d50346105810b13460cd2057c35501a20b7406e840f02c2037420782dd00560774085868d0ede02ba06ec02b0b9a3e2401581dd01ba042c302826d055a04cc27640af8f1e1d6488185d7015e15c4508823714fd034601585cd02a6110c0fa80dd04da0d8436081f7054e4a7c7cd8eaf021610041bd835d209617fc176815b062a12bc068835283eb00ac2e68f8882a700ac2e6840f0c120b742218153045e037408581f503ef04cc75441f5855a0ac4134834f1cee4d9a0e9c7890cca23da0dac4af0ce500ae1aa802a829b45242fd40bb851e02ea060c5050173096498b409d9e9e016c06c8484806f04d4288932b1fba103420e402b806e00ac44183b10172069c0a680b9005620ac34c84950182224c29983f50139030633e811d07da18bc268910301821d5c212876305bd053605c802b0762220c01b814d034f09b4388414d805605f4367802b105605f429c8ec30f1e1d642f58cd30f2a1a9433e85c50762220c0d3807f036a12541a19023045e4c140a685d4836b12f481a8b690cb9069e015865a833f15cc27e411b84ca08f415440b9805600dc44180b904da046c395414d867a0fb42d4852c823700ac01b8a3f110602e4136814d092a08bc80b867b0f2a1e3498286a51cba1a8205cc0b90d3200ac51f882b0b8a1254761878f0f2a1d643b486a50856440a05cc02b110600dc05c811b04da1a6c0a6c8830686) (ReplayFast.packedGroup 6 0x15d45288577017a24a40e681f8826300ac01d801101be03c41fa826d01f204c42bb81cf16fa017c5bd825b12b9073e2ba83f509b214740ba877b0f4a1a140e7821716222c3c31683392055085e4b5890b078601fc349824f1d99073e4b58b40826300ac01d801101be03c4136801101f200ec01585770262017c4ae81cd8c9e01fc36641318aea004407c826d273218a41fa802b09b214740ba87a50d0a1a4c1df838502620f0c3278afc82eb1d6438f85d706d6139a078c26d01f217345b68b01130205d41f680f101f22d2c342898104da02f45b5864f016204c41c2827702be07920bacb4b0d0a05d45b5818f831e40aa0bacb4b0d0a212416b8611273218a413c8693097212fc25a87a50f522c7c3ac87150d4a193c2e888dd0cb207342e4832700c5037e008869901bd05ae2e28edc81bf0044000802b01be2a5c4f28a41078605ac548862f0d0603720b5c00101f209b45378685039e037206fc02b0022173401d81450002037c0b58175042e08e63ba8001021e079210bc5a7042e2c2c1378b02842f3cbc10b8a0b16f20f0c31780dc842f13641fa851d1dba15d42e28217142d05d612e8b9b2552171434182bb09c63b720b5cb6716da281c58083c30cdd037e0158011007603e4136816b02ea037c5818a0b065e08dc979929107d22dea06fc02b0076004407c817504da05ac2d381450472037c1fa851d0aea15dc10b8912847327dc1fa832f046e44dc2ba85690c5218b457e8b0520522c3a06fc02b0076004426c86850b4e051400085cd07ea14744b585750ad2085c5078a1913fe114c06f832307024d1436a42178d0a136411b8bbb0eae1d7c3b08e5d0e861c9438284e707860cbc34a83df05ca1624370417584da05ac2e6800116fa4aa434285750aee076c3858b4312ee2e74092845307020c8c9a884c90b3105ae5b68b4b140e2c044c08685046e4bcc5b583e901bb1d3496c40118d3600ac01d80dd02d60042057c34302e9004634d80dd042602bc01d8001005649bc00b80110ade433c0eb8a85171a284c583857d07ea1a0c5dd83c30d4d02be015803b0d36037409a80af02d70d0c1af926f002e05ac85a8269057e0b0415e8d42842709b43028710815f00045308a07046e02bc5b38683206a1d5c93780170022397486681d70afa260434a40af84da1814057835d0bf22dac5808981042e18a44e240dd84260fd401d869b0426173401580f104722d2c1478343007600ac1368605192a015406e86410c8617ec05b801700223a2c9a8423980562d2c015800114c2281c11b8b5d002e00440eb8b0104561e943ac8715206a23745b380af042d084e015803b0d3608e412c85cd0a922d141a182910b9a49bc00b856f0dbe084a148c14504fa178c1368605192a015406e86410c8617ec05b8f0102620f246ce8dcf1a0e0e1417e8faf239e34aa12ccb5d16960d0c2e68259051f2d9c2048b450a9249bc00b807f0dbe093c717425984da181405782a916d608bc83080dd0eae18a449042398d360a3c000802b047202bc2b78a85171a2dd412c8a12815f09b405742398ade2a145ba8a13171e08dc11c428f80761a6c000802b140e298411b802b051e2d745a580170022075c580822b0f4a1d64830903516d601c45b3428f805649ba13bc95f08a22822138c32f25a909be46082678ed21d6c3d4877d038109960ea892c84bb0fd45b6425b80fe0a0c25990ba808b0dac022425989b21a2411b8f0e849f3a2c1bb848284731a1438542319e22440a110d2352656409c0904213971a15245a28b751c3e102498f8e2e83df023c0ead2d7015906d614f89fd1405056e0e1815a833f009c504403b807617f4015803b270217342a3847904d5046e72687d7172100ee01d802b023625320c8c6310e39046e08d803b00a505e615a88dc82e33ff481480312012202c0f7801a829f2c942048b3c823700ec015927280972a14537822b148100ee01d804b0103042c81b820300fe4c6435d869b068642d408d86c90dd2149c0c8835305aa131485f404b807605c411e810b09de173493c86f9045e0824755802b00961a6c1a18081029e157c231414fa65e06d47b8408189de0fb401585cd0d52053c3ab8e5d08c6173493c82ed06ba15f42668213010207520b8c03b02163aac01585cd033e166c4b3804b0d360d0c178817101aa0ac47548179038a08841a189dc8443473c4c6417186860bc40858eab0d5205c472282bf0cd613bc32f838f154505c608584ed22921b041538ff902e1012e75586cb0095067e01d820902163aac2e684ed09de3af493c8f9b06ba088411880d502be067c34d834305e20bb437c91490036187a118c4ef1f3649e4304834305e21aa41768eb905a908869d6869a842715c459e419f82e20ab201dc10b033e00ea0eac1d5161d0786085819fa63228220b8c1710709058681490091ffa18f431f819710161bf2079cffd08a6048201dc02b0076284c2b889fe807700ac231800102163aac27783ed06ba00ec0f08bbb0f4a1d5c78a80f3160e2dd49b983c30d0a061c802869481e715c4592822b15f900ee542857114a100ae1aa803b0056220a01dc02b007600041d8402b807600ac1aa844080571734015803b003e000412a80f3033e1fec29987fb0fde173400f825500ce01ac84681dd1b5a426c4f08c590a8a1ff433f83f502c1))))) (q (q (q (ReplayFast.packedGroup 6 0x10a20d3c60318d106463038f6d190617ca0bbc82110a20ff4962819109dd058e30181a6827f0e6c92e404d802212340268a588247180c9b78c6882432a2c4b68b6107323aac47740bf8c0602fa06bc60301ae09b42fd8361121d0446329869a80e30094504401186aa0042025c6490542379a015c4590242147a008c01100562ea401580710022012c12c813f02224e0434c8a6107ea2a5c99c80610b9a01fc091877b0eb2175c868822f0a6a07e2091c6590cba18b4259816303f10446088802b0022096402580711252266c2e6860f152e07d4548857914a2048c2bb8a60827f00ac00880711336279411985cd04ae012c19486990696096a038c04b0d32012c12c813f002200ac9c0935300c200ac0088259027e1734025807127024d4c8e6856924aa1dd40ff91c922f61a1426c85c707c219e209fc04b0d3200ac00891e90b9a4734307813f02c315dc9a9413f872e012c12c8011027e054e2bc8074827f0044015812320f6273c13791c88247151c0bb813e82231a640254071846a173412b834b05a2096a025c35d02c200440a9918f04b200ac0258eab0221012e015815300220584038918f0d3609642e6804b0f4a1d642b88a510222042c091828500b906c63d68f2882c300ac8bf815384b20a1c0d8835d002200ac0b091c91d56054a0b0c02b002245ec8c7839702c21e943ac934d0d5643420d8c35d050e0044038869b04b200ac0eb8eab24de01fc101897d0362081a101cd4306be0d8413b889b0df24a520ebc2870022463c34d8259005647243428397136a05841e187a50e2a0ebc46e818705664dec4e785c50f0a136426e89c11392042c75e8a2e824701fc0858209039601741019111024607643f84071802209640158071133627948c7917f051615c42b38a5103ae29ea145c1111d56042c02587a50eb21dbc850407186ba004412c918f050e00ac11a807122f615bc14591c91d564d4a145cd8b0eae39741cb8161845626d2038c011005601c40a9c397269901c634d801104b2463c143802b046a173412b8eab0ae201d4038860b02c2054a143c02b0022463c2b991e8850b13ec8bd426988ce237212ec9cb0ae6241a12dc60f1af509660088882842f18b48634213842626fc2b489c68427159c2b789bc811b0a0c0468f7483ff01fc29a938f218507d6341862f08461df432c828b050902e61af85aa80770efc05c4011800200441d8803a83d30d742864139827207a428b41cf81ce4c620b3cb910ace2e220afcb910ae22d0a09ec41108a20fdc1f540e38ef61e940e040958b8a4ba44738f74807700ac00080110076025409880e30d320044000802b0d6204f40ba862d00560004008817502be171c7ef843b2306185209ec02b0002004409e815f8ad246c209ed01508d1038e01d86990056000400880e30056000400886b1012a09b40af817500560004008813102e6434c3ab85691cba46c4342813d2055057e1ae815e827b0efc09e415f805600040088095026200ec2ba856919a615dc8d88453205213f419181f50c8a18742a540958056000400880950076150450481ff060246c42b58cd2812b0d7404a40e382e6038c015800100221ac40b381cc812b00ac000801102e600ec04a81cd039e1a64071c02b000200440ba81cd02e61ac4324815f0056000400886b1039a18d40b9803b0b9a084c66993a30c12106c07142138c6a171487c41cf8022000401581670d321ac20b3c011000200ac0b3815fa36216140af41678022000431785c502ce43e466941679ffa15f40afc409050d025634c802b0002004404a81750b8e05cc34286b10c5a43e4669815f2362161426e8c910d21057e0088001005605d4358826d02e61a1409e83bf017904f61b08385238e4fd42b0409586be00041b08095236215b42b584fd19a628240b383f701bf11444af409584da0254058859102be20742b0409584da04f41c2897d07a23fe430d86390c9900ee01580110076000406f403b86ba00ac00080110076073404a869a82e729bc1cc88e4812b0004008802b074e15c466981cf0ae613f42b391b102e605d431a86830a1a0f0c83491630f4a025438a937282e70cc40b941cf8022000401583a70ae613f42b88cd30a9e0d7c27241cd91e20e64548403b8076084c34d403b807600ac000801101bd05d68e181f88077004401d854f0c0a0d7c13684eb06c24854014416b91160e644f24131a2ea236201dc001002200ac01d80df81be0e6408dca85022315bc53040df91da15bc46c403b80020044015854f0a760d7c27683610222139434f8cd308c6133c08d8e371c5a11b463f40118076004401580de81e31514877932a81bf423c84680d590b615b43ec403b802200ac4308567210900461ae8010806f082c03f84bb1b8e15740e3401180221a6406f80f1006e00ac008803b00020fd406a87750ad2076c5c2816b160903562ba83f502ea15a409880d482eb2df45818b7902d708c499a413187ea1364342851d026207340ba816b0eca230458541cd84de2a420b5c17512d63b743d285c5170a2e641e185e50d2504c60b58b9a81ab2cf402f826f168500de00885cd0c1200ec0158b6716da2c041e186830c5e09bc7f48279169608bc259854501aa2624049803681e3004434c802b0076004406f80f104da03e40008131152e290453783c30d0a) (ReplayFast.packedGroup 6 0x10c05f86290c5a40a48bd40bf8f2a1a9496c402d809a1a64016800501e6013400c8161034a0c4480b87950d4a02fc0a98575020503ce002804d003200b40b081a50622405c0918153037a03cc0ed81f90f2a1da42079113263a29b49228a8e83b70e6c00241bd8ad20c4480b878d1cba1e54352839b14f2070453a41a5837a03420b0c02d00320014026816103ba09041e281638a8e0dd44514161805a0064002804d0246035c0a98311202e1e5435285770b1604ec025815b8736142a025c31f07ae012a0a9c311202e1e5435281a481af151c99d402d800a00443cf80d7000a054c00887ab14b2136401d879d04da0d743d5867f0a521a343ca86a513be00b41cd81f9173e28e2016c02d273100ee33f85290d1a1e343a287950ed210248d0862f0a0600ec2f6415380324e0402640d7802200143d180d70af213fa06bc011000a1e8c06b811f8aee296206bc0190bfa0132025c65925ea18bc4b74019800a004424680190072001424a80051106004424680d702c620ac0258cd30c5e19ec02682190a660d34449404b800a012c80b878d1cba1e5435281c081af00640028011091a00e400280d719a628fc80b87950d4a1254008848d110601446cb83371055035e00c80050022123401c8005092a00442468a3f202e1e3472e87950d4a220c09181c1105500662178005009a07dc02580050022123402684fd0cf6220c0ef856d0aee04fc44983fd039e00649d1833d082a047c415860317bd012e0028011091a146499d8420800b054c06b804d000a220c3ba8eab271a15a49a9400582a6035c0268161000a034403a857526a5001606b804d02c2056c0a980390416012c0ed84c3099214040de935326aa12cc2b4938d03d245ec342834b114e212c2f08ec7013a39a400241e9840240a20edc04d02c2035c0ad8153037a4d4c2b4938d117628220dec10b07fa13c2025c60d037a4d4c30682d1069615a49c6804b08a63cea0b0c0d71105054e0ad80d72436058412f815302e3480442585e082c3035c026815b24361a640a9921b0c1a06f40b0415b81ae046600884f681af046406b816302e2056a0c0c1370301056e026811901ae056c1af85450eea04dc0be8181041645cc06692350b2a032e06581c6830316ac09a8545022e0604014851307ca177c15185da82fb0d7c2d5854502fa4c548b9820b022d05f6014936f07f20a8c2ef415b809a046406b815b19a605ae1a685750261056e35881cd0c5e1a0c0b580dd026215dc27e856923624b7c80a93850a1a05d40c382b51b0d03762a0933a81af05c408c80d703d205f402680dd02b6082c5be8b6d173610240ed81f10aea2d0a0f8c15f01e619241508d6907ba0f646eb8dfb096e0d74799415b96da15dc4bb40dd82b6285c5bc8b670d0a15d42b48b3d170a03cc15080dd03ab0f0c1ae8b0a82b7056c5058f2f0c5e03741e1835d1605056e0f881d50cd2082c3428409236e056c0f9d03f2352157a0eac1f103aa082c0af86850812056e197862f01ba0f646b4815b1a7d07560f2813b05424b640ea890a83e3281c28e840903fe07c42ba89fe83e307c4105815f01e607ca0ffca0f1e4611843a0915283e718bc2048649143235a405683d903e507c65038577122507a60be817302d61ac409881cd0c5e15341d5840908d2057c718815b065e374a0afd1a91a3a057a0bec04d0d32046405f804d023205f40f0c547042105f60b986b102d60734342862f01ba0f0c0f44119809a004408c8a8b002247541af85ab04710466026811900222d8434c801116ee28545cb80110d0a15d42b48b39170605f406e8111802204420bec6290c5a40a45ca4119809a04640088a8b270247520b8c699009904660088119029725b42bb8b60823300440268a8b12da47542fe8579167103de2a680f7075604640a5415790be1a4a0a5c2a10c92330208fc68d0f2a1a940a5411186ba45b2026c04d231e0044026811f14fa04443f2815702fa02e401c856282af044408f804d0fca004453e860705ba075c48b936902ae152471784090d59055e08f8011009a29f408881710fc903061cd915a809b0134060811f110602e49c34071874625e2026c04d0d3600e408f80710886181c7b6886a809b030408f856f0099030608f85390d36055c0f081d70cf61a343ca878d0ed239743a28e9f03263ca42048583077e03040f841e182ae047c00881918746264a0abc69b023e055c01c85630d36055c08f81718c0e00e40de844282af047c00881570ade29620abc69b02e2047c008848d0ae615c43d1815709fd05c608f801102e215c427f41718022047c29c867b0d1a1e3c3c68e5d03221e743b68171123e0cf20c8c11f002228a20afd31f08f9047e08f81111722463c0088b8b0322057a0ebc1fb0c02075c0ff411f823e044454b801103c107fe0fd86012402455449541f58d0a496484f9244837f24940fd411f872e047a0b3c11710b1057e0fa926e823f0444008811f13a6273401c825c823f004408881670ade15cc0af81bf023e0786545803922fd06fe00881210c0e00e47b69273002e29a427e411f837e00e4939811f002d06fe2b8856f0ae600445b0896d167207848ea415f972e08740af8b6d07fa13bc504844f052606fc2b2416782ce1d2401c91ae83eb181c43241d784da24aa08fd33b07fa153c962929f023e)) (q (ReplayFast.packedGroup 6 0x3742ac88588067012c00c802b01260044016857500ea00cc01d8361022e06147a7805b01b2212c242403b8032005c040802b012615d403a805f013a014c2c285bb0b6211f4745803a80bf004400c802d0056024c2ba884b00e9014e02980868067012c00b820f00320044016805b0b7e1704425832b018500ae0088017009600640f0802c802f00ac54e8019000a00ac34d8883002e04d402f920103f6180412184130b561c44019807101f642541ff817b252a10441ae80cf0272053443a407180be00ac34d884b03f5017e00c802b1106005c09a80050172017c01b85df06c20d7408b885900e20d6402d803312fa350a02fc0190056005c44180b9000a067c09a884b06ba02bc07d805f06b23d3c02d873f014225f417b82231a85005e00c801700561a6c0df80190056463c0028073273a04b2040ce9f26a901ce01580190d36463c0398005025a0204441900707fa13bc080871d0b5245ec05f857d1a8e06e441c40bf8c6a07d472f9354815f03ec42c40939d4e4d4a043c0bf271902068c782dd0a464d52039c19326b501c61ae805f88de05bc13a886e807700ec608404b8032220a00bc073002d011653180288087039c9be403b90e6109c2168e0e806f090c2ef402d832213da015c0190022064408c8019805a1a64016802b007200ac0168019000a00442448eab015e188a015c005005a0a34008802b14fa15cc3d1402b805a00dc01c802a806f0014016828d00222e2c2b9896c805b0014016803b049200dc00a403b808600b6002869b00760064022804b00161514105802d1a5d012e34d80190096334c0b580448097001401b80458d3600ec0d780190022122409087750ad22e0a01dc69b000a006401d80450016012c0ef40458076010e00c869b002212343cf854501f20d7c3ce85ab008618bc29982611cbd00ee00c869b000a00ec0058045009715141af8180808b10bc002803b0016006434d80dd008a151409b817c808b13f42bb81308077006434d8011091225b43ba89b8806f212c408402da2e60a94151829d05e2350c11081288033006434c800500320a3401b800500221234016856f0ae215cc52c84ff01021e8a01bc0190d32001400c828d005700140088b8b0ade15c42b98b61167225b40408488803300ec0028019006e002c34d802b0492005480380e1261a06f4022815a80770064002869b006e002c015840f0492005480383110d1a1e3472e87950d4a00ec07081c1106a15dc0de804b008b082c03f9023038e0cec0cb8598807700640028037049200ac00a90070d36002c1af881107f200a402c81a90b1500ae00c80050d3600dc005803b03c200ac5cd8b9d0b962df45b684d908121a241508d248077001401b800b049200ec038804500be2dec5a58b790aee038c4ae876d08960acc9554045854219240438045167a15d45b340879e5e01145b3857712e207548118693064a3b2a022cf2f0812177c022891d0b9607d427a8d24808b3cbc1f6931f08123614071871f008a099c922404583f201145b540718076006434d8005006e00ae005835f102201c433491b700560ffa038c3f9005201640d481e480b3082c02c403b80321a6c0f08037807600dc008804300e215d427f40718aea2ce201dc03b003200dc9c0801108fe004459c857912d900ee01b80110076188a021ca5916c100ee0088493006e001400c8071099e08240088043005a07ac01d826d0d82198400886850b064c9c2b88b3680e3004401b89648077010c3048093081238a48d4903f0abe390c2bf8070806f030400c80050d36082c81b80ff00fe093c00880432702021c24980e1028a09f401d868504da1b342ff86610c5200dc34687950d4a195c1af84b30f1100de0088685041640dc07f938109262d845ca8111114e15a42598b830f1200dc5da802717cd030600880c10296047c3d14087941a021a01dc0110926024c021835d00220dcc0638a5909b200ea063cb611612013626c804c818300642fe869a81271e745c94071888a2e0a026c4090c5e1a1499a83c30f4a1e9c38a87470eb64dcc1d685031eb2031a021c7ab16ed00b653e8b8a8033001400c82490016010c00a804d005a1ad466981731e5e18bc25c865709ae1df42be85850eb646c4922936d02ea0d7c166404d800a00641248043002a002c01686b519a605cc25c804d0d6a334c25c81ef02e9013635a80050492002c01690330a1a0f0c17340438d360064002800b049200b435a804302be408c192862f200e0eac2a6804d0c9238c4204817325ea0cf2026c2050b82152a021c019000a010c27e800b009a03dc2bb8892809b002c0d481e5027e15a44494043800a0924803402d9056073200cc01109110016008804d000a00640168545026a010c0c8825f002a05c499d813706e200e40b34043809a1a64026802d003204d42a28775008601c4105917302da03341ad8093019501c6021804d003200b42a2800503ba0d7c12a80f90301010e026802d00320d7c2d580f90eea1514008813702fa043c23b402d809a1a64002802d00e2030474f867f0a521a343ca86a500861f442794043800a00b400881910032013402181a51d3e3a9c060867f0a521a343c68e5d0f2a1a940388569017e40345c0917a817f0e6c9274043800a00b40608e9f0cfe14a434680710022064400c804d01ae) (q (ReplayFast.packedGroup 6 0x257c03f8293018a413c2ff8016813f011481b878701d6036c034807f013e016c1fc829312be0eec8d3904a813f00e402290370f0e03ac06d80692046401c2ee80df0bbe0fe47ea80290586027a06fd023061e01143c3903701d6036c0ce917c813f0f3c0d6809f016600748d38001097603842a585bb0305036e06d909b00b60b1401440db87f2037a022ca9d008a426c03f85c1041a42fc160861c808b2b7c0788045000a03ca022c0db041600e440f807f008a03fc17740f381b6082c01c881f01e203cc8038b1681e701fc2ec805b1cce17d2078c3f901cf177c071c2490099036e01c803f0002093406d40e189aa12ea06cd36b2439035618086c481970bfc7fd40c785860b2c8c540bf800a222405f8001139d030615f82f280df1a1c03740bf800a0a6a05cc0050db502be342862d24bd02762ec840480830004020409b800a48aa049c0051101021e002845d231229ba040cb3d22a62d0a03ac603203501ce94582c70bbe04ac018903280e309340b2406fa2320f1c8a0405b848600a202cc0051309014e126804d800a47aa025c00502850106002898a807f001435c4035800a011a019c041158500b60168035127d00b68058aa5035e114c0198af5252a2bbc01c868315d217149a3802d13de01340298a31007e2b0c2af89910efd00fe01f80418ade2b8201fc071006700d449f900b006500ee1189152806f06a409d40358ae600dc5708ad708a64e8c01a80710ca60a0201ac57315c200dc56b857715863ff42c88453105e187c191861b0daa08fc01d8e9d008201f401a403b835e20bc2bb803715862b5c80384531ffa0c8c2c885990daa08fc020807d095100b649f807f005a00ec8d98453006e2b5a01dc9af00fe1a8c85a822924ce132c33583cd268e016c8bc402d927e01fc1a186a3216a2a941599347075a1a64016871b15c22b3c3d6822a805b01fc570833115ae160401d8001068628c481186a3216a08bc552934705660b0402c8717005a4d2c387862906da4e5407a8352807720bc4d7803b097608a4228866703b200fc22586d304a500fe0ec8451105e0b1c6c6805d04e60e5c518403b935e01fc338866b09961a8c85a805b268e0f3493391788067194c9a38aa5006600ec2be803f0d3500ee01d934b0d2e0acc3d287ad0e2a1c949b981870062007c4f7807f216a071c192921e80672acc037857115c24e04016c0330741007e579807500e62acc00f8ac3056a18b41d48037005a2b5c56a804b24d210ec9a39164803f18b41d482d70aea15dc2b48ab3127e2b5c00f803e80eb0ad43168ae1097a195c316877b0ef21c543b68e5d207615f42c083b324062b5a039c07315c218b415a8075056a10ec21e8ad70097157c2b2804b030e1e9438a83b280eb400c3b6877b138501ce32985a70d3501c634c8af480df15d4561404d85ae0a54561804d05660ad4579803100c315d4559404d8002262c68a822f078626bc03092c3009a2bd401c8ae880c341e437f404d80a60ea416b82e105c6393c194806f15ea26bc0008a31075a1c5c38d87550f5a0184579866d15de41a4026862908e240a455940618e321dc438b875500a60d147f79061156610ec97e405f858e27a43644059875e0eb40c482b3216a24fa029c237046628c400089ae809b08dc7e3401f8c2227bc02587a50eda1c54417801f158615d4559804d154a462c57485b511761b22026c71502f1007e308801f154a3ffc15a81870ea2186200fc02d003d012e2be858d24d21a42024c00b006240a422981a905823f6425d40378ace00dc570403f954a00ec02487a5007e354c579901524d1012638a920326e500fe01f8aa5268e354c34b857d21b100fe96f9269007e1a4201dc6290c5a40a457940378ad215b4561893f005b00b401b8baf0d7100de085820b039500ce00086b8805b00b412888b8805b01fc0a282950d7100ae08584f0803f3fec9779381233a22e408e84ef230213ac7fd819d25de16cc2d79359038e3e041be401d8162027c1a84019816a3d5a002c355000900462a48662800b00640158011000a00b407c8021003a007c0784011800a0044019802d014a00dc136928306ba3d9c6a14037800a0074010801f21de04d400280a9014e029404d86fd0a2d00ae0158699000a00b400880330042069c00c802b006e0014016827d028a0dcc024835d0075012603680670622103c3fe87fb0d1a1e5439985750ff2428c24184b307da392c403403b90da219c4298837109a14740264037800a0044019908f107a4234002843101a900ae002802b005a001403580110066485c0eb8005006e0044019909b0c0e02a405386510a36426c036806700d601a42a480390c2634c4642818d0fa606cc6b84037800a0044019908f107a001400880330072110c06a402b800a00ac016c441175100ae0028021005600b41368037000a004442e856f108d00b60158005213600b40998048806f180c9364033900a0e6c431402b800a00ac41e8032805b00b4433403390760012016c86910a621b4132886080570014847801110ba159c42b401986aa0ec400240178c1a4dba002c355002e012c00c800500660044016802b012601841ae820b00fe071c02c884b006e2ed401485bb10320a4c0d640338032012c00b8033002200b401d8075002e012c00c87750ad6021a01dc1350a8a) (ReplayFast.packedGroup 6 0x98a006c093022a0034000806b011a00fc1c8812b16b615d44d0400d800201ac006803f091e03d208ac1150126003402380c907360e44299811f0ad2037e06c900b01be287208fc575023d049e060800102550456049806b019e0032089c54706c62022049c093000202e2018c5dd21364dbc229902900620c6c112802920123ff450d81a3095e006c08984b1050103ee087915281b74df4809836f11f50366046800501b20454000931281b3001456b8387071a29ec00089c881a71a6410585450b86130c42a88f713d20d2413f40cfa70200fa001c0672516000a00fc01f2682014a055c0db15e5014e0028ac4803f181c029801f21562974303804c803f001400a80cf0c0e1a64046804d022e007c01c80ab214e0d5c06c83250566049c4da40cf81f600543038699011a01343d8803906ae4d1c1e680d3019e03646a740fb8c0e1ecc02640d587f6177a054c0010135017e02f8ee6800f017c00340a780e2001417488b1008d01f603e83ac811b09f41d1808c80db25dc316897480bf001402f806d07360e8c3fb80010fc1017e1c8806c80070b1c02f8002814b4d0c8094091a74a2152036c06d070e204c000808d0fd501f638d81b080db0014416406b8032001433d800d007e3aac03580011fe23cf4096822f07da439a035c005001a00fc755804700e6021c93086290ae2047c2b390290229019e035806d014e02a46254057826a150408e909300ae4cec1fd806701da01a684d805b03a200a2033c057000a150499d81bb026a011c13540578d3204d40488ad5023a150402b82b908ea019c38491e080cf015c036854101220c0409a8ad521260474002813701da1bec369836680af024402b806700fa02942c98595016e1afc002813501222b548498057014a16540aa85410602019c31980d50b2601f405b8047268e020c84980ed0da604e43a78e9300d10296048811d08f6150484985c31e0a144202bc091090216d4048813515aa04742a080050db23bd402b806b014a029c926881680af024402b822701f50246048803f021a030409e857100e504f6048803f021a030408e91f11fbe15ac08a4091812200fa08dc09302362a2a09cc00506ce089c7964137844e0b4a09aceab007d036648381fd1395000e310800303860362099c9e910aa07b43104131821e4562097c0050a5d04b60028e50809f426c027408d872e0232095c005093104a60028a2a824700143784121800a1b5a08fc005143d046e00291668233001443f4117800a4aea08ac0050511044653186fb06ba25ea087c5c50c5e1e943d387a90eb21d6c35291030e6a107c32b4103827a2822039c005028d013e027807281fb032c1b48001011a274a07dc22d05e903e6803801481e718bc46092d70cad022e316808a81e318b40fc40c58bb20fac02d40c1800a1282046c38d003d0186295895c80231a640468011018a0184007408d8d3204bc07b83f70d91018634c812f089e1b2202bc301005100461ab80f100c21a6409780c103420234008862b05e2159402b81a31f2203f403f862b05e208f407980f78d320062079ca69039d00461ab801106860132008c08d00c2165c95a80b50d3204bc060807f034201f410a800507a621541fb8b45002103c603083bb0ac9018603083431f2101861b2844f00da1c8403082f0811b02342af40c1834212048d980c109890236251929c80c30b0c014401d8c5a007200fc00501d622e4518808d15d20d5c0028aa501e627bc41780610da6049400f8af50d3203c2030c00501e62acc0308ac3052a15e449f4061800a0182079c00514ce2b7c0308ac2811b001451880eb117203cc4f78005011a24fc07b8579156503de002808d127e20bc51b857715850236002882f011a1a6457080f7146e006207bc0050ae22aca046c08d156615d42b88ac316b62b82079c5cd000a22e416b800501e203cc49f80f59f323452079c0050aee2d6c56140f1800a2b8400c8573052a24fa075c145007d03a600288ed04960e7c000889881c318bc87c40db805a2b5a020c2b501b500fe020803e809f013c121836508b200a206fc3c30a0d032e00282b6813f10244ae408d891e1a6a034c0a1062a4e4202bc8010b3500ce074816900ae000408a401d8b8e01fc85d84b301190066019838d070e00cc1b98019008e046c000934c8033027c00e82d70032032c0628068819701a4019809f08d600cc0658001070e278a065c033071a032a019c00501be2ec41d1803281bf001400080df073600ca04fc09f101e0e8c93740df944e15bc51040db8c5a0eb40ae871b0cea1eb481540cb936615bc4d8401d800a00743c1926e81330674065401d803a15bc002922b01b600742b7800501322b0a06dc01d0ade0326002922b00020b6a00ec01d0032001406d8047028e032434d86d3004e00940e940db80660e1c08d809980024d5a022c3c304f1007606d8383036a00742be804506e63ff4023401d81b619ec00c8383036a031400e83c30d2a1e9438a80050f92026402340db940e15bc50940c5a0160e2204fc00500022a9c1c38aac80d301a40028387140101a62908001042600141c68a00808b00143e4401d93e615bc4fa4019800a28b400c83870a1100660028a2d00020e3451e40178072027c85a844b04920064022878700d2007481b80eb04861e240f1805b07f2)))) (q (q (ReplayFast.packedGroup 6 0x19a01bc021017e00dc06c856d00ce03642b6815d0b0a03ec0474037802200da016c02d0062057434c80f1019500be3048e34805b013c018815d005a015c05f802f004204c407d83bf012203642b68166809f05740168699017e056c34180450c5e035c25c805109ae1dec2be87590eda157c2f5843b004248c4027801a81af057434c80450062056c06b80a5804202fc30480fb0afa157c39790270a8e150405240d782ba1a6413d80c0808b04242bc811a805b00b406d808301ae09ec02240db81b615e40644045808a15e40604045817e1a0c08a81090c5e12e402240d782ba056c05f80310042182404b85c50a8e15040f980a50af2038408440a5817e046c08f814f0c5e122c0798e3507da03940e18eee81071a640ae402d82ba00b406c856d0192020c047c6990211020e06c856d017e00bc010810f161a0122016c0bf02ba1a0c016869901ae00bc3178021021e00140a3402d82ba1a640188005079a054c05f802d0036020c912843b014900b6235802c8093001402e4031800a00c4024857723dd01268fb8031811a00c4000807b0aee03d2018c1170aee0162017c15d02c205642e68653017e00fc0a2803104fa048c024801b0c92172c09d816502be1a0c2f387650eb61db43be92ab216e023c32c82b3087612cc192848108fa38d42ec8d85005e302c1788f1c805f00bc77882d9043e08ea0b2c5cb1fbe10ec34186dd216d04ee05f85cb02b20574203813b270a3f7c2c6830b0a8a144421d8f750966109421385c31efa306209dc165017d0126024813a824718a48148154806300fc0b081590ca6183401881550ca6183405f815d02b2006c32481231fbe057c71a816582ca15dc04f4123817e172c329860d0876409c7ba8e35084a10247238545024505861fe815d007e151c275415d82ba02340b0415d80020574002838700e615cc02e40c7811a031a012c025014d01d6046807482db4a7c01f416b811a02ea06fc08d00b100d63b3835d0255004e06f807f00a62aac01f804d00e6042c01a823d0ace0724009819b01b1034e1c380d281bf00140608169070e15c406f416980e615c409340f196b600fa00dc005003603c2038c00b017d006e046838700e200040fc40098012006a012c00900490056004801481570024055406d801201b207ec00901f901860048060813f002404f416780121bda05fc009017d02060048080805b002401641658012079a0b0c00904b9053e004814e82bb00248bf415b801209aa041c0090105056600481e482ab0024150415380124d1a0a6c0092761052e00484da828f00246a94143801220fa09fc009102904f600487d4827300243ec413780122df209ac009160504ce0048a6e825b002458f412b80122aca094c00913fd049e0048a50823f0024592411b80122d0a08cc0091669045e0048906822b00244a84109801225da082c009122503fe0048a4081f3002451840f580122982078c00915e503ae00489ca81d300243f640df80122b8206dc00915f9035e0048b1081a7002455240cd801227ba064c0091291031e00489b4817700244dd40b98012282a053c00913c9024e004898280f7002449440758012266a038c00913a1019e004895c80bb002449f40598012270202ac0f10195011e34c806709ca13a42df903680130014004403580fe017417740338ac2036200dc369007e4e0404d800506d2006c01083870ad215d406080ab06d215d40608699003a032a013c5690aea036423580c0804b00143e2401b804a0da401f80210036151c8c5809b0aea15a4060900b01b1006e1b48117000a009c105908d039607140bf8185032a410c02a80cd231604cc12380c7207a006c06940278216026c01380d90aea462c80580c0804f042c2b4809a804b0da401f908d041600140108699268e0f3406580272702026c01a80ff004a00cc2b480d8804b0da4002803f0d32032c9c0809b268e49a40124033813616347ef85c325f200cc2ba80c080673f7c2c680eb0042119422784c908ea144401483f5006608b41138c6f17d601ec05d8d7c806b082c1778703038a3af40bf819b156e050a012c00506d200940104027800a4d1c1b485470a8a026c93480258aea0fd4060818f0ad20e1c05540218172000408d4015927e1a2c4ae400d804e00840b14009801a0054004803907360e4434c80730ae6245200ac047004a0024006909b006a016400a80710196049c064867b07e212e42998433164e086420381290c52468a038c24102c600fa02cc035001a0164035c0d7007d016600480590a66032202cc39b072228842bb856901be245201ac00d2136009401f803502ee006201ac00900b21a0403985390d1a1e543528035097a003401286570c52187c03580750c5e04a2035c00d0012016434080730a721a343ca86a5006a12f401280150492195c3148621048200fc84d8b270252180c64185f90e3a399406d838a80b3002402c853900e5016600c8035001a426c01280eb00b220840bb80e9116612f45934059804a003400480f9048209241c58b210a3e15f472f86290c3e05644828105169900d600480ca804b0164004c3570002023403580c90a6600341748035133a1e842be80090aee0482004c0010232059412280710da6147c08480a7004a0022035c001023202340068165048a0ba41da8b1b02c6) (ReplayFast.packedGroup 6 0x7405a80a30b2612ac025800b017e172c2b5811f0102137401a87a680170d945f0801f002e002c1a8872d05e6016c00a8f4f018602741ae81b68097007425784ab0b2602cc05180b50b7216c42be8065003e4a2c00d8017056601440cc805f00160d44025856b00a9012e005856b023e0184025840a80bf006c05f81550b9615ac30b8ed7010101460328be12516006c00f8017038e0bac02f814b06ba0142033c347007d00761b2801d17c20d5c033806d032a02dc03c80e305e901b699b83bc80cf2f8400f928b0b7200749fb80650036005c16180290776071c03c82eb016e03542ef859506ba052c1f28051a4d24ebc05f81550b9615ac6928409023d00760328be1003e0d5c00b928b016201441b2806700920edc364801d0676013200ec2bf06ba0bc4124801d0c92022200ec01d08220312033c2bf06ae0ef418980e305e101961ab802106ca0d8c02386f901cd018e00b805280c3046c19980ba80bf0354364405d891e00fa024c4a700910156316811a80a7159c2b581188063015401840518aa61692024c55308bd011e2b280d8808b114c06c404388ae036201ec45901b100ee22780d8806f163c06c4021833a036200ec00b022100360068042802b0fec1f540038006032c16b80070d3200dc00c4003800e00f4003803b002a026407f801d0c52000c010807f08a6430c25d83ed0966195c3bd87790eb21c5472e82690ba1005600a8006803b001c02280158ca6015400d80030042005400e4045800e00ec814803d824e15c42ba8073019e03d201dc13f01b200f4039803b000e15a42b5804501ea049c00d81d9008e13942dd8bb48077036401d801b008b000c01080070ad6007600e8126807700f403980d90006008402480bf0ad6049c01d85850266015c022403ba5d200ec8de8006809318a401e807301b204fc32286470092015c09986850b0a1a44003856b0f4a1ea430e81270e961a943c381870cae156c259843b0975012606c80458ad203d201ec56701b1000e00f80cb0006002c03a4003808a00f43298003017e006c2e5862f024e0124099856b01b201443d491530afa157c21d84b91ee901463b480ac8093049c024857100e64b7c003404f80160132022c045007a049c2ba80f4808b0114067804f00ae04cc34280ff078600f40938699019604fc25c8051007e058c0ec862904f101461bc803e809f00f409380498ad60362016d39d005a00fa022c0530d3500f600b80068063006c07f806f006100de05380138d32004a017c57101d500566cb87791cba00bc00a4031800a03e2017c3c3237603fc1ae80f8802b12e487c867504f10046068803e800f001c00885790182001c0088579009d00460328036800f00fc017801b000e00c4008815d0a8e4cec01085c7002a03648478b5b216213ac9a7802d06be11d421d9269035615842be8699042e032a00ac15d0062151c017933b002215b403384dd000a006c0108011002a0174018815d12d60fb4278810d007900be00380310022057484d8083007e151c0168141043603642b681090192059c02480110ada019c342813d028a18440ae85a7088e0f1c3d287a90e2a1a9472b83af0566062c9ae82790cb212fc25a82fb00be03bc031400780620574003909b022600fa003c15d0d3200c40ae80070ada036484793a50d9100b62a38808800f042401881610042006c0088067027a1194270815d0b4e01b4342800707de00b43bc865907ae02f2016c6851cba1dac057869125a6161c03b40078d0a171c2e8828322ee063c3ab84bf060a39740578691000e15ea008c03102ba424c2a0802f15aa0c0406c856d0272004435b8101007d0046018815d005e2b5406c856d005a00840648011008a006c02b8105078613e434c806c808b015c0a84011806205740178ad501b215b409c854106020044744810300ba1b4c01ec38700f500be016803102ba1504849815b059e423c7ef845901da1adc04b402d8062057408e854107fa056c260908f14ed0046018815d0022056c847802d0a82163416790110d92126a016c011005a02fc0ae8699008a00bc0a78129007a1cd43ad877d020d00f6008815d02b61a6402280bf0c5e07cc017814f005a04a42e5801b08aa00f400080c0807b02ec306832d1c6a39d46ea402f802205740178699008a00c40ad81f3017e18bc341802d0af20414033809f0972014426b82790ef61df42be85870b121cf4398875b0abe02b42f6843b00360c2404583ed029210d42398061007a09f4196834b0c1a3752045c55f08b2423c27785db0bbe4bac47d839280cb0004090404f800205aa017c15d0d3200ba01bc07b070e04ba017c0bf00421714008815b00620574022862f21f20292008c031005a02fc0ae801101ba047456a8037004100460ae8699017e013c010808f002203642b6816701f500460478031017e013c0108011005a05740f98065003605540178409017204d404a841f0115023e0278011006200b405f815d021204dc2b6840901b207cc017806582823ff422985af00c900be0aa8649005d013e0b08030802300c40b08031005a02fc0ae80210022047456a803787da03642b68105011e440c3ac8270802300c405f8021005a057401b801b009e004407881f302aa19240178409026e02e409980fb046e15f494488fe809f03642b6816703ea)) (q (ReplayFast.packedGroup 4 0xbc05d4017800e001400a801906d2026c07b801906d2032c00c801d02a6005c1c380cd008215a42ba80ab0255005e07b8019070e15d4095801700121a6a00ec0d30033006400a801d01fd009e022861f0c4a18a415981568033009c0008019011a00f402c40198752009c0a9801900ba03dc07e80010752023404980e90da60104092801a804f0ea407b80f501f2000c0538027006100f62ba80ba806f1a6407e403581fe0014069400b8016001a014c03f1d56001a010c14d0285007600080c6802b007400a801d0032007434d800b17c20e2401086650069008647b86c8802b0064005838900a620ec00a401d803a033c2b48028802b008400a83630f8e2d3201ac5370d9100a605480de803b00845f0801d006a00541b180330b7200a201ac047003a00d400580331d4a16e40e3803700da1b24050803b010900de89e8ea300761a3c3624035806e00ca00ec00b071200d400e8043008d00d61648f37077900760058389002a0d8c00e802980ce00a200ec6b3007d005601e8046802746740b6400b8026002c1ab80090005004e34d835700260062005c06500c60d5c027800b00ca007c9458017017e0554324856b002a007402b931f237e245a00ac015003b15a4096401580ae464c08f400b80ca007c945801b002e15f402485b50b62) (q (ReplayFast.packedGroup 3 0xd2007c001002e20f401040058006000400f869a8007000c003800100721a6c00b80050021002600b80330026011a002c017000200a41fe8005254200ac01f40058002005c0029013107a0ff401f804d200e040447d803b001d001600385670002005c01f81a500e5000e0038295002d00060038015002e00a4002803f24d2054c0048001010e00d407c8003270201cc0b48f290f4a1c5400e8e568003005c01f810b011a000462693810e720062001c0030049002600b8007007e042c00a800502a600a493483690012021c01a80731e5201f43d287150ae20ebc0608187003a0f6c012401d856a159c013801a8033) (ReplayFast.packedGroup 2 0xb80010006235c0028017019e002400b80010006001c002800f001a00fc0b1802300d1002600b800100060014007802c800f0004002801700d6005c014800b0012001c0434009806e0012003c6850786001c00d80030002023481587a50e2a0ebc0c380090b0a15ac2ab80bb24ca01c2005c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33871 : (runProg 6 (evenMask 217) (s33871,get4 s33871 0) p33871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h66 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33871 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4286,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,Z5269,Z780,Z780⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6861 u52 52),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2693,Z7790,Z2693,Z2693⟩⟩,⟨⟨(R Z294 u66 66),Z4761,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u28 Z972 28),Z5399,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7030,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨Z470,Z4913,Z470,Z470⟩,⟨(R u7 Z1139 7),(R Z5549 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7265,Z2212,Z2212⟩,Z3528⟩,⟨⟨(R Z596 u92 92),Z5066,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u89 Z1381 89),(R Z5821 u124 124),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R u63 Z2404 63),(R Z7537 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4342,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z5317,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),Z6887,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7814,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4796,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1009,Z5427,Z1009,Z1009⟩,⟨(R u71 Z2012 71),Z7107,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326⟩,⟨⟨Z503,Z4946,Z503,Z503⟩,⟨(R u71 Z1175 71),Z5719,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,Z7362,Z2246,Z2246⟩,Z3615⟩,⟨⟨Z641,Z5092,Z641,Z641⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6715,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2451 u127 127),(R Z7628 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4556,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,(R Z5338 u124 124),Z894,Z894⟩,⟨Z1893,Z6909,Z1893,Z1893⟩,⟨Z2857,Z7845,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z339 7),Z4849,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1053,Z5470,Z1053,Z1053⟩,⟨Z2054,Z7169,Z2054,Z2054⟩,Z3385⟩,⟨⟨Z544,Z4968,Z544,Z544⟩,⟨Z1220,(R Z5748 u124 124),Z1220,Z1220⟩,⟨Z2269,Z7439,Z2269,Z2269⟩,Z3708⟩,⟨⟨Z689,(R Z5155 u124 124),Z689,Z689⟩,⟨(R u32 Z1554 32),Z6749,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u128 Z2500 128),Z7698,(R u128 Z2500 128),(R u128 Z2500 128)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4668 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R Z5380 u124 124),Z942,Z942⟩,⟨Z1922,Z6983,Z1922,Z1922⟩,Z2910⟩,⟨⟨Z386,Z4872,Z386,Z386⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5492 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,Z7227,Z2136,Z2136⟩,Z3470⟩,⟨⟨Z564,Z5030,Z564,Z564⟩,⟨(R u121 (R u89 Z1277 89) 121),(R Z5777 u124 124),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7467,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3783⟩,⟨⟨(R u7 Z725 7),Z5203,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z6795,Z1659,Z1659⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7728 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4297,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z795,Z5277,Z795,Z795⟩,⟨(R u36 Z1773 36),(R Z6867 u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7796 u52 52),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),Z4775,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z978 28),Z5405,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),Z7038,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z478,Z4921,Z478,Z478⟩,⟨(R u7 Z1146 7),(R Z5575 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,Z7269,Z2222,Z2222⟩,Z3546⟩,⟨⟨Z609,Z5077,Z609,Z609⟩,⟨(R u28 Z1397 28),(R Z5835 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u63 Z2420 63),(R Z7564 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3839⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4360,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z849 65),Z5321,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1827 36),Z6892,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2825,(R Z7825 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4803,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1018 u92 92),Z5455,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2019 71),Z7121,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨Z518,(R Z4950 u124 124),Z518,Z518⟩,⟨(R u32 Z1193 32),Z5726,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u36 Z2250 36),Z7369,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3645⟩,⟨⟨Z649,Z5096,Z649,Z649⟩,⟨Z1447,Z6720,Z1447,Z1447⟩,⟨Z2459,Z7639,Z2459,Z2459⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4581 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z5366,Z903,Z903⟩,⟨Z1898,Z6924,Z1898,Z1898⟩,⟨(R Z2872 u127 127),(R Z7852 u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4855,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1064,Z5476,Z1064,Z1064⟩,⟨Z2071,Z7185,Z2071,Z2071⟩,Z3422⟩,⟨⟨Z548,(R Z4977 u124 124),Z548,Z548⟩,⟨(R Z1229 u96 96),Z5757,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7443,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3722⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5170 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1591,Z6759,Z1591,Z1591⟩,⟨(R u57 Z2516 57),(R Z7703 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z948,Z5385,Z948,Z948⟩,⟨Z1928,Z6988,Z1928,Z1928⟩,Z2914⟩,⟨⟨(R u65 Z415 65),(R Z4881 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1105,(R Z5497 u124 124),Z1105,Z1105⟩,⟨Z2177,Z7240,Z2177,Z2177⟩,Z3495⟩,⟨⟨Z574,Z5042,Z574,Z574⟩,⟨Z1288,Z5783,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7473,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3789⟩,⟨⟨(R u71 Z740 71),Z5212,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z6837 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z7769,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4306 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z805 u96 96),Z5293,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1805,Z6875,Z1805,Z1805⟩,⟨Z2719,(R Z7801 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),Z4788,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z987 28),(R Z5410 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),Z7059,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z487 u66 66),Z4934,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u71 Z1161 71),(R Z5584 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7278,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3568⟩,⟨⟨Z625,Z5081,Z625,Z625⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5850 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2431,Z7598,Z2431,Z2431⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z875,(R Z5325 u124 124),Z875,Z875⟩,⟨(R u36 Z1836 36),Z6896,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2833 63),Z7829,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4807,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1022 u92 92),Z5460,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2024,Z7140,Z2024,Z2024⟩,Z3357⟩,⟨⟨Z525,Z4957,Z525,Z525⟩,⟨Z1198,(R Z5730 u124 124),Z1198,Z1198⟩,⟨Z2254,(R Z7393 u52 52),Z2254,Z2254⟩,Z3654⟩,⟨⟨Z653,Z5105,Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),Z6731,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u128 Z2486 128),(R Z7658 u52 52),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3978⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4614 u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z913 u66 66),(R Z5371 u124 124),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1903,Z6939,Z1903,Z1903⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z363 71),Z4860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1073,Z5481,Z1073,Z1073⟩,⟨(R Z2078 u100 100),Z7197,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3428⟩,⟨⟨Z553,(R Z5010 u124 124),Z553,Z553⟩,⟨(R Z1233 u96 96),Z5763,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7457,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3756⟩,⟨⟨(R u7 Z710 7),(R Z5188 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6782,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7713,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4096⟩⟩,⟨⟨⟨Z268,Z4736,Z268,Z268⟩,⟨Z961,Z5390,Z961,Z961⟩,⟨(R u46 Z1942 46),Z7003,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R Z4896 u124 124),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5503,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7247,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3503⟩,⟨⟨Z581,(R Z5049 u124 124),Z581,Z581⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5794 u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7484 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3806⟩,⟨⟨(R u71 Z748 71),Z5224,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1723 36),Z6852,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2646,(R Z7774 u52 52),Z2646,Z2646⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4330,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z810 u96 96),(R Z5308 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1815 u100 100),Z6880,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7810 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4792,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1002,Z5421,Z1002,Z1002⟩,⟨(R u7 Z1996 7),Z7074,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R Z492 u66 66),Z4942,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1169 71),Z5712,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z7289,Z2242,Z2242⟩,Z3594⟩,⟨⟨Z631,Z5085,Z631,Z631⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5864 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2440,(R Z7603 u52 52),Z2440,Z2440⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4516,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z885,Z5334,Z885,Z885⟩,⟨(R (R u36 Z1844 36) u52 52),Z6900,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2848,(R Z7838 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z334,(R Z4811 u124 124),Z334,Z334⟩,⟨Z1046,Z5466,Z1046,Z1046⟩,⟨(R u36 Z2042 36),Z7157,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3376⟩,⟨⟨Z538,Z4961,Z538,Z538⟩,⟨Z1205,(R Z5741 u124 124),Z1205,Z1205⟩,⟨(R u36 Z2259 36),Z7433,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3663⟩,⟨⟨(R Z673 u30 30),Z5141,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1487,Z6740,Z1487,Z1487⟩,⟨(R u128 Z2490 128),(R Z7683 u52 52),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3992⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4642 u124 124),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z917,Z5376,Z917,Z917⟩,⟨Z1914,Z6955,Z1914,Z1914⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4866 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1077,Z5488,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z7201,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3446⟩,⟨⟨(R u28 Z558 28),Z5018,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5768,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2310,Z7461,Z2310,Z2310⟩,Z3776⟩,⟨⟨(R u7 Z719 7),Z5198,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6788,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2602,Z7723,Z2602,Z2602⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨Z287,Z4745,Z287,Z287⟩,⟨Z968,Z5394,Z968,Z968⟩,⟨Z1957,(R Z7014 u52 52),Z1957,Z1957⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨⟨Z453,Z4905,Z453,Z453⟩,⟨Z1129,Z5537,Z1129,Z1129⟩,⟨Z2196,Z7261,Z2196,Z2196⟩,Z3521⟩,⟨⟨Z590,Z5057,Z590,Z590⟩,⟨(R u28 Z1349 28),(R Z5809 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7518,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3826⟩,⟨⟨Z758,Z5258,Z758,Z758⟩,⟨Z1744,Z6857,Z1744,Z1744⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7780 u52 52),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4288,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,Z5270,Z785,Z785⟩,⟨(R (R Z1762 u66 66) u100 100),Z6864,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2696,Z7791,Z2696,Z2696⟩⟩,⟨⟨(R Z295 u66 66),(R Z4766 u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z973,Z5400,Z973,Z973⟩,⟨(R (R Z1975 u110 110) u118 118),Z7031,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z472,Z4914,Z472,Z472⟩,⟨(R u7 Z1141 7),(R Z5557 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z7266,Z2213,Z2213⟩,Z3531⟩,⟨⟨(R Z597 u92 92),(R Z5071 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1384,(R Z5826 u124 124),Z1384,Z1384⟩,⟨(R u63 Z2407 63),Z7538,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4344,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5318,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),Z6888,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7817 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4797 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1012,Z5428,Z1012,Z1012⟩,⟨(R u71 Z2013 71),Z7117,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3328⟩,⟨⟨Z514,Z4947,Z514,Z514⟩,⟨Z1177,Z5722,Z1177,Z1177⟩,⟨(R u36 Z2247 36),Z7366,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3617⟩,⟨⟨Z644,Z5093,Z644,Z644⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6716,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2452 u127 127),Z7629,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4560,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z5363,Z897,Z897⟩,⟨Z1894,Z6911,Z1894,Z1894⟩,⟨Z2858,(R Z7846 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z340 7),Z4850,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,(R Z5471 u124 124),Z1054,Z1054⟩,⟨Z2058,Z7173,Z2058,Z2058⟩,Z3386⟩,⟨⟨Z545,Z4969,Z545,Z545⟩,⟨Z1221,(R Z5750 u124 124),Z1221,Z1221⟩,⟨Z2272,Z7440,Z2272,Z2272⟩,Z3713⟩,⟨⟨(R Z699 u94 94),Z5158,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6755,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R Z2502 u110 110),Z7700,(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4688 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5382,Z943,Z943⟩,⟨Z1923,Z6984,Z1923,Z1923⟩,Z2911⟩,⟨⟨Z387,Z4873,Z387,Z387⟩,⟨(R (R Z1101 u30 30) u54 54),Z5494,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2143 46),Z7232,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3471⟩,⟨⟨(R u28 Z565 28),(R Z5034 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5779,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7469,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3784⟩,⟨⟨(R u71 Z733 71),Z5204,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z6809,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7729,Z2613,Z2613⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4298,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z797,(R Z5283 u124 124),Z797,Z797⟩,⟨Z1791,Z6868,Z1791,Z1791⟩,⟨(R (R Z2716 u100 100) u124 124),Z7798,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4782 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z981 28),(R Z5406 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),Z7046,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z479,Z4922,Z479,Z479⟩,⟨(R u7 Z1148 7),(R Z5579 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z7273,Z2224,Z2224⟩,Z3563⟩,⟨⟨Z615,Z5078,Z615,Z615⟩,⟨(R u28 Z1398 28),(R Z5841 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2423,Z7572,Z2423,Z2423⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4362 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u89 (R u65 Z851 65) 89),Z5322,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u36 Z1829 36),Z6893,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2826,Z7826,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),Z4804,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1019,Z5456,Z1019,Z1019⟩,⟨(R u71 Z2021 71),Z7123,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨Z519,Z4952,Z519,Z519⟩,⟨Z1194,Z5727,Z1194,Z1194⟩,⟨(R u36 Z2251 36),Z7373,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3647⟩,⟨⟨Z650,Z5097,Z650,Z650⟩,⟨Z1461,Z6723,Z1461,Z1461⟩,⟨Z2463,Z7652,Z2463,Z2463⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4582 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z5367,Z905,Z905⟩,⟨Z1899,Z6925,Z1899,Z1899⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z344 7),Z4856,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1067,Z5477,Z1067,Z1067⟩,⟨Z2072,Z7193,Z2072,Z2072⟩,Z3424⟩,⟨⟨(R u28 Z549 28),Z5002,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1230 u96 96),(R Z5759 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2291 u124 124),Z7453,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3735⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5176 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),Z6760,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2518 57),Z7704,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4723 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z950,Z5386,Z950,Z950⟩,⟨Z1931,(R Z6990 u52 52),Z1931,Z1931⟩,(R u128 Z2921 128)⟩,⟨⟨(R u65 Z418 65),Z4886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,Z5499,Z1108,Z1108⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7241,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z576,Z5044,Z576,Z576⟩,⟨(R u28 Z1302 28),(R Z5784 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7477 u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3801⟩,⟨⟨(R u71 Z742 71),Z5215,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6848,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2637 u52 52),Z7770,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4183 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4307 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z807 u96 96),(R Z5296 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1808,(R Z6876 u52 52),Z1808,Z1808⟩,⟨Z2735,Z7802,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4789,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z997,Z5412,Z997,Z997⟩,⟨(R u7 Z1992 7),Z7060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z488 u66 66),(R Z4935 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u71 Z1163 71),Z5709,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7286,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3589⟩,⟨⟨Z626,Z5082,Z626,Z626⟩,⟨(R u28 Z1403 28),(R Z5855 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2432,Z7600,Z2432,Z2432⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4396,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z877,Z5329,Z877,Z877⟩,⟨(R (R u36 Z1839 36) u52 52),Z6897,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u63 Z2834 63),Z7831,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4808,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,(R Z5462 u124 124),Z1023,Z1023⟩,⟨Z2030,Z7145,Z2030,Z2030⟩,Z3372⟩,⟨⟨Z526,Z4958,Z526,Z526⟩,⟨(R u32 Z1200 32),Z5732,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u36 Z2256 36),Z7418,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3656⟩,⟨⟨Z654,Z5108,Z654,Z654⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6732,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2487,Z7659,Z2487,Z2487⟩,Z3986⟩⟩,⟨⟨⟨Z162,(R Z4616 u124 124),Z162,Z162⟩,⟨(R Z914 u66 66),Z5373,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1905,Z6941,Z1905,Z1905⟩,Z2878⟩,⟨⟨(R u71 Z364 71),Z4861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1074,Z5482,Z1074,Z1074⟩,⟨(R Z2079 u100 100),Z7198,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3430⟩,⟨⟨(R u28 Z554 28),Z5013,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1234 u96 96),Z5764,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2295,Z7458,Z2295,Z2295⟩,Z3757⟩,⟨⟨(R u7 Z713 7),(R Z5190 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6784,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7714,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4108⟩⟩,⟨⟨⟨Z269,Z4741,Z269,Z269⟩,⟨Z964,Z5391,Z964,Z964⟩,⟨(R Z1947 u54 54),Z7005,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),(R Z4899 u124 124),(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5504 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2189,Z7257,Z2189,Z2189⟩,Z3505⟩,⟨⟨Z583,Z5051,Z583,Z583⟩,⟨Z1341,Z5797,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7485,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3823⟩,⟨⟨(R u71 Z749 71),Z5225,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1724 36),(R Z6854 u52 52),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2649,Z7775,Z2649,Z2649⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z5310 u124 124),Z811,Z811⟩,⟨(R Z1816 u100 100),Z6884,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7811,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4793,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1003,Z5422,Z1003,Z1003⟩,⟨(R u7 Z1997 7),Z7075,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z493,Z4943,Z493,Z493⟩,⟨(R u71 Z1171 71),Z5713,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z7298,Z2243,Z2243⟩,Z3596⟩,⟨⟨Z632,(R Z5086 u124 124),Z632,Z632⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5866 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2448 u127 127),Z7604,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z887,Z5335,Z887,Z887⟩,⟨Z1871,Z6903,Z1871,Z1871⟩,⟨Z2852,(R Z7840 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z335 7),Z4816,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1049,Z5467,Z1049,Z1049⟩,⟨Z2044,Z7166,Z2044,Z2044⟩,Z3378⟩,⟨⟨Z540,Z4962,Z540,Z540⟩,⟨Z1209,Z5744,Z1209,Z1209⟩,⟨(R u36 Z2260 36),Z7435,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3665⟩,⟨⟨Z679,(R Z5146 u124 124),Z679,Z679⟩,⟨(R u89 Z1490 89),Z6741,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u128 Z2497 128),Z7684,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3996⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4644 u124 124),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z938,Z5377,Z938,Z938⟩,⟨Z1919,Z6971,Z1919,Z1919⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1079,Z5489,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z7203,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3447⟩,⟨⟨(R u28 Z560 28),(R Z5019 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5770,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R Z2321 u61 61),Z7463,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3778⟩,⟨⟨(R u7 Z720 7),Z5200,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1614 32),Z6789,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z7725 u52 52),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z4126⟩⟩,⟨⟨⟨Z288,(R Z4749 u124 124),Z288,Z288⟩,⟨Z969,(R Z5395 u124 124),Z969,Z969⟩,⟨Z1963,Z7017,Z1963,Z1963⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z456,Z4906,Z456,Z456⟩,⟨(R u7 Z1132 7),Z5538,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z7262,Z2198,Z2198⟩,Z3524⟩,⟨⟨(R Z593 u92 92),Z5059,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1358,(R Z5812 u124 124),Z1358,Z1358⟩,⟨(R u46 Z2370 46),(R Z7520 u52 52),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3827⟩,⟨⟨(R u32 Z770 32),Z5260,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1746,Z6858,Z1746,Z1746⟩,⟨(R (R Z2663 u113 113) u123 123),Z7781,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4292,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,Z5272,Z788,Z788⟩,⟨(R (R Z1764 u66 66) u100 100),Z6865,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2699,(R Z7792 u52 52),Z2699,Z2699⟩⟩,⟨⟨(R Z296 u66 66),Z4768,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z975 28),(R Z5401 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7032 u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z473,Z4915,Z473,Z473⟩,⟨(R u7 Z1143 7),(R Z5564 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2214,Z7267,Z2214,Z2214⟩,Z3534⟩,⟨⟨(R Z598 u92 92),Z5073,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5830 u124 124),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u63 Z2413 63),Z7551,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4346,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5319,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1823 36),Z6889,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7823,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4799,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1015,(R Z5429 u124 124),Z1015,Z1015⟩,⟨(R u71 Z2016 71),Z7119,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3335⟩,⟨⟨Z515,Z4948,Z515,Z515⟩,⟨Z1182,(R Z5723 u124 124),Z1182,Z1182⟩,⟨Z2248,Z7367,Z2248,Z2248⟩,Z3619⟩,⟨⟨Z646,Z5094,Z646,Z646⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6717,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2453 u127 127),Z7634,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4564,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z5364,Z899,Z899⟩,⟨Z1895,Z6912,Z1895,Z1895⟩,⟨Z2863,(R Z7849 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z341 7),Z4852,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1056,Z5474,Z1056,Z1056⟩,⟨Z2059,Z7176,Z2059,Z2059⟩,Z3388⟩,⟨⟨Z546,Z4971,Z546,Z546⟩,⟨Z1224,Z5754,Z1224,Z1224⟩,⟨Z2275,Z7441,Z2275,Z2275⟩,Z3716⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5163 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6756,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u57 Z2509 57),Z7701,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4702 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z945,Z5383,Z945,Z945⟩,⟨Z1924,Z6985,Z1924,Z1924⟩,(R u128 Z2912 128)⟩,⟨⟨(R u1 Z389 1),(R Z4874 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5495,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2154 46),Z7237,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3488⟩,⟨⟨(R u28 Z566 28),Z5036,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5780,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7470,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3786⟩,⟨⟨(R u71 Z736 71),(R Z5206 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z6816 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7730 u52 52),Z2632,Z2632⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4299,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,Z5285,Z799,Z799⟩,⟨Z1802,Z6869,Z1802,Z1802⟩,⟨(R (R Z2717 u100 100) u124 124),Z7799,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z306 7),Z4784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z982,Z5408,Z982,Z982⟩,⟨(R u7 Z1986 7),Z7048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z482,Z4931,Z482,Z482⟩,⟨(R u7 Z1149 7),Z5581,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z7275,Z2233,Z2233⟩,Z3564⟩,⟨⟨Z620,Z5079,Z620,Z620⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5845 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2428,(R Z7586 u52 52),Z2428,Z2428⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4363 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u89 (R u65 Z854 65) 89),Z5323,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u36 Z1831 36),Z6894,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2827 63),Z7827,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1020 u92 92),Z5457,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2022 71),(R Z7126 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨Z522,Z4955,Z522,Z522⟩,⟨Z1195,Z5728,Z1195,Z1195⟩,⟨Z2252,(R Z7375 u52 52),Z2252,Z2252⟩,Z3649⟩,⟨⟨Z651,Z5098,Z651,Z651⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6725,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2472,Z7654,Z2472,Z2472⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R Z4584 u124 124),Z141,Z141⟩,⟨Z908,Z5368,Z908,Z908⟩,⟨Z1900,Z6937,Z1900,Z1900⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z361 71),(R Z4857 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1070,Z5478,Z1070,Z1070⟩,⟨Z2076,Z7194,Z2076,Z2076⟩,Z3425⟩,⟨⟨Z551,Z5005,Z551,Z551⟩,⟨Z1231,Z5761,Z1231,Z1231⟩,⟨(R (R Z2292 u100 100) u124 124),Z7454,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3742⟩,⟨⟨Z705,(R Z5181 u124 124),Z705,Z705⟩,⟨(R (R Z1601 u96 96) u127 127),Z6761,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2560,Z7707,Z2560,Z2560⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4724 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z952,Z5387,Z952,Z952⟩,⟨(R u46 Z1933 46),Z6991,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u128 Z2922 128)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R Z4887 u124 124),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1114,Z5500,Z1114,Z1114⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z7243,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3500⟩,⟨⟨Z577,(R Z5045 u124 124),Z577,Z577⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),(R Z5786 u124 124),(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7479,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3803⟩,⟨⟨(R u71 Z745 71),Z5218,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6849,Z1712,Z1712⟩,⟨(R Z2638 u52 52),Z7771,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4308 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z808 u96 96),(R Z5301 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1813 u100 100),Z6878,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7808,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4790,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z999,(R Z5413 u124 124),Z999,Z999⟩,⟨(R u7 Z1993 7),Z7061,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z490 u66 66),Z4937,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u71 Z1165 71),Z5710,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2240 u123 123),Z7287,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3591⟩,⟨⟨Z628,Z5083,Z628,Z628⟩,⟨(R u28 Z1404 28),(R Z5858 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2434,Z7601,Z2434,Z2434⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4414 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z879,Z5330,Z879,Z879⟩,⟨(R (R u36 Z1841 36) u52 52),Z6898,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u63 Z2836 63),(R Z7832 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4809,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,Z5464,Z1032,Z1032⟩,⟨(R u36 Z2036 36),(R Z7150 u52 52),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3373⟩,⟨⟨Z529,Z4959,Z529,Z529⟩,⟨Z1201,(R Z5736 u124 124),Z1201,Z1201⟩,⟨(R u36 Z2257 36),Z7419,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3658⟩,⟨⟨Z657,(R Z5113 u124 124),Z657,Z657⟩,⟨(R u89 Z1484 89),Z6733,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R u128 Z2488 128),Z7672,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3988⟩⟩,⟨⟨⟨Z184,Z4624,Z184,Z184⟩,⟨(R Z915 u66 66),Z5374,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1909,(R Z6944 u52 52),Z1909,Z1909⟩,Z2888⟩,⟨⟨(R u71 Z365 71),Z4862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1075,Z5485,Z1075,Z1075⟩,⟨(R Z2081 u100 100),Z7199,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3443⟩,⟨⟨Z555,Z5014,Z555,Z555⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5765,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u46 Z2299 46),(R Z7459 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3763⟩,⟨⟨(R u7 Z714 7),Z5193,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),Z6785,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7716 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4113 u124 124)⟩⟩,⟨⟨⟨Z270,Z4742,Z270,Z270⟩,⟨Z966,Z5392,Z966,Z966⟩,⟨Z1951,(R Z7007 u52 52),Z1951,Z1951⟩,(R u57 Z2939 57)⟩,⟨⟨Z440,(R Z4901 u124 124),Z440,Z440⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5506 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2190,Z7258,Z2190,Z2190⟩,Z3506⟩,⟨⟨Z585,(R Z5052 u124 124),Z585,Z585⟩,⟨(R u28 Z1346 28),(R Z5800 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7508,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3824⟩,⟨⟨(R u71 Z751 71),Z5228,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1726 36),Z6855,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2658,Z7777,Z2658,Z2658⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4338,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z5313,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z6885,Z1817,Z1817⟩,⟨Z2761,Z7812,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),Z4794,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1006,Z5423,Z1006,Z1006⟩,⟨(R u71 Z2007 71),Z7077,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨Z499,Z4944,Z499,Z499⟩,⟨(R u71 Z1172 71),Z5714,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2244 36),Z7299,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3613⟩,⟨⟨Z635,Z5088,Z635,Z635⟩,⟨(R u28 Z1409 28),(R Z5869 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2449,Z7608,Z2449,Z2449⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4528,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z891,Z5336,Z891,Z891⟩,⟨Z1879,Z6905,Z1879,Z1879⟩,⟨Z2854,Z7843,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z336 7),Z4817,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1050,Z5468,Z1050,Z1050⟩,⟨(R u36 Z2047 36),Z7167,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3382⟩,⟨⟨Z541,Z4963,Z541,Z541⟩,⟨Z1212,(R Z5745 u124 124),Z1212,Z1212⟩,⟨Z2261,Z7436,Z2261,Z2261⟩,Z3672⟩,⟨⟨Z680,Z5149,Z680,Z680⟩,⟨(R (R Z1497 u94 94) u125 125),Z6743,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2498,(R Z7685 u52 52),Z2498,Z2498⟩,Z4020⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4652,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z940,Z5378,Z940,Z940⟩,⟨Z1920,Z6978,Z1920,Z1920⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4869,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,Z5490,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z7204,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3452⟩,⟨⟨(R u28 Z562 28),(R Z5027 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 (R u89 Z1274 89) 121),(R Z5772 u124 124),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2336,Z7464,Z2336,Z2336⟩,Z3780⟩,⟨⟨(R u7 Z722 7),Z5201,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6790,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7726,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z4128⟩⟩,⟨⟨⟨Z289,Z4752,Z289,Z289⟩,⟨Z970,Z5397,Z970,Z970⟩,⟨(R (R Z1971 u110 110) u118 118),Z7021,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z459,Z4910,Z459,Z459⟩,⟨(R u7 Z1135 7),(R Z5540 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z7263 u52 52),Z2207,Z2207⟩,Z3525⟩,⟨⟨Z594,Z5063,Z594,Z594⟩,⟨(R u89 Z1378 89),(R Z5814 u124 124),(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2401,Z7531,Z2401,Z2401⟩,Z3828⟩,⟨⟨(R u32 Z774 32),Z5261,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1755,Z6859,Z1755,Z1755⟩,⟨(R Z2664 u123 123),(R Z7785 u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4296,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z791,(R Z5275 u124 124),Z791,Z791⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,⟨Z2705,Z7793,Z2705,Z2705⟩⟩,⟨⟨(R Z298 u66 66),Z4774,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z976,Z5403,Z976,Z976⟩,⟨Z1977,Z7033,Z1977,Z1977⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z476,(R Z4919 u124 124),Z476,Z476⟩,⟨(R u7 Z1145 7),(R Z5570 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,Z7268,Z2220,Z2220⟩,Z3545⟩,⟨⟨Z599,Z5074,Z599,Z599⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5833 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u63 Z2418 63),Z7561,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4356,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5320,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u36 Z1825 36),Z6890,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2771 u113 113) u125 125),Z7824,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4802,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1017 u92 92),Z5454,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2018 71),Z7120,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3341⟩,⟨⟨Z517,Z4949,Z517,Z517⟩,⟨(R u32 Z1191 32),Z5725,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2249,(R Z7368 u52 52),Z2249,Z2249⟩,Z3620⟩,⟨⟨Z647,Z5095,Z647,Z647⟩,⟨(R u28 Z1414 28),Z6719,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2454,Z7636,Z2454,Z2454⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z901,Z5365,Z901,Z901⟩,⟨Z1897,Z6923,Z1897,Z1897⟩,⟨Z2864,(R Z7851 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z342 7),Z4853,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,Z5475,Z1058,Z1058⟩,⟨Z2070,Z7179,Z2070,Z2070⟩,Z3390⟩,⟨⟨Z547,Z4976,Z547,Z547⟩,⟨Z1227,Z5755,Z1227,Z1227⟩,⟨Z2281,(R Z7442 u52 52),Z2281,Z2281⟩,Z3719⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5165,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z6757,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2512 57),Z7702,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4062⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4704 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z947,Z5384,Z947,Z947⟩,⟨Z1925,Z6987,Z1925,Z1925⟩,(R u128 Z2913 128)⟩,⟨⟨(R u1 Z398 1),Z4876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,Z5496,Z1103,Z1103⟩,⟨(R Z2160 u58 58),Z7239,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3489⟩,⟨⟨Z573,(R Z5040 u124 124),Z573,Z573⟩,⟨(R u89 Z1282 89),(R Z5781 u124 124),(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7472 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3787⟩,⟨⟨(R u71 Z739 71),Z5208,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z6818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z7732 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4300,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,(R Z5290 u124 124),Z802,Z802⟩,⟨Z1803,Z6874,Z1803,Z1803⟩,⟨(R (R Z2718 u100 100) u124 124),Z7800,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z308 7),Z4785,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z984 28),Z5409,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z7049,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z485,Z4932,Z485,Z485⟩,⟨(R u71 Z1158 71),(R Z5582 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7277,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3566⟩,⟨⟨Z621,Z5080,Z621,Z621⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5848 u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2429,Z7597,Z2429,Z2429⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4364 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5324,Z864,Z864⟩,⟨(R u36 Z1833 36),Z6895,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2830 63),(R Z7828 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4806,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1021 u92 92),Z5458,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2023 71),Z7127,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355⟩,⟨⟨Z523,Z4956,Z523,Z523⟩,⟨(R u32 Z1197 32),Z5729,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u36 Z2253 36),Z7392,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3651⟩,⟨⟨Z652,(R Z5100 u124 124),Z652,Z652⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6726,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2485,Z7656,Z2485,Z2485⟩,Z3976⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4596,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z911 u66 66),Z5370,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1902,Z6938,Z1902,Z1902⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z362 71),Z4859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1072,(R Z5479 u124 124),Z1072,Z1072⟩,⟨(R Z2077 u100 100),Z7195,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3427⟩,⟨⟨(R u28 Z552 28),Z5006,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1232 u96 96),Z5762,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7456,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3754⟩,⟨⟨(R u7 Z707 7),(R Z5185 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6764,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2570,Z7708,Z2570,Z2570⟩,Z4092⟩⟩,⟨⟨⟨Z247,Z4735,Z247,Z247⟩,⟨Z958,(R Z5388 u124 124),Z958,Z958⟩,⟨Z1937,Z7001,Z1937,Z1937⟩,Z2923⟩,⟨⟨(R u65 Z424 65),(R Z4892 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1123 u94 94),(R Z5501 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7246 u52 52),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3501⟩,⟨⟨Z579,Z5047,Z579,Z579⟩,⟨(R u89 Z1322 89),Z5791,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7482,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3805⟩,⟨⟨(R u71 Z746 71),(R Z5220 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1715 36),Z6851,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2645,Z7772,Z2645,Z2645⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4316,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z809 u96 96),(R Z5305 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1814 u100 100),(R Z6879 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7809,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4791,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1000,(R Z5415 u124 124),Z1000,Z1000⟩,⟨(R u7 Z1995 7),Z7073,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z491 u66 66),Z4941,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1167 71),Z5711,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2241 u105 105) u123 123),(R Z7288 u52 52),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3593⟩,⟨⟨Z629,Z5084,Z629,Z629⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5860 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2438,Z7602,Z2438,Z2438⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4416 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z5333,Z882,Z882⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z6899 u52 52),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u63 Z2839 63),Z7833,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4810,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1044,Z5465,Z1044,Z1044⟩,⟨(R u36 Z2041 36),Z7153,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3375⟩,⟨⟨Z535,Z4960,Z535,Z535⟩,⟨(R u32 Z1202 32),Z5739,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2258,Z7423,Z2258,Z2258⟩,Z3661⟩,⟨⟨Z663,Z5138,Z663,Z663⟩,⟨(R u89 Z1485 89),Z6739,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨Z2489,Z7682,Z2489,Z2489⟩,Z3990⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4628,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z916 u66 66),Z5375,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1911,Z6950,Z1911,Z1911⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4864,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1076,(R Z5486 u124 124),Z1076,Z1076⟩,⟨(R Z2082 u100 100),(R Z7200 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3445⟩,⟨⟨(R u28 Z556 28),Z5015,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 (R u89 Z1268 89) 121),(R Z5766 u124 124),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R u46 Z2304 46),Z7460,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3775⟩,⟨⟨(R u7 Z716 7),Z5197,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6786,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7717,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨Z271,Z4743,Z271,Z271⟩,⟨Z967,Z5393,Z967,Z967⟩,⟨Z1954,Z7009,Z1954,Z1954⟩,(R u57 Z2945 57)⟩,⟨⟨Z452,Z4904,Z452,Z452⟩,⟨(R (R Z1128 u94 94) u118 118),Z5534,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2194,Z7260,Z2194,Z2194⟩,Z3519⟩,⟨⟨Z587,(R Z5054 u124 124),Z587,Z587⟩,⟨(R u28 Z1347 28),(R Z5805 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7513,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3825⟩,⟨⟨Z754,(R Z5233 u124 124),Z754,Z754⟩,⟨Z1743,Z6856,Z1743,Z1743⟩,⟨(R (R Z2660 u113 113) u123 123),Z7778,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4340,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z5316,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),Z6886,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7813 u52 52),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4795,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1008,Z5425,Z1008,Z1008⟩,⟨(R u71 Z2010 71),(R Z7080 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3322⟩,⟨⟨Z500,Z4945,Z500,Z500⟩,⟨(R u71 Z1174 71),(R Z5715 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z7300,Z2245,Z2245⟩,Z3614⟩,⟨⟨Z638,Z5091,Z638,Z638⟩,⟨(R u28 Z1410 28),Z6713,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2450 u127 127),Z7623,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4548 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z5337,Z892,Z892⟩,⟨Z1885,Z6906,Z1885,Z1885⟩,⟨Z2855,(R Z7844 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z337 7),(R Z4824 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1051,Z5469,Z1051,Z1051⟩,⟨(R u36 Z2049 36),(R Z7168 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3384⟩,⟨⟨Z543,(R Z4964 u124 124),Z543,Z543⟩,⟨Z1215,Z5747,Z1215,Z1215⟩,⟨(R u36 Z2262 36),Z7437,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3696⟩,⟨⟨Z683,Z5150,Z683,Z683⟩,⟨Z1553,Z6744,Z1553,Z1553⟩,⟨(R u128 Z2499 128),Z7697,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4666 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,Z5379,Z941,Z941⟩,⟨Z1921,Z6981,Z1921,Z1921⟩,(R u128 Z2909 128)⟩,⟨⟨(R u71 Z370 71),Z4870,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,Z5491,Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z7223,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3469⟩,⟨⟨(R u28 Z563 28),Z5029,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5776,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7466 u52 52),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3782⟩,⟨⟨(R u7 Z723 7),Z5202,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6794,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7727,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z4130⟩⟩,⟨⟨⟨Z293,Z4753,Z293,Z293⟩,⟨Z971,Z5398,Z971,Z971⟩,⟨(R Z1973 u118 118),Z7027,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨Z467,Z4911,Z467,Z467⟩,⟨(R u7 Z1137 7),Z5543,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z7264,Z2210,Z2210⟩,Z3527⟩,⟨⟨(R Z595 u92 92),Z5065,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u89 Z1379 89),Z5818,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2402,Z7535,Z2402,Z2402⟩,Z3829⟩,⟨⟨(R u32 Z777 32),(R Z5266 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6860,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7787,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z4284⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33871 ok33871)
