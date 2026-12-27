import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s41041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 891809487940616224) (lf 57349)) (node (lf 1297071879269580816) (lf 1053968763756265483) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115624272048) (lf 1026943873228505152) (lf 106115624272048) (lf 106115624272048)) (node (lf 55531981545509) (lf 8191029983444245594120) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 79791760533807327459983364) (lf 3457381) (lf 1071957877524906022) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 8855401009271242670104) (lf 12416589989) (lf 12416589989)) (node (lf 12101460473106039095364) (lf 136354476015736) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726061) (lf 909828288926007304) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 1053925882802143243) (lf 1071975470918910040) (lf 11879456909)) (node (lf 62126769446959) (lf 1026943871886327852) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948497) (lf 1103489670777962516) (lf 16174948497) (lf 16174948497)) (node (lf 2007219) (lf 999900281742016524) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768329) (lf 1080969471201902603) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841239) (lf 981890284097372214) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 134703463465030) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 101165136347158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204357) (lf 3277119) (lf 972885277557686304) (lf 1204357)) (node (lf 1351717) (lf 7895981166252251250712) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1026938369496236104) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 855758700152094728) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 882806693443436586) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 8855473066865280729112) (lf 15772000427) (lf 15772000427)) (node (lf 14027415749) (lf 1080990369439416422) (lf 14027415749) (lf 14027415749)) (node (lf 7449960551) (lf 8191237149027105013768) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403094675) (lf 1116987274648551468) (lf 8191291225207982391364) (lf 10403094675)) (node (lf 106114751766673) (lf 8633895980591412068404) (lf 106114751766673) (lf 106114751766673)) (node (lf 679957) (lf 1103478676064174106) (lf 679957) (lf 679957)) (node (lf 974951) (lf 7674521155976508391444) (lf 974951) (lf 974951))) (node (node (lf 119309428007061) (lf 136348502523976) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 1008923976489680950) (lf 12416639129) (lf 12416639129)) (node (lf 122060489179290) (lf 1103500669249847366) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244301) (lf 7674611229068567592982) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 8781442902787499622436) (lf 1409359877)) (node (lf 125906229436579) (lf 8855247886883911794712) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543813) (lf 1035953265466703944) (lf 15369543813) (lf 15369543813)) (node (lf 16175128805) (lf 7969732104954111623176) (lf 16175128805) (lf 16175128805))) (node (node (lf 385031) (lf 3539321) (lf 8191237171017337569328) (lf 385031)) (node (lf 97318390292621) (lf 8412535047308448284716) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 134699301470216) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913600174) (lf 5534689831825006821388) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10268876933) (lf 1116991672695062580) (lf 10268876933) (lf 10268876933)) (node (lf 1499315) (lf 1053941275965325364) (lf 1499315) (lf 1499315)) (node (lf 103367511432038939215151126) (lf 1103490771363348516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 7231871355800711905300) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698143899) (lf 126458467762187) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 1117015865104990262) (lf 12819194011) (lf 12819194011)) (node (lf 1008928926708908190) (lf 828739306377019400) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408153) (lf 8191237156723686408214) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 7969903257133114802212) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 8486367048604578218008) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 1026943874704900182) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 7305676339897124077576) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433759) (lf 125353386082315) (lf 936856486981271620) (lf 1433759)) (node (lf 4228243495) (lf 1035922479140896812) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1103473177566429196) (lf 14966972615) (lf 14966972615)) (node (lf 16175177937) (lf 882782497342226444) (lf 16175177937) (lf 16175177937))) (node (node (lf 100615582834835) (lf 1116992771199516683) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 1026943872423198772) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 134702523826218) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 8191237155624174780436) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228112407) (lf 128657893703691) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 1053947873035092032) (lf 12953575607) (lf 12953575607)) (node (lf 6778806307) (lf 7305577260705321746440) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 7969903251635556663322) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548869) (lf 3375413) (lf 107764488110112) (lf 548869)) (node (lf 6644080675) (lf 1117019159478976523) (lf 6644080675) (lf 6644080675)) (node (lf 140750441873584) (lf 8486529200181396406336) (lf 140750441873584) (lf 140750441873584)) (node (lf 1603336999258325028) (lf 6125012661583527231496) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10268844169) (lf 3424615) (lf 8191237165519779430438) (lf 10268844169)) (node (lf 1351817) (lf 1053962169773539352) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 1117018066544164964) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 1071957875511640072) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 810742499986800684) (lf 7453376422963449479230) (lf 14027202705)) (node (lf 62126769446929) (lf 8634103141776224976940) (lf 62126769446929) (lf 62126769446929)) (node (lf 712787) (lf 1103503964429336596) (lf 712787) (lf 712787)) (node (lf 1859795) (lf 8191237151226128269324) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 117656804573256) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925158) (lf 8633941017687197483062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930329) (lf 134705074077790) (lf 136904298930329) (lf 136904298930329)) (node (lf 3482023) (lf 936831191234117654) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3408193) (lf 972886377069330464) (lf 1204359)) (node (lf 55528894341157) (lf 8486276976612030644248) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1117010363385823304) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 936823494652723208) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9731940485) (lf 3539313) (lf 7969876238833885413418) (lf 9731940485)) (node (lf 8633859947400709554314) (lf 9150666008041444212760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906463885) (lf 8634112179761805312100) (lf 15906463885) (lf 15906463885)) (node (lf 7449960495) (lf 7969885227341442498568) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 963869285364187188) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 16174686353) (lf 7896071253637961613364) (lf 16174686353) (lf 16174686353)) (node (lf 5973254165) (lf 134701985955872) (lf 5973254165) (lf 5973254165)) (node (lf 7986798647) (lf 792714901499150356) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822186296669536392) (lf 1026938371845161046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 8855401025763917086774) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054815) (lf 1103500669518282826) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 936849888569327652) (lf 2483134469)) (node (lf 12148056197) (lf 981884784525885464) (lf 12148056197) (lf 12148056197)) (node (lf 56629748359235) (lf 1053968763756265544) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974503) (lf 6494001586253917896712) (lf 1974503) (lf 1974503))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 7969885249331675054128) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 9150404810258172526636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1103478674856214536) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 7305577262904345001996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 100064618414134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 1008923976355463220) (lf 1466515) (lf 1466515)) (node (lf 119311441748119) (lf 1103503965503078436) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 7231916391796985692180) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261716) (lf 131956025982987) (lf 1261716) (lf 1261716)) (node (lf 12752076954) (lf 9150611981338590085174) (lf 12752076954) (lf 12752076954)) (node (lf 141302345490649) (lf 7969624018563054534664) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244315) (lf 7969885235038023893014) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3408215) (lf 8781623046772594769956) (lf 73735)) (node (lf 88859811120685952352403462) (lf 963853888912949272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 8486529212276024311894) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130307900137643) (lf 828759097586614280) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187857) (lf 136348502523915) (lf 909835988728627270) (lf 1187857)) (node (lf 11879702695) (lf 981902378054369324) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1103489670241091596) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 972854491231813644) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782161559) (lf 963875882433953856) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579116744491030) (lf 8486529193584326639668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061472918) (lf 1103503965905731626) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018081) (lf 8191246162823429537812) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 136354475335800) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1008923977160769600) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181459491) (lf 8191020976244990836744) (lf 7181459491) (lf 7181459491)) (node (lf 3326247) (lf 101166075904032) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 118759604551712) (lf 286731)) (node (lf 11476967587) (lf 1117021359509012586) (lf 11476967587) (lf 11476967587)) (node (lf 5570601027) (lf 8634112159970596012096) (lf 5570601027) (lf 5570601027)) (node (lf 15369789605) (lf 7231817306008113594376) (lf 15369789605) (lf 15369789605))) (node (node (lf 221195) (lf 3441003) (lf 7969885243834116915238) (lf 221195)) (node (lf 828759099600830600) (lf 1053965468308422680) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698537163) (lf 1080992568060018794) (lf 14698537163) (lf 14698537163)) (node (lf 62129856929895) (lf 7674701293364533772296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 963864887317676076) (lf 7969903271426765963326) (lf 1812111379)) (node (lf 11879702701) (lf 8855491092258906521644) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 1103478675795738646) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 8191327223218675843084) (lf 2040053) (lf 2040053))) (node (node (lf 10330573011789929414664) (lf 15032975367) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 119858981830710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006220952) (lf 1103496270666399806) (lf 136354006220952) (lf 136354006220952)) (node (lf 3178761) (lf 7305649325995941199894) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3547567) (lf 972891874627551264) (lf 1335435)) (node (lf 10773348923200854310916) (lf 7084360455804573614104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899512387) (lf 128657491050568) (lf 4899512387) (lf 4899512387)) (node (lf 16577847527) (lf 6125057697579801018376) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 3506547) (lf 882806693846089776) (lf 11610988677)) (node (lf 24741897609229) (lf 8412526040109193527340) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906414733) (lf 9150639028225121796196) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090855) (lf 7969903241739952013320) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220629) (lf 1026919680147488820) (lf 8191327257303536304202) (lf 1220629)) (node (lf 3691421747) (lf 8633941016587685855284) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 134704133701664) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 936830091722489876) (lf 16712130743) (lf 16712130743))) (node (node (lf 1270031589404983306) (lf 1035945568885194763) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136901614280857) (lf 1035947773277290550) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025195679) (lf 1103503968992739416) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 125906229502117) (lf 8633895965198249279512) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 1117021358502264904) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040049) (lf 7305658325498614562824) (lf 2040049) (lf 2040049))) (node (node (lf 1433745) (lf 3473791) (lf 8191327243009885143088) (lf 1433745)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1103490769484300296) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 7305586270103599759372) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 30238650343447) (lf 123157517230134) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 8855401024664405458996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415303) (lf 1103486373450989606) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711884985) (lf 7969786154746709934100) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302559) (lf 136354072715384) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 8855491097756464660534) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958062288) (lf 5682263782215928414216) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244321) (lf 8191291199919214952470) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122439) (lf 3244383) (lf 8191147093527231856678) (lf 1122439)) (node (lf 12282355879) (lf 1035911484024619032) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 8634112172065223917654) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 7453277314084833198088) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 83571943997464) (lf 1071965575314260038) (lf 5435957261)) (node (lf 12819226795) (lf 8855401020266358947884) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540187664) (lf 1103503963892465676) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 7453232280287582666764) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 123158188318784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503480342) (lf 8634112153373526245428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901719) (lf 1103490772168654896) (lf 8120901719) (lf 8120901719)) (node (lf 17248821441) (lf 7969930269934786052116) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 1053967666190827620) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 8855401031261475225664) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 792724797103849504) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3424567) (lf 936853181466918944) (lf 548899)) (node (lf 12013854883) (lf 6641602569237720039448) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 9150639008433912496192) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 738665108095631368) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269899) (lf 3285391) (lf 7969930279830390702118) (lf 1269899)) (node (lf 10994736874783047434250) (lf 8634103130781108699160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15772377291) (lf 1053967672163516516) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 7305793433487435923464) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 1026915282100977708) (lf 7969885260326791331908) (lf 3422740499)) (node (lf 132504104607919) (lf 7896026217641687826484) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 1103496267982045206) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 6493929535256949604372) (lf 991351) (lf 991351))) (node (node (lf 119307280507029) (lf 126450682888203) (lf 119307280507029) (lf 119307280507029)) (node (lf 136901614297269) (lf 1053942375476953142) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 1103503967650562116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 7231871356900223533078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3227975) (lf 828753601907441700) (lf 1597603)) (node (lf 12148056227) (lf 1008905282778464280) (lf 12148056227) (lf 12148056227)) (node (lf 55530236715013) (lf 126458870415432) (lf 55530236715013) (lf 55530236715013)) (node (lf 16577781927) (lf 7010501413119470108680) (lf 16577781927) (lf 16577781927))) (node (node (lf 139271) (lf 3424633) (lf 1071957878195994672) (lf 139271)) (node (lf 1351106279510458380) (lf 819749695013699628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129755929673868) (lf 9150666053121420951658) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407411994799) (lf 8191291192222633558024) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3556941829) (lf 1053941275965161483) (lf 3556941829) (lf 3556941829)) (node (lf 12282405043) (lf 119858847612980) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 1103478676735262756) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117028512710705334) (lf 7305649324896429572116) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14698143899) (lf 125358956118023) (lf 14698143899) (lf 14698143899)) (node (lf 16711622809) (lf 1026943872557416502) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 5534653800828964536328) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227927) (lf 1071957876451164182) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 7453376408669798318116) (lf 13221568645)) (node (lf 1368103) (lf 7896071238244798824472) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1035947775424774230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 105562176487435) (lf 936853188446388286) (lf 1695883)) (node (lf 7449485359) (lf 963864884029227052) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1103503963624030216) (lf 16040730831) (lf 16040730831)) (node (lf 16175194289) (lf 738667307118886924) (lf 16175194289) (lf 16175194289))) (node (node (lf 84022336846697872777953286) (lf 1053942375476805639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 1035947773143072820) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631447) (lf 1103496269055787046) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007277) (lf 7674701299961603538964) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 126458870685798) (lf 6375612447) (lf 6375612447)) (node (lf 4362592287) (lf 119859652919360) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 6493920521460625080328) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 828753601236353050) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3514795) (lf 909828290939273254) (lf 1122313)) (node (lf 1368229) (lf 981902376712192024) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 125359359737956) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062978719843958954) (lf 8781442887394336833544) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288604689) (lf 1026904286984699928) (lf 972891881070067792) (lf 3288604689)) (node (lf 16040583343) (lf 1035947772606201900) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 1103473178103300116) (lf 16174948559) (lf 16174948559)) (node (lf 1666396739890462770) (lf 8191147079233580695564) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1253401) (lf 1035933474257109003) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 9150639001836842729524) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882073) (lf 1103503966308384816) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 6125012669280108625942) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836638023696) (lf 1080989262411497483) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 175926222913568) (lf 1035947773948379200) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 7231799291609604079624) (lf 15772442819) (lf 15772442819)) (node (lf 3440941) (lf 936839987327189024) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 936845484885409824) (lf 90117)) (node (lf 1335331) (lf 1080990361923141639) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 1035951072483262528) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 195719848542276) (lf 8781325793804024987656) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9740205138888510980100) (lf 3506533) (lf 7305793449980110340134) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 9150548914451132366872) (lf 11879620745) (lf 11879620745)) (node (lf 12101460469257547055112) (lf 1035953273251348580) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175177957) (lf 936849886690279432) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 1080947482513244184) (lf 7305793463174249873470) (lf 14026940557)) (node (lf 35737416605713) (lf 1035951071141085228) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 1103490770289606676) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 1071957875780075532) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233367) (lf 1116998269764829248) (lf 48930482233367) (lf 48930482233367)) (node (lf 100617327796375) (lf 1008911881861595190) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 134703731900490) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326211) (lf 882787994900365334) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335429) (lf 3309887) (lf 999906875724562464) (lf 1335429)) (node (lf 29140078338083) (lf 981879286967664664) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 1035945568885194824) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 882780298318970888) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1206973497100812292) (lf 3441009) (lf 891813892698193962) (lf 1206973497100812292)) (node (lf 11745452195) (lf 9150620972045170425880) (lf 11745452195) (lf 11745452195)) (node (lf 15906513099) (lf 1117019166458445926) (lf 15906513099) (lf 15906513099)) (node (lf 61030076833871) (lf 8781532959386884407304) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 8191327254005001420868) (lf 12013707411)) (node (lf 132504104607917) (lf 8855256909476329340980) (lf 132504104607917) (lf 132504104607917)) (node (lf 5570600981) (lf 1103489671180615706) (lf 5570600981) (lf 5570600981)) (node (lf 974935) (lf 7969669061156398088212) (lf 974935) (lf 974935))) (node (node (lf 828746454143238280) (lf 136347495497739) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622839) (lf 8412679167994082541622) (lf 16711622839) (lf 16711622839)) (node (lf 120410617757850) (lf 1103503967784779846) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 855785095276511268) (lf 2483101701)) (node (lf 12148121765) (lf 9150395792063801491480) (lf 12148121765) (lf 12148121765)) (node (lf 125357547602052) (lf 1053967664244621384) (lf 125357547602052) (lf 125357547602052)) (node (lf 16711999717) (lf 8191093033839028895752) (lf 16711999717) (lf 16711999717))) (node (node (lf 385055) (lf 3187075) (lf 8781532981377116962864) (lf 385055)) (node (lf 95119232770189) (lf 8486322023603420708908) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1103472077786349576) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 666609712812425228) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12147957909) (lf 1116991671687872523) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 1080962874132201524) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1103492970386636836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25233924184) (lf 7305658332095684329492) (lf 25233924184) (lf 25233924184))) (node (node (lf 14698111123) (lf 128657491050507) (lf 14698111123) (lf 14698111123)) (node (lf 12013887643) (lf 8486529194683838267446) (lf 12013887643) (lf 12013887643)) (node (lf 1008928926440472734) (lf 7231754255613330292744) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490073) (lf 8781532967083465801750) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 7969930278730879074340) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 8633941001194523066392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963883583311200390) (lf 1035951073959657558) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407546245347) (lf 7453250292487068925960) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695903) (lf 126452897726475) (lf 972885284000301124) (lf 1695903)) (node (lf 7449468967) (lf 1053936877918814252) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1103478675124649996) (lf 16040714439) (lf 16040714439)) (node (lf 132507057660081) (lf 891789696731185164) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118207768879251) (lf 105557948628999) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 1053965470187470900) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 1103490771766001706) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 7453376399873705295892) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375596055) (lf 131956428636167) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 1080969471201968192) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 7453151213295266594824) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 7969930273233320935450) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286727) (lf 3391797) (lf 108863999754272) (lf 286727)) (node (lf 2886000675) (lf 1117019160754192486) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 8634103152771341254720) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 6493947543058389352456) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 684626317392527492) (lf 3457383) (lf 8781532975879558823974) (lf 684626317392527492)) (node (lf 1515697) (lf 1080983767537811480) (lf 1515697) (lf 1515697)) (node (lf 1486230763019452426) (lf 1053968771272491110) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 15906676909) (lf 7231979435594699227144) (lf 15906676909) (lf 15906676909))) (node (node (lf 936845489248239752) (lf 819749699241558060) (lf 7674737351848366751806) (lf 936845489248239752)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 680003) (lf 134700240994326) (lf 680003) (lf 680003)) (node (lf 1859763) (lf 7453376395475658784780) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 117653516124171) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 8855301946572114755638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007638) (lf 134706147819630) (lf 136354476007638) (lf 136354476007638)) (node (lf 3514795) (lf 972859988789952534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3440961) (lf 999907975236206624) (lf 1335431)) (node (lf 55528894275589) (lf 8633850929201975492632) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 15034171464) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 972852292208558088) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11611021453) (lf 3359091) (lf 7453376411968333201450) (lf 11611021453)) (node (lf 1417261) (lf 810742495758942252) (lf 1417261) (lf 1417261)) (node (lf 15906513093) (lf 8855473108646722584676) (lf 15906513093) (lf 15906513093)) (node (lf 7449927759) (lf 8191246156226359771144) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 119858847449099) (lf 8191327255104513048646) (lf 14161207443)) (node (lf 132504104607889) (lf 981890283963154484) (lf 132504104607889) (lf 132504104607889)) (node (lf 565269) (lf 16443179040) (lf 565269) (lf 565269)) (node (lf 7986667575) (lf 101165002129428) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667656) (lf 1026938369496236043) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 136902151184565) (lf 9150548930943806783542) (lf 136902151184565) (lf 136902151184565)) (node (lf 1576312102153994270) (lf 1103503968053215306) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211535) (lf 7969786155846221561878) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 972878685588357156) (lf 4630618117)) (node (lf 15369412773) (lf 1008906382290108440) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 1080990361923141704) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040039) (lf 828753600028393480) (lf 2040039) (lf 2040039))) (node (node (lf 1187979) (lf 3383707) (lf 8191246178216592326704) (lf 1187979)) (node (lf 1062946280693907596) (lf 864785691287486508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713616) (lf 7453151215494289850380) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1237015) (lf 100064886849590) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8412679166894570913844) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1103512761596231716) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249018073) (lf 7305703368091958116372) (lf 17249018073) (lf 17249018073))) (node (node (lf 1261708) (lf 131956026204272) (lf 1261708) (lf 1261708)) (node (lf 11946770586) (lf 8634112154473037873206) (lf 11946770586) (lf 11946770586)) (node (lf 141302345490641) (lf 8190984947447971807240) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3490135) (lf 828755801064947750) (lf 188423)) (node (lf 11745419427) (lf 119856968564760) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 8634103164865969160278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962059) (lf 7010555456314998652936) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 774702707851493400) (lf 936857586492899398) (lf 1140957193)) (node (lf 12819243183) (lf 8412679162496524402732) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 1103490769752735756) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464107209818288) (lf 8781388846397831544844) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782145171) (lf 119859652853767) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 8634103146174271488052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 134702523875376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018049) (lf 8781541973183208931348) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 136354475368568) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 8412679173491640680512) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 8781316786604770230280) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 882795691481792544) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 122058139484192) (lf 548875)) (node (lf 12013838499) (lf 1117021358502264843) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 8855473088855513284672) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 7305604282303086018568) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 3457387) (lf 8191246172719034187814) (lf 352267)) (node (lf 1400875) (lf 1080987066072694808) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 1117021365079048298) (lf 15772278987) (lf 15772278987)) (node (lf 7584211051) (lf 7969849198544423469064) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422724115) (lf 119858310512647) (lf 7969930293024530235454) (lf 3422724115)) (node (lf 106114751783085) (lf 9150638997438796218412) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 134702523662358) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 675621310113693716) (lf 2007269) (lf 2007269))) (node (node (lf 10330573015638421438472) (lf 15033491528) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288719541) (lf 123157516714038) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454570648) (lf 1103490773510832196) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211529) (lf 7674584207470803320854) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3195205) (lf 999913472794427424) (lf 1597579)) (node (lf 10773348927598900822020) (lf 810731500642664472) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530236715075) (lf 131956025983048) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911047) (lf 6272631650169745866760) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155205) (lf 3252619) (lf 891813893100847152) (lf 1155205)) (node (lf 26941055082509) (lf 8633886968994110799916) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376260) (lf 9150666049822886068324) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192090831) (lf 8191264170624869285896) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29138736029715) (lf 1035926877187244043) (lf 8191327260602071187536) (lf 29138736029715)) (node (lf 3557187619) (lf 8855301945472603127860) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 134704670638112) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 972858889278324756) (lf 16577781975) (lf 16577781975))) (node (node (lf 155033153003530) (lf 1080981567373705302) (lf 155033153003530) (lf 155033153003530)) (node (lf 12953526425) (lf 1053962171786805302) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162959) (lf 1103512765085892696) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 936849887629803542) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 125905692565637) (lf 8855256894083166552088) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687948871) (lf 1117024657037197384) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355549855972) (lf 7453232278088559411208) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1695889) (lf 3506559) (lf 8781623053369664536624) (lf 1695889)) (node (lf 3288719403) (lf 8633941012189639344172) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1103492968507588616) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 7674521151578461880332) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 47830836387863) (lf 123157516566539) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328347742228) (lf 9150548929844295155764) (lf 169328347742228) (lf 169328347742228)) (node (lf 119311441649815) (lf 1103489671985922086) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 936849887495585812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214846491) (lf 125359358771207) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 9150639002936354357302) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589668568) (lf 666607513789169672) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277089) (lf 8191327228716233981974) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3277151) (lf 855785095410728998) (lf 1237127)) (node (lf 15503646887) (lf 1053925882802536472) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 8855473100950141190230) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690250) (lf 7674638242969750470664) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731785) (lf 963853892201398296) (lf 936859785516154954) (lf 2214731785)) (node (lf 16040452267) (lf 9150548925446248644652) (lf 16040452267) (lf 16040452267)) (node (lf 1513271052884099088) (lf 1103512759985618956) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 811091) (lf 8191102043237306908684) (lf 811091) (lf 811091))) (node (node (lf 7896026202252887867526) (lf 1026926274868150283) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 8855473082258443518004) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 1103492971191943216) (lf 5973401625) (lf 5973401625)) (node (lf 1157561459784024256) (lf 8191291198819703324692) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 35736342749209) (lf 1053967664244621323) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356162593) (lf 9150548936441364922432) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 6493929528659879837704) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 101166210138144) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 891820483057057824) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 6715389545532692463640) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9150666030031676768320) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 747672307484590088) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3309935) (lf 8191327237512327004198) (lf 1400971)) (node (lf 11745468587) (lf 8855464059666025971736) (lf 11745468587) (lf 11745468587)) (node (lf 129207314800843) (lf 1080989269927788644) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897071) (lf 7453367386077380771848) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570224147) (lf 1026915279751708683) (lf 8781541999571487998020) (lf 5570224147)) (node (lf 12953460909) (lf 981884786404933684) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1103500666028621846) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 828744804740546580) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 128651921014856) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526455) (lf 1080963973643829302) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1103512763743715396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 8412526029114077249560) (lf 15369281699) (lf 15369281699)) (node (lf 6778560517) (lf 128657893703752) (lf 6778560517) (lf 6778560517)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959))) (node (node (lf 253969) (lf 3449251) (lf 7305793455477668479024) (lf 253969)) (node (lf 1351104630041640972) (lf 7896026213243641315372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129756332327052) (lf 1103458883646619656) (lf 129756332327052) (lf 129756332327052)) (node (lf 1080995317913796814) (lf 8781587002582412951560) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876947) (lf 1053941278180196404) (lf 10268876947) (lf 10268876947)) (node (lf 1482931) (lf 123157382496308) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 134702523777060) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 7674584206371291693076) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 125358956118027) (lf 1269907) (lf 1269907)) (node (lf 9150449853405433594008) (lf 1035951071812173878) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1008928926708973774) (lf 630578716770140168) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277079) (lf 7305793441184017317910) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 30239724199971) (lf 981890282084106264) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768159698950) (lf 1053962173934288982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 8781397851398063046664) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 117656804573195) (lf 972881985465417790) (lf 1302663)) (node (lf 3154468903) (lf 119858310742060) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103512759717183496) (lf 13893198023) (lf 13893198023)) (node (lf 141303419363537) (lf 747674506507845644) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517438318590189256710) (lf 1053942375476805643) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296319124) (lf 1053962171652587572) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 1103500667102363686) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181868268) (lf 7305793440084505690132) (lf 17181868268) (lf 17181868268))) (node (node (lf 2080595991) (lf 126458870415371) (lf 2080595991) (lf 2080595991)) (node (lf 4228309039) (lf 123158187802688) (lf 4228309039) (lf 4228309039)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 891813891624452122) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852209157) (lf 3375461) (lf 936849888703545382) (lf 40133852209157)) (node (lf 1450151) (lf 1008923974476415000) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 126458871365734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 855785093397463048) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436088337) (lf 1026904287253135384) (lf 999913478834339920) (lf 5436088337)) (node (lf 1450033) (lf 1053962171115716652) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1103478675661520916) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 891813890684928012) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768341) (lf 1053947873035026439) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 9150666023434607001652) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1103512762401538096) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 7453178242589612261398) (lf 3227907) (lf 3227907))) (node (node (lf 1297071879269629976) (lf 1117018060974129252) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115691389105) (lf 1053962172457893952) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 7305586267904576503816) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 972868784883023904) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 972874282441244704) (lf 155653)) (node (lf 2617548835) (lf 1080990361923141643) (lf 2617548835) (lf 2617548835)) (node (lf 140750441922744) (lf 1053965470992777280) (lf 140750441922744) (lf 140750441922744)) (node (lf 195719848542244) (lf 693629111553441800) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 9740205143287027277830) (lf 3539301) (lf 7674728331454972461094) (lf 9740205143287027277830)) (node (lf 1450149) (lf 123159933288472) (lf 1450149) (lf 1450149)) (node (lf 12101460473106039095304) (lf 1053967671760863332) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974509) (lf 972878683709308936) (lf 1974509) (lf 1974509))) (node (node (lf 11879456905) (lf 1116976279532273688) (lf 7674728344649111994430) (lf 11879456905)) (node (lf 62126769446957) (lf 1053965469650599980) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670224) (lf 1103496267847827476) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 7305793435686459179020) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 1116998268757737483) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322647) (lf 8412580088802280210486) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509721) (lf 134704134553680) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 891795194289324054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3350935) (lf 909835981346619424) (lf 1597573)) (node (lf 55528894275619) (lf 1008900884731887640) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 1053959967663112264) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 891787497707929608) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 936849888971980842) (lf 9887652990688889487364)) (node (lf 15772016811) (lf 8855491081263790243864) (lf 15772016811) (lf 15772016811)) (node (lf 14027415693) (lf 1080992568462671978) (lf 14027415693) (lf 14027415693)) (node (lf 61030076833839) (lf 7453376393276635529224) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 864790088797028363) (lf 8781623064364780814404) (lf 14161191059)) (node (lf 12953460881) (lf 9150404814656219037748) (lf 12953460881) (lf 12953460881)) (node (lf 729157) (lf 134701180551200) (lf 729157) (lf 729157)) (node (lf 974903) (lf 738671705165398036) (lf 974903) (lf 974903))) (node (node (lf 972861642219094152) (lf 136348770959432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136901614297241) (lf 8486466144289054965814) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1103512763877933126) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7231916392896497319958) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 882806693040783396) (lf 4630585349)) (node (lf 11611185285) (lf 7084369463003828371480) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1080989262411497544) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 8781388844198808289288) (lf 1892581) (lf 1892581))) (node (node (lf 647199) (lf 3219847) (lf 7453376415266868084784) (lf 647199)) (node (lf 130303739125901) (lf 8633895976193365557292) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 1103473177297993736) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 6124985642184786214924) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 99516071190661) (lf 864791188308672519) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 1116991671688036404) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 1103496268921569316) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130777) (lf 7674593213570546450452) (lf 16712130777) (lf 16712130777))) (node (node (lf 10403094669) (lf 131956025982983) (lf 10403094669) (lf 10403094669)) (node (lf 12752142506) (lf 8634103147273783115830) (lf 12752142506) (lf 12752142506)) (node (lf 1004422578034032798) (lf 7305541231908302716936) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162395) (lf 7453376400973216923670) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 8191291207615796346916) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 8855301930079440338968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 1053965472469172310) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 7674611221371986198536) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 128651921014795) (lf 999906881764573252) (lf 1695919)) (node (lf 7449600047) (lf 1080958476085690412) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 17248952529) (lf 909804095509102604) (lf 17248952529) (lf 17248952529))) (node (node (lf 100615985504407) (lf 105562176553024) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 1080987067951743028) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1103496269324222506) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 7674737328758622568468) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375858207) (lf 131956428824688) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 1116998268757803072) (lf 12953575583) (lf 12953575583)) (node (lf 6913024067) (lf 7674512142180183867400) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 747687700647411744) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 111063023042592) (lf 548871)) (node (lf 3422871587) (lf 1080992560946429959) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 8855464081656258527296) (lf 4765294659) (lf 4765294659)) (node (lf 15906676963) (lf 828747002958528520) (lf 15906676963) (lf 15906676963))) (node (node (lf 1138699) (lf 3359083) (lf 7453376409769309945894) (lf 1138699)) (node (lf 1450121) (lf 1117012564556840984) (lf 1450121) (lf 1450121)) (node (lf 12175328513094792527882) (lf 1080990369036763238) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941677) (lf 7305766411889671651336) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 864785690750451723) (lf 7969885257028256448574) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8855473077860397006892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 679955) (lf 1103472078725873686) (lf 679955) (lf 679955)) (node (lf 1728691) (lf 7969885229540465754124) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 14630838344) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 9150449851752004452406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687640) (lf 1103489673596534846) (lf 123159866687640) (lf 123159866687640)) (node (lf 3547567) (lf 1071939182068498454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3473729) (lf 936859778536783904) (lf 1597575)) (node (lf 10773132750418740527108) (lf 8855211858086892765208) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 125358956118088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 999873890375434248) (lf 16040911075) (lf 16040911075))) (node (node (lf 1187981) (lf 3391859) (lf 7969885246033140170794) (lf 1187981)) (node (lf 26941055131685) (lf 7896017206044386557996) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366541) (lf 9150621013826612281444) (lf 14027366541) (lf 14027366541)) (node (lf 7449927727) (lf 8781541966586139164680) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 119858848161844) (lf 8781623065464292442182) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 8412580087702768582708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257321074708) (lf 134703328296992) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16712130791) (lf 882786895388737556) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878684850651272) (lf 1035945568885194759) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416622745) (lf 123159933534262) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1103512764146368586) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244303) (lf 855785094336987158) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 1071957877390688292) (lf 2483200005)) (node (lf 15369281669) (lf 8412535036313332006936) (lf 15369281669) (lf 15369281669)) (node (lf 56630151028807) (lf 1117019159478976584) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974501) (lf 7010510420318724866056) (lf 1974501) (lf 1974501))) (node (node (lf 1187975) (lf 3408255) (lf 7969903263730184568880) (lf 1187975)) (node (lf 1062944631225090188) (lf 7896071249239915102252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 1103486371437723656) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 7674512144379207122956) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 30238247673875) (lf 119858982346806) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856932) (lf 8486466143189543338036) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804653084887) (lf 1103478676869480486) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018041) (lf 7453277320681902964756) (lf 17249018041) (lf 17249018041))) (node (node (lf 10335977612) (lf 136354072682616) (lf 10335977612) (lf 10335977612)) (node (lf 104465551409306) (lf 8855473083357955145782) (lf 104465551409306) (lf 104465551409306)) (node (lf 141302345441489) (lf 8781280757807751200776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178785) (lf 7674755344256643710998) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3162463) (lf 828759099599880230) (lf 319495)) (node (lf 12282290339) (lf 123155503448088) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 8855464093750886432854) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 7231916385199915925512) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 810731505138958360) (lf 972886383511928902) (lf 2214731789)) (node (lf 16040468655) (lf 8486466138791496826924) (lf 16040468655) (lf 16040468655)) (node (lf 62127843385361) (lf 1103496267310956556) (lf 62127843385361) (lf 62127843385361)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947))) (node (node (lf 118209782210711) (lf 119859652853771) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 8855464075059188760628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1103486374122078256) (lf 1777753) (lf 1777753)) (node (lf 17248952545) (lf 7674755343157132083220) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819095703) (lf 1035953265466703879) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 8486466149786613104704) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 675614713043927048) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 891802890870751264) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 130854232637472) (lf 286739)) (node (lf 15235063971) (lf 1117024658043895920) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 9150620994035402981440) (lf 5570617411) (lf 5570617411)) (node (lf 15906676933) (lf 7453178234893030866952) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 3539307) (lf 8781541983078813581350) (lf 614411)) (node (lf 10994466657705893576714) (lf 1117015863091724312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 1117024663613931632) (lf 14698504387) (lf 14698504387)) (node (lf 62129856929871) (lf 8191210127429340741640) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5570207763) (lf 119858310512651) (lf 7453376426261984362564) (lf 5570207763)) (node (lf 12953460911) (lf 9150666019036560490540) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 1103489670912180246) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 6051207677487115059220) (lf 2007221) (lf 2007221))) (node (node (lf 84122774184073) (lf 125353386082376) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 1026920777310076982) (lf 12416639157) (lf 12416639157)) (node (lf 136354476007576) (lf 1103496271069052996) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227913) (lf 7969732112650693017622) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3162439) (lf 999917870841004064) (lf 1335443)) (node (lf 10773348927599370608644) (lf 7896017195049270280216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 6778560579) (lf 136354072559688) (lf 6778560579) (lf 6778560579)) (node (lf 16040911015) (lf 6493992579054663139336) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988677) (lf 3375481) (lf 936849889374634032) (lf 11610988677)) (node (lf 11068262641749675245580) (lf 8855247897879028072492) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114362766885004) (lf 9150639029324633423974) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192090799) (lf 8781559980984648679432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941843) (lf 1053941275965161479) (lf 8781623070961850581072) (lf 3556941843)) (node (lf 3691405347) (lf 9150449850652492824628) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 134705073340448) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 6125057704176870785044) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270031589404983306) (lf 1117010364392734806) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711688377) (lf 1080983769551077430) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1103512765488545886) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162391) (lf 972878684648833046) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 8191237164420267802660) (lf 10000343173)) (node (lf 125906229436549) (lf 9150404799263056248856) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 123159933796438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 3539327) (lf 882809992917844030) (lf 1302667)) (node (lf 3288719399) (lf 8855301941074556616748) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1103496267042521096) (lf 14027448519) (lf 14027448519)) (node (lf 17248952559) (lf 7969669056758351577100) (lf 17248952559) (lf 17248952559))) (node (node (lf 47832447000599) (lf 1035927978913873974) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740181) (lf 123159933517876) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1103490771497566246) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105589) (lf 972878684514615316) (lf 2105589) (lf 2105589))) (node (node (lf 2214846487) (lf 125359359058020) (lf 2214846487) (lf 2214846487)) (node (lf 4362592311) (lf 9150666024534118629430) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668560) (lf 6051198663690790535176) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326241) (lf 747682203089240090) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1368199) (lf 3318163) (lf 882806693175001126) (lf 1368199)) (node (lf 127005875298467) (lf 1080947480969412632) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 9150621006130030886998) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690218) (lf 7969786148149640167432) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473609) (lf 119856969080856) (lf 972888582535184458) (lf 3288473609)) (node (lf 12819226791) (lf 123159933452332) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540187664) (lf 1103464382010146836) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 828755799320117260) (lf 811059) (lf 811059))) (node (node (lf 7896026205551489900678) (lf 1035933474257108999) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 9150620987438333214772) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1103496269726875696) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 8781587009179482718228) (lf 3162371) (lf 3162371))) (node (node (lf 35736342700049) (lf 1080989262411497479) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 123159933616192) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 828744803935240200) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 882796790993436704) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 909834881834975264) (lf 1106053)) (node (lf 15235113123) (lf 7084324427007554584600) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 119861129429064) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 792708304429383688) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1663115) (lf 3342703) (lf 7305703380186586021930) (lf 1663115)) (node (lf 11611234467) (lf 9150611964845915668504) (lf 11611234467) (lf 11611234467)) (node (lf 129207314768067) (lf 1117018066946818148) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211023) (lf 7674728314962298044424) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 1035922479140667403) (lf 7969903274725300846660) (lf 3422773267)) (node (lf 11879686289) (lf 1008906384169156660) (lf 11879686289) (lf 11879686289)) (node (lf 981902380672499858) (lf 1103503964563554326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 7231799298206673846292) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007063) (lf 131950455947336) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 1116992771199664182) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060489244874) (lf 1103492972668338246) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8781397866791225835556) (lf 1089541)) (node (lf 99517413499043) (lf 8486313005409049673752) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 131956428636232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 7305649318299359805448) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 3473785) (lf 7674728336952530599984) (lf 385041)) (node (lf 1351106279510409228) (lf 981884785868062764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796782) (lf 8191327221019652587528) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516071190675) (lf 1080962874132037639) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 1026919677798449204) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 1103486373316771876) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161176) (lf 6494001592850987663380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698111123) (lf 125358956437604) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 1053965470321688630) (lf 12819259563) (lf 12819259563)) (node (lf 8265145767599913156766) (lf 6124949611188743929864) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 7674728322658879438870) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 56628540137507) (lf 1008911879848329240) (lf 56628540137507) (lf 56628540137507)) (node (lf 118211393151171) (lf 1080983771698561110) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545429098538) (lf 6494019600652427411464) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 14630838283) (lf 999903583229689918) (lf 1433735)) (node (lf 4228243499) (lf 123156845625388) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 134699569905676) (lf 14966972619) (lf 14966972619)) (node (lf 141303419363505) (lf 792710503452639244) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84023517546408279848181766) (lf 1080963973643681803) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098977826827436180) (lf 1080983769416859700) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976533143) (lf 1103503965637296166) (lf 122609976533143) (lf 122609976533143)) (node (lf 7449862207) (lf 7674728321559367811092) (lf 7449862207) (lf 7449862207))) (node (node (lf 4228112411) (lf 128657893703687) (lf 4228112411) (lf 4228112411)) (node (lf 4228309023) (lf 1026926274868215872) (lf 4228309023) (lf 4228309023)) (node (lf 7181475939) (lf 7010429355525432049672) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 936849887898239002) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852274697) (lf 3391845) (lf 972878685722574886) (lf 40133852274697)) (node (lf 1515687) (lf 8412679151501408124952) (lf 1515687) (lf 1515687)) (node (lf 48933166948361) (lf 128657894621290) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 882806691161735176) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 1035911486239457304) (lf 1071971072872398928) (lf 5436219409)) (node (lf 35737416622125) (lf 1080983768879988780) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079633) (lf 134702523645972) (lf 16175079633) (lf 16175079633)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267))) (node (node (lf 13745439023113) (lf 1053947873035026443) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 864791188845625398) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 134702926594110) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 7674539171474529533974) (lf 3260675) (lf 3260675))) (node (node (lf 1297071879269629968) (lf 1117018059967332363) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 141300197744825) (lf 1080983770222166080) (lf 141300197744825) (lf 141300197744825)) (node (lf 8634112179769926238370) (lf 7674521149379438624776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 891806189405683744) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 104465953177632) (lf 286725)) (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 140750441922736) (lf 1117015865776078912) (lf 140750441922736) (lf 140750441922736)) (node (lf 1603336999258325028) (lf 6051225685288554807304) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10268778629) (lf 3359079) (lf 7969876236634862157862) (lf 10268778629)) (node (lf 1515685) (lf 1026940572009267224) (lf 1515685) (lf 1515685)) (node (lf 12101460473106039078920) (lf 1080989269525135460) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175177901) (lf 999900281473581064) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940553) (lf 1116976278524854283) (lf 7969876249829001691198) (lf 14026940553)) (node (lf 62125695672337) (lf 1117015864433901612) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1103500665894404116) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 7969876222341210996748) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 117653516124167) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 8486367065097252634678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043033) (lf 134704671424600) (lf 136903762043033) (lf 136903762043033)) (node (lf 3449251) (lf 909809593067241494) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 3375425) (lf 936857579513495584) (lf 1138823)) (node (lf 29140078338053) (lf 8412490000317058220056) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235342531) (lf 1080981565829988424) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 909801896485847048) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1206988890464952330) (lf 3482023) (lf 7305793452179133595690) (lf 1206988890464952330)) (node (lf 15771984035) (lf 9150638986443679940632) (lf 15771984035) (lf 15771984035)) (node (lf 13624713357) (lf 1117021365481701482) (lf 13624713357) (lf 13624713357)) (node (lf 7449960527) (lf 7674737322161552801800) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403111059) (lf 98965106786356) (lf 7969903275824812474438) (lf 10403111059)) (node (lf 16174817457) (lf 864790089333997620) (lf 16174817457) (lf 16174817457)) (node (lf 729109) (lf 134701314785312) (lf 729109) (lf 729109)) (node (lf 7986798679) (lf 747678904554356756) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684850667668) (lf 123159664713814) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526453) (lf 8634040096878999814198) (lf 12953526453) (lf 12953526453)) (node (lf 6376054863) (lf 1103496271471706186) (lf 6376054863) (lf 6376054863)) (node (lf 3326221) (lf 7305703369191469744150) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 891813892295540772) (lf 1409392645)) (node (lf 15369347237) (lf 819738699897421848) (lf 15369347237) (lf 15369347237)) (node (lf 47833655337027) (lf 1117018059967332424) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712081639) (lf 6272640657369000624136) (lf 16712081639) (lf 16712081639))) (node (node (lf 647215) (lf 3416479) (lf 7674737344151785357360) (lf 647215)) (node (lf 792728653582860428) (lf 8855256905078282829868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1103475376321282056) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 864791188308672523) (lf 12147925125) (lf 12147925125)) (node (lf 1466531) (lf 981902378591240244) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 1103500666968145956) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130745) (lf 8781397857995132813332) (lf 16712130745) (lf 16712130745))) (node (node (lf 10335977612) (lf 131956026171504) (lf 10335977612) (lf 10335977612)) (node (lf 12752142490) (lf 8855464076158700388406) (lf 12752142490) (lf 12752142490)) (node (lf 123710025179345) (lf 7453115184498247565320) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 7674737329858134196246) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3359063) (lf 8191327236412815376420) (lf 1105927)) (node (lf 10847144912193109417990) (lf 9150449835259330035736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575395639430) (lf 1117015867252473942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245291) (lf 8191120055436793167880) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7600842271574581133446) (lf 131950455947275) (lf 1071964475802632260) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1116987273641525292) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 1103486371706159116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16174948529) (lf 936825693675978764) (lf 16174948529) (lf 16174948529))) (node (node (lf 118208171548823) (lf 105557948629003) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 1117015864970772532) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1103500667370799146) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018097) (lf 7969885233938512265236) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579287) (lf 136354475212807) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 981902379396546624) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181459523) (lf 7969660047360073564168) (lf 7181459523) (lf 7181459523)) (node (lf 3309863) (lf 792723697592205344) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 114361557975072) (lf 155659)) (node (lf 6644097059) (lf 1080992560946429963) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 9150611986836148224064) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 7010456377123196321800) (lf 15369789637) (lf 15369789637))) (node (node (lf 106507) (lf 3391851) (lf 7674737338654227218470) (lf 106507)) (node (lf 1515657) (lf 1026943870544150552) (lf 1515657) (lf 1515657)) (node (lf 13893198019) (lf 1117019166055792742) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 7453340364479616499720) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 94567060275244) (lf 8191246185913173721150) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 9150620983040286703660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151171) (lf 1103473178237517846) (lf 5839151171) (lf 5839151171)) (node (lf 1108019663920054450) (lf 7969903243938975268876) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10330573015638421454868) (lf 14630322187) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651826838) (lf 963870381587365942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570648) (lf 1103490773108179006) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3383707) (lf 7231862349700968775702) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3522881) (lf 972888576092618784) (lf 1204363)) (node (lf 10773348927599370608674) (lf 9150359763266782461976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 126458467762248) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 1071931485487104008) (lf 15504007367) (lf 15504007367))) (node (node (lf 11611021453) (lf 3424627) (lf 7969903260431649685546) (lf 11611021453)) (node (lf 26941055131661) (lf 981883686356418604) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513037) (lf 8855491123045232099428) (lf 15906513037) (lf 15906513037)) (node (lf 110620845065368920025317422) (lf 7674755336560062316552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 123157383012404) (lf 8191291228506517274698) (lf 14161240211)) (node (lf 1466419) (lf 8486367063997741006900) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 134703462531104) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 891794094777696276) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1026940574022533174) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 1103500669920936016) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 7674701308757696561188) (lf 4630683653)) (node (lf 99517413499013) (lf 8486322012608304431128) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 1080992560946430024) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040037) (lf 7231871349203642138632) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 3441023) (lf 7969930285327948841008) (lf 1302673)) (node (lf 1062946280693858444) (lf 981890283426283564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 1103489669972656136) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792661942320) (lf 7231799293808627335180) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47830433718291) (lf 123157516566535) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856916) (lf 8634040095779488186420) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610110881943) (lf 134702523793446) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956054201) (lf 7674638249566820237332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1212556) (lf 136354072559627) (lf 1212556) (lf 1212556)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909264) (lf 5534689829625983565832) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211553) (lf 7969930271034297679894) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3211615) (lf 7305703377987562766374) (lf 581639)) (node (lf 15503515811) (lf 1026904284635660312) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 9150611998930776129622) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 7305703361494888349704) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 864774700399067160) (lf 999907981276201030) (lf 3288473613)) (node (lf 11745452199) (lf 8634040091381441675308) (lf 11745452199) (lf 11745452199)) (node (lf 1513254010252492816) (lf 1103500665357533196) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974931) (lf 7305658327697637818380) (lf 974931) (lf 974931))) (node (node (lf 6715326495144419672198) (lf 119859653468224) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 9150611980239078457396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401673) (lf 1103489672657010736) (lf 5973401673) (lf 5973401673)) (node (lf 17248952513) (lf 7969903248337021779988) (lf 17248952513) (lf 17248952513))) (node (node (lf 14966579351) (lf 1035953265466703883) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 8634040102376557953088) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 936838887815544864) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 891817184522125344) (lf 548883)) (node (lf 11476983971) (lf 1117024657037197323) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 8855491103254022799424) (lf 6644359235) (lf 6644359235)) (node (lf 15369543845) (lf 7674539163777948139528) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155211) (lf 3162479) (lf 8781559997477323096102) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 8486529178191163850776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246211) (lf 1035953273654001764) (lf 15772246211) (lf 15772246211)) (node (lf 62129856929839) (lf 8781505937789120135176) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 123156846141484) (lf 7674737355146901635140) (lf 1812127763)) (node (lf 16174686383) (lf 819754093060210740) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1103490770423824406) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 6124994653782087483412) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 126452897726536) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 1035927976699035702) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066955) (lf 1103500669115629636) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1071975465952673824) (lf 1597587)) (node (lf 11611185315) (lf 981883685014241304) (lf 11611185315) (lf 11611185315)) (node (lf 6778593349) (lf 125359358771272) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 828752500516749320) (lf 16577781959) (lf 16577781959))) (node (node (lf 1417357) (lf 3408249) (lf 972878686393663536) (lf 1417357)) (node (lf 1351106279510458404) (lf 7084369473998944649260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756332376204) (lf 9150666050922397696102) (lf 129756332376204) (lf 129756332376204)) (node (lf 131407411994831) (lf 7969930263337716285448) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3556974613) (lf 1053941277911760948) (lf 3556974613) (lf 3556974613)) (node (lf 3691405331) (lf 963869282075738164) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470487) (lf 1103473179177041956) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577650871) (lf 6493992585651732906004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302683) (lf 15034171527) (lf 1302683) (lf 1302683)) (node (lf 136902151184537) (lf 1117012566570106934) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245099727) (lf 5460866824533992112136) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3260753) (lf 8781532974780047196196) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 864774696171208728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1026940576170016854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 7969741112153366380552) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433739) (lf 83571943604235) (lf 891817192172601406) (lf 1433739)) (node (lf 4228259887) (lf 9150449846254446313516) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1103500665089097736) (lf 14966989007) (lf 14966989007)) (node (lf 16175194321) (lf 6272586616372495335436) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447049751) (lf 1035927976698888203) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 1026940573888315444) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1103492970520854566) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105581) (lf 1071957876316946452) (lf 2105581) (lf 2105581))) (node (node (lf 4228128799) (lf 125359359090788) (lf 4228128799) (lf 4228128799)) (node (lf 4362592303) (lf 963875879145504832) (lf 4362592303) (lf 4362592303)) (node (lf 140752589619408) (lf 6124985639985762959368) (lf 140752589619408) (lf 140752589619408)) (node (lf 3178789) (lf 101165404782618) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3342687) (lf 891813892429758502) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1116976278525247512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 8855491115348650704982) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 8191147077034557440008) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957257) (lf 123155503964184) (lf 1071967774337515594) (lf 5435957257)) (node (lf 16040452263) (lf 1026940573351444524) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 1103472078591655956) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 828759097855049740) (lf 679987) (lf 679987))) (node (node (lf 7896026205551422750854) (lf 1035933476472012864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 8855491096656953032756) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 1103500667773452336) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 8191327227616722354196) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808763408) (lf 1080989263955099748) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028256) (lf 1026940574693621824) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 7010438362724686807048) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 891803990382395424) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 936856480001851424) (lf 1138821)) (node (lf 8338730055520019054755) (lf 774702703623634968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 123159664312392) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 101164196823048) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155085) (lf 3375473) (lf 8191147095726255112234) (lf 1155085)) (node (lf 129204227498147) (lf 8634112137980363456536) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 1053968771675144294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 7969876220142187741192) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 1053936877918584843) (lf 7969930296323065118788) (lf 10134659219)) (node (lf 16174686381) (lf 8412535051706494795828) (lf 16174686381) (lf 16174686381)) (node (lf 680005) (lf 1103473178505953306) (lf 680005) (lf 680005)) (node (lf 8121147447) (lf 7305586274501646270484) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 131950724382792) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184567) (lf 981902378725457974) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244826) (lf 1103496271203270726) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7305676355290286866468) (lf 872488965)) (node (lf 125905692565667) (lf 8633886957998994522136) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 136354475212872) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 7674584199774221926408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 3506553) (lf 7969876242132420296752) (lf 647185)) (node (lf 97318390292645) (lf 1008906383632285740) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1103464381204840456) (lf 5436465227) (lf 5436465227)) (node (lf 8855513644349823500462) (lf 8781623031379431981064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147925139) (lf 1080962874132037643) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 1035926877187407924) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1103489671851704356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25233924214) (lf 828753600833699860) (lf 25233924214) (lf 25233924214))) (node (node (lf 1794203) (lf 126458468032614) (lf 1794203) (lf 1794203)) (node (lf 12819259547) (lf 1080987068085960758) (lf 12819259547) (lf 12819259547)) (node (lf 1008928926708973726) (lf 6493884492663606050824) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 7969876227838769135638) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 8191246171619522560036) (lf 13221601413)) (node (lf 56628540203047) (lf 8412580072309605793816) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 1117012568717590614) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 7231889363602151653384) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695879) (lf 15033491467) (lf 891820490707484740) (lf 1695879)) (node (lf 7449468971) (lf 1026915279751938092) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 132507191877809) (lf 101164465258508) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 1080963975456096310) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296204436) (lf 1117012566435889204) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653068439) (lf 1103512761730449446) (lf 135804653068439) (lf 135804653068439)) (node (lf 210014640652382) (lf 7969876226739257507860) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6375596059) (lf 128657893941354) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 1035933474257174592) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6778806339) (lf 7231790284410349322248) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 7453376403172240179226) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3424613) (lf 999900283486847014) (lf 9739988966106397196292)) (node (lf 1368201) (lf 8634040080386325397528) (lf 1368201) (lf 1368201)) (node (lf 48933703852041) (lf 131956429504624) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941739) (lf 891813890416492552) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 1053925882802143239) (lf 999917876880851032) (lf 9731940489)) (node (lf 62125695688749) (lf 1117012565899018284) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206673) (lf 1103486372243030036) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251))) (node (node (lf 48929945346069) (lf 1080969472745799744) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841255) (lf 7896071254737473241142) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 134703329247300) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 747680004065984534) (lf 3293443) (lf 3293443))) (node (node (lf 10625612834976808763408) (lf 1117018061242564708) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197744817) (lf 1117012567241195584) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 7969669054559328321544) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 882802288551657504) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p41041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b41b2924c88d701dc23551cb8b82170c411c5130b45207e43a88228fc70b8403681dd07be472c3f188b3103d213e412884e8f8b230c3e25245811e03bc159804901411f9e00d92450fcd4a86087817b02b14a7e01b802108854a7620d8442a2b701648ad529b85e61b123d7c2b301de4722131c06d04c503263d780c8836304440d851f381da47ca94cc109252f135407352958212135c0735293862a039a18bc31701cd4a461f981f6a51f20d43c8478580d202543c29274a51b1f1c41b51f987420e220d9c09103651eae06491f90f5547de8fb80c8a5170b6c8e55289831a07e2943c10103954a1641b884b918a212a941c09b05ce039a8fcc8c51096122a41cc0e7012e072a3dac7b5118647923d6c0c923f2056a3d4c0c90f521eb446188b30f2220e4040800908a9127e04e849ea5032144277527f88f613ba042d225010949e60ee809124f149f636484f0a4f70d943de5279822e0d949115271a4e2127a93ac4bf00d2104c93a527780d249d623a8456a4e72c340505271805a039a3d9c7b3019149be06487a911861e44041526d80d206040ad526b8f2a2152934c09f0395499e3d480c8a4cb0c9c2035263a39a098a456c8c7115a1be292ec06924b94986079925f80d2021292ec04300fd496e01f80a0a40b060407982d50f79477e03491ec87a30f440fb430f87e60c3a3dec0690f7a21d43f38261002a001c8ef47bd80d21e643de9204a3ef47dc1334821913220828f0c0c923c207fa3e4c7b90f91479e00d80c923ce1de23f9c8750fe5496603981ef0a9e05c292bc11f245920fe412883e961b2c3406452558f5603228f4c0c923d206c28b0c0c922c213ba929c0c909ea45868b087a8a4a3491c1fc5225a44a07da927c7950f41493608b8158852b024c14a524b8f721f42924c85b104a1e9a923c8b910551e063c0885aa48b21d43bf478b8f16218a45cc8bb11711ec63d880c891a721ac43c88d290bb231c42e524382f60d3a920c6490d8945f614382ce8fd71fac8be830aa47f02dc167523d85160e2291dd1b3069948e627e86eaa46f1c6439f52358502101a919c09f039d232646588c9237148c626c80e6a45f13942e0522d80e607b41bb816ea4570a5c06491e70fd948a646187eaa44f22cc3f152258fa21e564598794a43701b490d522380d603248fc815ea443107425d40a5811e0acc052521fa3661cfa90ec6c917a1486e020807ea36b46d439f479f918a1e7a8e3d1c7061948668a2887aa3b31be48ec887aa413024c036820b24120a5c90bc7e1242b23143f651f7a3ee1f8a909c06d241147ce0e980c901462c363d488c30f391f7e3498b0c8f0b20fc3c0c0c90f0a1eca3bbc7df0fce1ddc3c08791107a47ca908c7ad019147ce8f98082a41f032422b87ad241b22cc41c520b8fce21d441e52098416098a903c4130a76116a902c07f000a0562901c0a1061648063cf91ff918a20028fec09d09a6039a8fdd1f9019147d68fa80c88f7322cc3dc51f98f7247de45987aca3eb1ebc8bb8158900f1e0440351f38012115a8f8c8c30f6947be035804301e606048f6c07f238b03248e287908f9722643e551dba3b61f7a8f5c8c30fbd1f1e46287c6906b230c41a51e98f8e479e46287aaa3cb1f340fc51e38fbe230c3e651e1a38a1f323ddc7bb11321f928efc15900fe47763da91db91861e428ecc8cb1155475e04b91d58132072a8e9c7810fcd4746466888f918e223a8e7c0fb03ed47363f380c90f021ec28e5c20b04c1472618591c781921ffc8e2c8c30f51229614284088f131e2445251c38e321e3c3b051c1849645fa8a4c4e10b89207638c91488f1b1e3440e478b8f1622fa3c7c78f119146fe0b4838ca37b02b425d51bb8e361cf28dcc7190ec546de3a091b5869e46ce45b880b918e202a8d6c71523591e1e45c8787236320ac1fa478f8f1e22d43a051af85f60fd28d6c33906b546ae39887110ed60e7c3a951a98e321d028d3c2130075469639287628763050c1d851a3904e2056465881487631c4419d83b106b5203640683f70f0e20aa8d0c8c9119620228cfc331069d46760aa836ca3371dac38883b50ea522be45786f890bf22ec42f47c38f161f0a8ccc78710320db2433c8cb10cd465e1e383c9068e0aa2195c8bb10190c66195831901cd465601a80370bf9464e10e82f30551464605681caa31f1bf43ad518d861207d41fc518b85de0aa28c4c67f093212ca8c3c75f0d962324465889ea30b1c941ea836aa3070f1c1e5809b04220bc41545181813a136c211849ea2ff1c541d38358a2fb230c3ff517b80ee11943998462a2f320ec8bbc8990f7545d623291738c5e18dc387517186760d6210ac0d901be00ea109c213042a1c3a8b7c07709b6118a8b6c4e501cd45ae092851ca2d31c0c3848564a2cf12fc279486d918621b28b2c4d70a09458e41a9161918621422b4c2ed0d85158e2b487050ac5457e2e5875aa2bb13542dfc077083611922ddc5bf01c616ea8adc071020e022a8acc4d508c5455e12a82410075455634686ff0eb5454e39f860522a322dc43ec8c710f9453e3868705074209cc1c6514d80c6073a097c125025e07228a5c7190c7e1a3c8a4c73f0ec2451e45a9145919623228a1c71d0af21d028a0c71f0e8144fe378834ca27b0c14369513b842e0bbc13b5139860a0ada89bc44f0901) (q (ReplayFast.packedGroup 6 0x24c76b53af811e024c9c2539b812a024c341867d273628129d6c25106b94eae19d835ca7531db43ad53a786620f541b653a5911a1fd29d1c1bf274312642d1539fa6ea28021c5c73702d20e2a9cec2a107954e6e500865f8d26197a9ccc5ed0ce5255e1e781bf078e1c041a0875b12ae1dc41ea8978a72f1dc42025395893216729c9c1bf0b3d4e463b7832708114e3e38992aea71b1dbc3ad4ed78bda02dc3ab82a10cf20b3476b849704a608fc0dd803aa71717c42f7803aa7130254049865ea70f491c1fb5385860a0ae29c1c7fd05754e061508674a6ff06840e4537d85420f129bdc2f326f3084415453778cfe1a2450089ef26eb0254049936ca6e722e444853718636100a9b7c4d70a06039a9b6c5dd0cc120f6036883d241a474c9b5d2110022098a9b4c095099621e241cd19110714d9e20d8462a443488424f53658f3e20da9b1c457251e020a74bce971cd60b9473c53618be619ca40fc7b1103e0f7a74bc2d905ae3a5a9afc04508e2115c9aed28f01014d6e9ac90c908fa42ea9acc47108ee42fa9abc5b70a2616729aac68d09714d4e0f3819702dd4d461f981d724494d3e0f0836502b14d3628985ad0b394bce20d855d25e54d2e078804b01414bee33e92fa8fcf1f9c13153438aa605cc9a19158a69302dc0e553478086020a955c5fb25554d16175832ca6870dcc1be9341884e109438751e981260b748f4524d86ca49343dd8260a67f1354232533d851a3a028edc20524ba476c130533b86720d6299cc4e108d54cde2618878a66b00fc05153338aa64562998c07303da039a997c03f08f64cb692d8080a6571e6c42d84f4a65307bc0b746dd85da0cb434286dd0eb54c9e33f8678a64b4c6c1f746e9807e4bc2371c6e90dc61d6a991c5db0c114c86075931f807e01fa98ec7510b294c6e1a083caa6330f94073529585d607c494a53178d0a1d6a98ac1f122d94c4e36186c1262317cc33c530f881a1152986c6b301cd4c2e08f8176a56307b403992b0a613186c232530783f24c16051879f0f9d4c0e94c8442a603139496d52ff870a0e04387516d85f245b297ec4e10aba11a297dc5ed0cf14be633d8678a5ef49ac27752f58c2e4a72979c4e108c54ade3ca87b9256e02023d2c0f9008e1e92978d25b00fd1e9615787a4a5df142496652ed869a202c41483f4a5d7056c8bb877ca5d31b94370875aa5cf11fc92f92e58f2e4b8e3e981f8a5c31d442c8524b83f2492c0ad52df806a095a96ec13f047200ea8f2c87923c94b6e17c86c2a5b319e42f685fb04ad4b5e07a82af11354b561098256a5a71e5404152d189c616fa967c7150e220eea966c78310114b2e2068456a59307b4963c11f02dd4b1602380a0a58719fc3ad52c18c2e110a37cc86b0df14afe00392bd8f2a01fa95dc1d30082489295cc68105951fae04982ad040e1faa95bc56f02b51fce8ee807e8f4b0a5c3f987a501414a8641783f6a533108420f870ea4ff077c43c527985f20fba93bc815101149ce07780490566480a936c79f0149499e1ab926380c2052292dc79324171e7c05152098f3e0282903c73707110e3e9138260870f0e1c383838ea40b482c22b408580d202123f5c2d30fd5480e04792028f5f023c3d751f7811e49ca8f7c06d24c545d603691f6919701dc8ba4785898e1e123bbc06f0eed231e0ea91ee918b03dc93f48c3898613d2187c2d7061d22ee17092789167132490348b183aa4a82457c077253122ae0ea926c914f0754902489d898249da44dc08f24b5226616d9208810701a4041407f80d201fa040c069010109860368260852f024c14b41b5812206d222bc06f08ad028604780a0891b0254246445580de115222dc06f08b51166037845884cb01b4132426980da09a2133c06d04cd057e035815e82b701ac0ad415d80d605720acc06b02b1122e04a848a8147023c05140a7811e029a14cc0930531225e45d88ae911322ec44448439176210a40cc8bb103121fe45d887e8fef231c3fb477b91661dea3edc8b30fb521e646192668eeb230c3ba48499186225a418c8c3109120be418882e902720c440947fd90621ff2435c87910d5218e43c8862908f21e44234893914e224a445c8a71115211645388449103229c440478391961e0a446c8cb1119221e4658886904b209444e4877904a21da42dc82510b521d643a889a8fbb21d43ee4873913221ca3e9c8990fa51de646287789067231441947d9918a1f6237cc8b10df11e0e45586f880371e0c00d477f8efe006a3bec77d00351dee3bd801a8ef31de400d47758eea006a912c0f300d2489295ac06903a603d40c3804124494a2e036928a8363074c0d851938136464a8c5c09b2315456603b915886bb1c541ae427780ea09da154c09b0551119603b846482df01cc0b7417580e605d20bbc07302ed022e038808a82e701cc0b9417180e605c230cc7130c310d6e38a835a86bf1c541af43598e2a0d623a9c7110ea5119e03b846688d301dc234446380ee118a92bc19724ad45c638a9170a2df108c8b7513b80ea44ea959c4af0eb54ac617c92308fd71fac14b52af8d121d6a956c11f02914896912807e836302440d8408588fe0212955c5f900754aa615d92a7901e1fee45387faa43703d490d52a58d1a0b228ffc2d701f20fcc18547eda3fe1fb2951c1dd249a492c0fb524d83ba) (ReplayFast.packedGroup 6 0x1e4412f8878a9f301dc03994eb0ac653e2976c33125d94d7e206935ea9f701dc03a807108e611fc72854f9932615bc4d354eda59a0d32831d4ed0772418aa7ad3b12789530e03b80711d7e188c754513581b601dc0398fcf22520d94311911324f244d2831d4c329da037c066807700ea01cc038828b050e192c328850529ea3adc7e790992252418c81890cf0302264c16a88d711fa113446354f5a9ea23daa74c0df01b601dc03985c329d21702a7bc8f7134e15dc4c954f58afa264aa79c0df019a191c28254f180ee01cc0388ebd1c0214d475554eda98601c4a758e87298653aca7654ef8e421a648c354ed80e601dc2b190ff21de3edc23b8535131153ae06f80db00ee01cc2e185c10e5e53a62898566a9cf3ed40c09010a9cb3cac039807129c73a140c18df4a9bf3c6ca6f8ddb00e601c4a70c17b1be9537e0398f1b1e5701c470f4f1b9e5606040c38f1a9e573cac0be8f80a9bb09a43dd815ea9b70604809545981be0334a2c54d9a5d2141274ac07300e238041b28e9492ef0f544bb54d787aa4694a6ac3f529a720bc46a54d1837e0722a61c7512985533e405834ea99b06040c38f20a9970d041c854c980ee01cc0388fb11cfe060480554c791fa23c422788f2a73f4e7c1ac54c580ea01cc19c838ca98700b400e86510c9e110c06f80cd0a0a01dc03890eb1d0643842388992a98301cc0388fb31d06060480754bf8c9e110aa2ec0df019a5172a5ec797107611d422a8009010152ee8ee815ca9730b5441e54b785aa47ba3bbc77704c552d61a083c6a967079ca58c553033605c2a57c205295b0b8c13152d389de4b4c42a54ab80a603fc04554a989c61192a53cff708ea3fe2a52c0d301a21b12a51c40d094e3a72a50c2d901de4842a4fc093012239941e08e16a93b01ac0f187b0a9371454a4cc42b0e1d525e06680cb083a018c01d535789224d5aa4ac0950cb2082c8f7826311321fa418388250d5d524e1cd8404a92313fc2ea548f8eda13f42eb548d80e601c40d2548b80e605c401780e6a91322dc43e8602a90f1cdc38754858ee21d6aa41c731276b0e8c3a94865886e219429686f30dee1824a22834e90cb2184432888110264ed2a40c6f506a151fe21b947d8bba180a1cbc397235951ee289859d277a15aaa3cc6f10e7d51de32d91d10ebd26c64d8834ea8eb1d5c24984b6a7771a4c2ee93bb0cb551ce34680b7059551c61ea83f6a623027404d9310a8df100c17d86cca8db439c744847121e151ae725907508e241daa34d06b20f21964840546790fe228aa32c5dd0c0a4ec69d88884a8c7025c04d868b04a20b329d2d3a5056d518604e80990b41517e20991e6a8bb1b5c282545b897251663708504a8af160ca1854559f6237d423a8fb2a8a745143b05449813a026c97d80970066007c33f9448a8a31a0c3ad544f8d1e1d82a26c57f289704dc8db54418d0a5102a24c4430971511e30294459102203aa21c0d901aa027404c88230b861682a20c09d012e13f425b519d8e564672a1fc62d0e1d50f61dc9430a8771774302543984860b328ccd199119d50de28284b69047027404c8822a86b1c543ad5433812e02640e354318e5e1d4aa17c897119d50b639785870ed61d4aa15c21b043a1c3aa14c70f043a0f2aa13c06d040a1dd2a12c4cb0826188c22d5423822e1eb2a10c095099221e2a0fc2e103ca4842a0ec0ef01f236eaa0dc2050459506632a82a8a82f1c843b05415a1c611ec87c541389c611a2a08c0570115503e46488b4a81b182ca05d1510e7d0dc60398370a813144c9c954078bba1822a02d3eb01ce02641e55403a6e61972a00c6cd27ff1e2445e53fda70e45029fdc6890ca54d769ae845486e301dc2b1436986d21bc41b84f4785aa0b647a353f985d60fba9fbc65909194fd63d180a2a7e7076c9f8c11703694fbe07886c92403012490053ed8fe6056a9f5c09b05e2039a8c0d18127d319fc33a53e78ef21e4a9f2c07f0f261e7c44d47ad80d61eb23e4c1db036a1f240ad53e380ca00ea9f0c5f50e6a1c3a9efc0d301a21b023f6c2d306161fb414a53dd8d12186214bc2d3040e0ab414b520185660284900830ca7b7079c0938176a7b3152c9ebc4e108d14ef626d93bca3f707548fd815ca7ab1cc41cc8752a7a719749e8c3cf05260f129e7c3e1279b0d041e253cb816e073a9e3d3c708114f262728568a78f4a542eb53c58bb618129bbc6291413221c43d4a058b12174a4f7c14306b5276e121835892f31dac3ad49578d261d8248ec95714121c4448e89db0eb524ce17883ee923b24744f789570c9e282248ec68d123a4ddc3ab93c5140a255c504808f012622543fe82bb05724ebc11482fb12f224cc1d58408a78b255c50493c38e221d9c98b53c18cf61d6a9dfc4e50d85276e3b489daa77b108c23253bb8c064ee643f8890a76f1d9c3ad53b586a21bd430453b3912a1ff489c53b190260d329cfc70b0c314e6e1dc8752940312649a6495792ae270645b923692af28044f7888f12ae4e7a4d8c6f50c05266619d83ca92af276c50089ef111e4ddc4e0849912ae10dc4cc4957940227bc38c89c1269a26c42b8873d116a451443e86030bb219cc34789570ec1280691b88b70fee223c50089da9daf10bc8c44a01a7361c4c3ad809501261dc43b68979140a197c50093af123a238c0468091011e))) (q (ReplayFast.packedGroup 6 0x1c6c39e88b5228a3da403a80711c96188c3af4f598dde15b47b4906313d2237c20b80df019a01dc03a807300e2019c016801d1eb23d84a8b95591bea162c2ca84430a5e1ccc70f81790c82183c28289e50c7e3a0c276868f0982532e8fd91c29ec3105c7b486ef1eb2037c06680711ec239f423695431d05508e06f80cd2a853d8637790632a2e105a7acc02d003a377423a80df019a01dc32485052a8254c2377cf6920c627a406f80cd00ea01c42bd8f591cae1bbc74f846d086e3adca1189d48ddf01d483189e90af601c47ac8e5700e637fc7b48077085e1d0c45b88b510ba451429685070dde14e44d385670e6e3d843b154238a0a517432094c313b13d6683189e90af63da423a8f59005a007422180df019a01d4326850513ca42643a188bd0c8a1e244ec86230d953d66238847501be033403a911f210e551c7ac85049ed3418c4f4841701be033403b80711ed215eca118ea9223211ec21b91291ee62752a11d06300ee01c42ca81a11cfe540ca964f778e6e532a7b4c4171ed2418c4f480df01ba01dc016801d088615ec7bb90ed0c9a191414589e521921b24361912c9eef00b400e844311be01dc03a807300e2019ca8b858b1cfe532483b8fb10a5e402c07b81d52582411c92e87910c9a19148f889e513b2057427594fc9ed3105c016801d0886037c06690631ed23dce32685049ee322dc405919e9ed327a403b90eb2a2e15ec8944f6780ee01d484894fb211d181e82e847f20b5105e20b807700e237843038f6501ee54140398f1f1e5e07540c092c11ebe3ce2798c5ad11e9181e0388077082e37847b486070b8e3d9c23e8de91eb5181e20b84e901be033483189e90a0a193432489d513b215ec83189e90e361cf445e8845086e120220bc41708e2181c7988d012a753d66311864913b13cc623a80731e423d4c7ac88f703023cc27b0c36512a13d6679d83b305163d647a74607882e11c423b84750c0d3d7e972925c9bd312b40e74ddd8c8a110a303cd010c0e3ddc7b98f610b9a5572303cd010c0e3d747b88dd18c2a18962e4875a8c0f34042e585c72aba3d7a20bc0711bd2105c30390630b06379c239846f1bca18946ef460780e237a420b86072ac2237c0bc852f00ea375c0398dcf197a376c033802d003a55acaaf8de52a0a13042398de7088615142a68dd30c1e1c3c0ea80fb23f6508c6ee83bf1ba1558603980710b0a0692aafc1790a5e01c47a38dd28c0f01c4303847308de37946ef862511ee16044f4462580e232f42e5955c8c0f01c465e8de72abe01c42ca8de6882f01c46f49561082e418ca7b85931bcd105e03880751bae01cc6e78ddb1ba60754ab18de70b8e3794a8284c108da03ec3a88417089e14e429e86072ad61894ab6c08f012a36dc2538de2aad701c403a8dd705aa55a61458dd88c0f01c46f38ddb0ea201d46eb8205041e18846ea887b116a185c303873d13f518960ea91ee8c43083c1068782882f01c403a8dd700e6373c03388db136a105440e82e106ca4844911920d002e046408d845b0c4a1884ab344158c460b8c908920d08b6005c20b841524460d9c1b195678e7a55963c188b4aac7060c29a88f2aac301c46f48073197a0694a9a955f8b8e17246f295052abb18543ad4f4780e601c46e781d501be033428280751bae01dc6f080670dce51746ec8deb1e8e03e426786232ab6116c00980170f59556e41d920d22ee4844007815aaab301d40388e572a2e392aaabc7090e06159aaaac2b323ed554e014801d286a0522423c743090e211c45f414d85aa019c92a87b1296e1de48e986250c42046408d82610f06053445a873d120947ce04891f2aaa3122c42587e0aa9f081416a804301e60604453807f06c61e443c9834f23d61f64119950f04c55536170927aaa970a2c867554980e63f3c0c09030aa8f447ca2e9124aa8b368497455438c921412aa0d0632a2d54fe40583529eeb12947644f3b850e3cea7acc0751e8a0b5407a820500e63c8406d8f31299a0754453925d24f60d843c88f5923d649e413186231ee954f61458f4e9a0300b400e871308863402a9dc0df019a53627eac1d51fa954e601f91ecaa6f3ebc0c09008aa6b418c2c5553380ee01d4039806708e2011483b8fb120160b8c07981d500fe1e443c993690f3e43a425280a31df554c6875952f88e24382960c02d003a4b02a5cd4b90026116aa96c07721d6037c066850500ee3604974552ba1460abc85955298302406aa93c07700e63e140be8f2eaa4b1c643af5523893219ca8fdc36505c247eaa90c52f0b15547e2cd85c0aa3b1a3405b84baaa37194c14582870c3639b471d9519840a52daa8bc1a10b293a5606e80db06c20fbc74a55158826122aa89c1db28455446016801d0c9a110a4a0c921128208a44fd550f8bb6180aa86c36523e9542e114860aaa0f01c404780951b82129c740512b85c60b5474486d91cd1418e831912b0ea2264c03b8071005a0074a838e7f297e540aa83c071005a007423a846d2a0d5426a818e7ea6c700640039362aa0f52fc73e550580ee541423a847b1eb5541603b80711bc211b46ef54df80e601c4a6f414d82a205348f3550388ea11ec86f55018f2220d422a54f9a6ca028a30ac02d003a185422154eb8d161d6a895d4f920c6264ca75807700e23af423a912aa9ff060481454fda4ba) (q (ReplayFast.packedGroup 6 0x1dc0398f849d2b0b5407a877101ba036c03b807307e6260c1f78361114e476c0c68fc89307442c2e5910e92ff25fc4c192370e321a748a3875e9cef1da43b6877100ee11fc26284eb12fe285481483f3103917f60af86ef00ee01cc03885fd11d63a547548f671d4e37ec1438e3d040a175c3b8876d0ed20a2c7128e6f030603ec73b8ebd07e63ae4275897e9d7b01c403b80dd01b63aee74683a107dd3a5647580711d2a3adc26082871c82175c03a80711cae08140398dff01ba036c03387710eda1da41458e2b1cea075407d82d51d723a4c1f7836104c2489c90888e911ce1b248e14eb985aa0754033836507e6098446c91cc9d2b23ac03880dd01b601d403984731caa37f429a85d70ee21da41458e291ce6060c73b8e9513060fcc1d083ef1d213a5607c80670e3248dc45a91450ebe1d8c26783f311b247ea73bc8ef120a0fcc485d40f246d23ae03b80711cfe3a142398e828bfb1bbc0af85fd00ee01cc03885cb11d639fc6fa8e851c3e06aca72956328ae15ec48248018fb22002484c6870eb523ae377815f0bfa01cc038890b050e3a544758dff1c56390474f81d500a20a2c73a80f91212457a719c2d5040a0acc8fb80a1089a1e849138262921301d40388e5705aa01dc75480dd00ce00ac251868d0cfe12bc75882a91b92131c73b48eb8dde057c2fe890b1d2a0a1c2e580dd00ee01cc038802b1d7237ec7128183051639bc3ad868d0cfe12bc1548dc51c6623ac1d689089d7301cc038846f1bf2388c0ea828b1cda03e48af807100ea393c16a8e3b01ba019c01584a30d1a19fc2578e9b0552370c2638e33009247da74ac07700e2335c668846f199d39de71991f69c8f01d403882d505a6391a485c6e909561bbc0af915f0bf9242648483b907422484485871f1ccf487c8cf4e43805a00742214e33855e0acc719494d936625a418289108dd300b400e8713088517f603b80711d7a3a1c755837129e211cc2378eb91d420a1c2e987570ee21db41458969136639dc2568305059e24420afc6ef082e01c4374815f0b8e17347438e2d00e217f41458e768bfb01cc0388e0103aa03e40d0807119b219a4750875b00e201d472c82d500ee3aac06e80670056128c346867f095e3acc1548dcb098e399c02582c5855e47da0afc6e90dde105c03a807300e2019c4a682c51d723a1c72c8e0108da13040d087511d42185414385912aa6390c2978771040a3a5471681d501f60a2c73b82d504c21f9491391772422003c0af42c5882e1bbc374894d00e217242fe846d058a0684665955d1cf90b16038802d003a3aec16290331cf93aee03a8071005a00748198e4e8cd31854aa942c580e601c4aa986151bf2388c0ea80fb0ea2130403882c51cbe024c34486852a350b1606e807100560b14154867b0cfa19a4a8d80951d350b163458687058a546c0478dc29ccb00a400e8715029117f637784170dd2253403885fd1d0518360df94b48bfb01cc0388dfd1c5207543a881a119aa1724014801d029216443ad83550b5a15342a2870f0c1a01d40388e5501be0374016802b0d1a19fc342849f0bfa0aa43608eaf0c36399475d828b098e0b6ca4a8e729ec30684aa9494d80e21ba403b8eab005a00a47b09051129a151428e50518dd201c403b8e7f0ea2105c0d0852f0b212536374807100ee39fc3a886ef1d56172420b81a119a200a400e894d136a15340a4875b06aa18543878e990c1a10dc4fd494d9ec21ba403880771d56105c03a8e5100e637ec2b6894d06ce0d94815d40f0e79253603880771cfe068406e80db005200744a68e8d02920e541d383ee929b01c403b8e7f079e068406f80db00ea01cc014801d0b8a15340a48355072225327b0c0710dd201dc20b8e7f03421bbc75587510b5a1642374c6ef082e1ba4238847b085e01dc0398f610b8e17348778fcb2056368c0d081810eb610dc82f4f6180ee01cc014801d2a623f1c0d08149204e0d5c079818103aa3d7c82d46e98dde105c03b802d003a1ba42e385c91ec2068482884430c2a1c4c3ad505581e601dc03984751f6207549608f5f208d3d8637784170dd217242e38077005a00747b0903320a3540c8704f61882e1bbc37485c70b9241547b09050a0bf1a2447c505181e601dc0398029003a052438a83570eb6185482984751f76417c828505381e601cc7de905320bf07547af505580ee00b400e8f691fa2110c0d08f089fa3403c23a900a9ed3406c23a901e8dd301dc016801d0dd23da48118fd120673c242214fd18342404a7b4c5cd1ed13c2634495528dd33d8403b80730052007407986e921de3f2c0d081d502920d5c7af905e8dd33d8423a8fd10b9a1ba2780c28b21811ba606e8029003a00ac3748d9921ca06840a4875b06ae12bc346867f20aa3c2447582a905160acc158909e8dd303cc016801d08861a24256955303421ba47804fd181e601cc8908fd103aa4b047af90649ec301dc039802d003a3d8422187130d121d6c2e685c91ed206047e584751fa13da6819847520553d8603b80731ec211d4a948fba9ec33d847de8181203d3d862e38fc10302408a7acd0e10b8e4392377c41720c627a47b486ef0ada3d644ec871b0e7a22dc405885d1ec211c42ca856d0a5a1bdc1a78143125d3d8683186ef082e545c7b054fb81f205327b0d06313d23d644ec86ef0ada) (ReplayFast.packedGroup 6 0x1fc3c8883523e20574455800f002e53f422d48eb82be24a4266801d00e20b142d2807700ea01cc01484751bb6392c6fa95072582078c29d8e1f01f63a4c2ea874b1d7605242c888eb06b13aee2b6806702f216148fd909313693a4e0388e1f00e637d429d81e32a0e01d472584cd0ada019c4d38e930cd205e42c391fb212627a2749c07100e637d403a8e4b0ada019c3a5859513d205e420a94ca925301dc875807100ee39fca649055201523ae38687070ad51ef63778e7f08fa437a377c47708de39f2303c71d0e810b160af85a506e201d4039807120761ef4377860711d613344948e751d6e37fc72b80fd05aa14ec46d8287293a39048e9820504c20d841b28e93058a427c2e7492991d616941b88531125123ae03b80710b4a0dc40398ea91d7637ea303c6ef0b4a0dc403b807311d6181c23f8fc71d7714cc494c5d1134d181e03b8f670b4a01cc89490c91f92130c16a82870c0e174481488df118d23ae2d2837100ea01cc23b847521323f3c867954920b51ef681d815f00e6019c75d88eb20621ef4238847712523c1c7d58fbf01ea0a1c7ca8f8b008612b40ec8e331da93c1e0af87bd20763aec475903108e211dc494853b08ee11c478385a506e24ba44d9906526b2416c0c0902092533c1c2d2837100ea01cc7cf90870a7624a23dec15f20763aec47590310b4a0dc403b807500e61ef48488f9b1aaa11f4299908312534ba449447bd82be40ec75d88eb00ee01cc03387bd1f923e9c23e80f505aa3eec1438f911f0a1284021818d03b23f1403f94210f211ef60af903b1d7623ac81885a506e201dc3de935b219235c425585330eb61b94494d06513651ef675d80770f7a0614a7f47bd85aa3aec07a815f03c623ac81885a506e21ef493d836106ce0d8c853853311e60ee41d689b5236a24a2853c077221a174c84fc0dd01b61dc41f750318b4a0dc406f80cd00ee141481895450b4a0dc481880df019a14142388f0725d1416e266806703c614ec46d905181ea0b5443c87ad0f22001403f5031a9ee269c2ba83b913d123ae75d807702be40c447590eca06301dc0af85a506e201cc038847720613aee0af85a506e201dc039807120a240ec0af85a506e23aec84f905b0a62269a82dc07700e601c482d509f8b4a0dc403b807300e239d47548dff099a078c29d88db00e201d472b80731bfe01dc754806728ba3afca618e2b135e03e4a79841513693aee81d815f0b4a01dc03980711d7639d47548dff099a078c29d909f0eae174a84fc37100e2335c97489b311b601d472b80731bfe01dc75480670eb6417c3a689691c5626d418483f3212710548e14ebb82be40ec2d2837100ee01cc03890931cde37ec29985d301ba036c03b80710e9a1dc44da89691c4a16041f98ebb11e5424e2d283710a62174c3a6857b1369419627486e909560a1c25682cf12221d6c3a68771136a25a489e93ff246d417e3b885d2a0b737ec29989a6a077057c2d2837100ee01cc038828b2076414673f8df51d0a06acab18e1ea07716941b8807700e601c447590ed20633ec42998185035623ca475c5a506e201cc03884771f6a14ec0d594e711e51bbe03b88eb0dde11dc4bfc47521f11bbe87685fd88fe43aa20bcd9f08f6364a162c5a506e201cc0388dff0a76269a0afc6ef02be17f420b847508ee0b144bf828b21f125fe23884771e0e25fc81890358516438a162c6ef02be17f416284169e0b4b9403f42c588e211dc783897f058a3c12783c6e91b2d0b1623b847101ba01d4039806700561d6c2558fbf210e4d6425180f505aa408488e81d50d1a19fc25784c705523c1c16290a89e0b11dc23884751b5e557488f44178dde057c2fe897f082e175a420c2db2425105e2fe815f00e601dc20b8fc92052060407988412232011403f807300ee3f2481481d5030203cc972484182be01cc03b84171f9217f48148075212243b4274842f050e120482e884110fa202c145954f2191105e377841702be17f44bf807700e601c423e8f0521be06ac3344f058bfa11f4377815f12fe01dc81a901b1e0a0a2c9ad4f0580ee01cc7dd81d5030203cc6c980752106229c1b08365220640ec1f881ff0eb61f442578795263e3c1281dc07700ea420c16a8d9301ba036c033802b24f2446c3ad84a30d1a19fc257911505523c1426590a7058b00fc16250358dde057c2fe897f20671ba4818c4ab0eb53bbe07a807700ea40ec777804313070acc9f2497f80ee25fc7e989832062172c14590caa06301dc14590c708fe43227e9c47508ee39dc2e5954b21f139de87f828b21a125fe03a807300ce03d44bf847508e211dc73b8ebd21fe448c8998fd3050e419c81a84ad008607547198f109d7b1dc406e80db00e6172c8188fcf114e0d841b283ef222539de84d85cb213125fe03b8075130625fc84985cb1ecd260e87690ef08fe172c875497f92fe0b5473b80f500ee260c143905c9307061423f89831d2b078493d49838ed21dc406e80db00ee260c1f7890b074224124bfc2d51cee03d43b4877101ba036c03b897f1d2a40a40c2847f23b60d841b283ef13053a5610282d501ea229c75c88c711d248dc8a391a49cef01dc0398fc91f9611fc2e58fc692ff0b5407a87690eda1dc40628e771d7a3a544bf4ebd8ee2037406d80771d7a40a40c2927b23b6260c1b083ee9d7b)))) (q (q (ReplayFast.packedGroup 6 0x3d6c24086d1203601dc86f8751222e3d6c0d080731f7615b42d28181120a17543b8876d051623bc48190bb11d71b241f991c28da301dc0d080731f763da40c088f6890308cc03d807700e63eec162901b030213a486f8f5b034215b42408751108a2414286c8bd0e8501ee119807308e21434a9b850d02f211d4238823311d61434238823300e601ec78e81811e5901ee16286d10b9a143403e807b02f211c4119815f1366554c1628471046614340c0875100ea3fd40af853b03c613342b684a3203a0254209828b1bd63ffa4d9c07500e6019c7cc8f8303b2554c2578ecf050e0a2c7c78e331f491b46286817908e208cc162931d00e654da286c47508e2057c2668233058a037c066807700ea01c40338dd503c614ec50a953120ea1434282945d0dce51b4858862301ea52e4828450d80ea41d429d81e3099a15b403384fd0a1a40242c2858901e626cc46d905b136a10543a193ff0da128560af82c5046611c423a8dd500ea28540d08f411a021614145905b1e912856162823308e211d450a931d09fa23ae4758f5c9bb30a2c85e4d019a0254ec7ae4a1582be0b14119847108ea375429d84cd01be033428685051eba08cc238847502be0b146ea853b0b4a23cc7b38dd91429143647981e30ada160c4828743116e2174296850d02b6378e2d588770f7d3766732856d0ea2378c3c589049bab15b42d280df019a01cc7d78d151f7a3c743a881a1120a375428287430b9a22dc42e8dd91bc706842b68029003a05242c883551ece1ccc29685070e1d376678486529bab068403980751f3213f436b8fc30c46508c47e4a158ea2194c14393dc91d711d4238823300e63ef48708029003a05241ab901f0302414a471c2d50c46238c8f7423391d60b1450a81a102be1d442c888dd046623d24dfc07300e207640f18dec8cd301d40388e5501f6386a119c15f137e133450a82c511d606842d287512a2e164429786690eda0a2c2b6886d0466237421780df01ba01dc039807100ce271c4e68743116e22f445f885d108a1f0c29684870322141c27681e30ad616ac399873710e61b0c84f8e97019123762d2940890db1db4049809511d2239c3a188b711ba223c500865f11c908ce4df847511d6285401482c5003a06840a48357005a110c0af87512a2e0a2c2c8852f1d260d2c2ff84cd00ea01cc0338dd501e60764436807b03023e747d48f9305aa081490887db046521b60ec81f90f9a21b42d54dd582be26fc1628a150052007447581a102920d5c3a895170b2214bc749828b1baa11d4266856d00ee01d40398f89294e3b9c80181e3094e37ac209902c9bab11d4266807700ea01cc033808f007e03ac051879d0f461f4c6ea8f89294e400c7f78dd783c638ca6eac07500e6019c0ec81f910f206047ce82d51f5128560af89bf058a23ac7218dd7099a10bc2b680710ea237646f2956d090e12b427e88451b6e374c45e80ed0e86285475d92c11ba9376616288eb0ea2057c4df8e431bc614ec0f184cd0ada01d41458dd91d8212b42538f451e9e3db404a84131bd53b0603a80671d9a3b1476384a11d963b0c04a818120a137662668de303c60a2c29d807500ce023c0758dd909420a1c76a8f3d1e523cdc760818124ba53f4a5d4ed581d600fc047807500ce3b540c0905100fe3cd493687929dab01d40338f271c663c92760c0671e523d3479b818111664a3c92e4dd99bb23d3a6f1c0731e4212b47608f1303b2378c1458f189bc701cc0388dcf01d600fc03a8f1700ce38cc1438f149baf390c4df86e902be01cc6eb853b2a763c826ebce4302be26fc26688eb0dd20b142b6807500e6375c3a8953b1e423d140f18de31d9a129c7b6841305163d3c04a8deb85aa03d40339051242205e403d920d029a116c00a825d2445378e374953b2a7a3766075803f00ea3d140338e331e75375e03884cd00e637946e7956d094212b40f18de31b6e037c066850500e201d46eb806728ba1b9c6f58dd9284a4834a504e4382be26fc26688eb08ea390c038956d0c2e3754ab580731b9e078c0338ed50f0203f4ab447818f0213ca76ac4ed1d7701c403a8dd7040a55ac0398dcf03c647bc36380df01ba01c430d86990d8637aa4dfc8eb058a057c03b8ed5137e3d9403b80711bc23b243a880731e3e078c26180f700ea3d0c0338ebb24221ecc913885b205213cc36386530c360a1c13182051e7140a630b8f39118e3cba7e2c8c71e713d2e10282609d9301d403b8f4305aa0a2c7a54ebb80ee023c04a8ec9094e3d8a4dfc8eb058a057c2d281a10cd21d3c2c8940911d60b140d0815f0b4a01dc334874f0b223aec3b6842f0ada01cc4e389cd0e321cfc45b88bd10ba222c29685070de615ac39989bf1ee71a64313478b8f161d0a7b3c07700e61c24381856a9e0f1a641ea94169dab23ac162815f1daa173478381a10cd13c1e03b8f2f00e201dc6f080731e3e060407981e3095a3b2401f93069dab01dc47582c502be01cc2508ebb1e3e3d8c0f184c900ee3aec2568ec90ea201c403b8de1011e01cc78f80751e86037c066850500ce16542c581790a5e41443738f4a9d770684a8b874f0cd123ae475802d003a110c1628e9301be03347b94e9389561ba4494c5cd0eb523ae038815f00ea01cc0338929099a23ac7418fb320f6078c29d92c120925304807804301e6) (q (ReplayFast.packedGroup 6 0x5fc2ba85d700e601c43a682c5834a2412107c07100ee01ec0398dfb041e05ec712420f841e01c403b852f25c239fa107c56d029a1624107807b00e201dc0a682811d4e389407d80731bf6075408780751ca2019c0fc87d10f7222c49a78361213e3a32107c07100ee0534712828119a217543ad85a50c2a3a6403d804f00e201dc1408ea701f601cc6fd81d5021e01d4728806703f21f443dc88b10a1210c41b183670a7e21a443588ad117e083c3a188e90ef50a060388077029a3894140856f1d510a0603d807100ee39fc03880770b8e3aac2e680731bf6075403a8e5119a20a2c73780f9082a1d6c6e28047050108ce1dc858a829b01c403b8e7f029a0ee4038807700e637ec11995211d5108ce299815f8aea418c4f4414d8a5e01dc03894f70b1a3aa203dc07700e2057c162807b029a08cc45d8dcf142a37826e7c07300e21d4450a8dcf1ba614ec7a381790b2922ee06f814d019a08cc282807b00e2332c974423380f608cc03b8071117639fc73e846d1d0522ee119807b1176053450a82c49b7301dc0388db79c4638a42368e2491df11b472a46e19cda11b4739414d80f608cc162815f00ee01c4370814d1b6e38940388e2300e223bc1458e1c91df36e43a885cd11de377e3ad891185aa01c40398ded137e13342d28067095e2444251941d0c36389c41e88b29b7311b40388e289b6f053403d8f2a829b1b8403d8233058a057c03b8071029a332c73f8e7d08da103474186d11b6e10546e04db78f4e03b402580a28da301c403b8e7f00e637d429d84cd01be037441f845b0c36188c48c8e88829b1b8403d8233058a057c03b807111de05346f0807700e23a643688dc5009603b40ec85a51b6e1734140875a9b6f1754680c75709751b46038807700e637ec2d284150baa3a9c3b884c301f60a1c1458e3d1cde081416a8eb91d1a427c1b082610fc21f1c0e293f31c2510562e692b28503037403b807100ce00ac346867f09460aa47528e6109920b6c8fb82af056239bc1408e3c829b057c2d2807b082a1d5c2ea80710da212bc0a68db68da30b140d086d10a5e4b82368c15f0b4a08cc03d84150eae175403886d1095e05346e146d1858a068403d815f0dc21d44014801d02920d542d284150eae175426681d90ada0374066802b081a13f434686890cfe12bc36882a9078a25a44d983fb065926ce038806713661ecca0e80ed1b7d26ce16a89b292d313342d2883f08b6186c488441582be0b14119807b11de1d6c2e6894d0a7610524a6c07300e237e4436c46d1bf9105620a815f0b4a3d9c119807b058a23bc370875b0b9a22ec01481a1003a05241ab86190eda1dc43a784cd03b215b406e80cd00e212ec43684b32a3a0cb44a68e9d294638fc739820500a253ea4a6c46d01f6546a20ac23300f60b14477815f0dc21d6c2e688bb0eda1dc43a784cd03b226d420a84ba917701c4a828de4882b25a446d856d01ba03340388067034223cc0fa84152a3a07148e1832d129a22ec70548ef80e200a400e8715197a06840a4414d858a1d44076808f058a08cc03d86e102be076448184cd0ada01c44778ddf03420a1c1458e3b1cda081402494b708920532477c15f058a08cc03d86e1050e11b4076808f03b2240c29d84cd0b4a0374038802b051623bc6648e731c6a1734102875b12221a3433f861b055247bc4d9c2db1cb923be206846d01da023c26681d90b4a037c06e807100ce0b543d9883f08b6186c3118911059e23bc1598e3f1c8a246636b86c292231d5c3ac85d525d24fea481c07300e2019c6fc8db9009603b4143828b1bde38cc6f948ef92223d9c30c843712311b8603d8233058a057c03b807500e601c47288e4b1be2393c26681e308da39542e68e1b090301c403a8cc501ba019c015875b050e0a2c346867f095e38c472482a91b7a014407c8e472aa901ee162807700ea01cc03d848108f61b8483b8f431f36423c6aa81a1263a17347fb81810eb60a1c14584af1dde41ba370c481008a01ec162815f0dc223bc48185cd13660764680807300ee3ec46eac0f311c9340607985cd00ee01cc7b088e51e3d26ce03b8d2f0eb5240e03d82c5120626cc03b8f2f142b068498e49b380f601dc805490391de1b84240804500f60b140af807712065324a2e953321e1240e0ec80f300ee01cc03389031e3e0604764945d1ed6134403f8791284221e47b1808f1ee9240e0d095170e9e554a477c48108f601ec162815f0b4a01dc03990eb1eca3f1c0d081e30ea20a2c863859505aa03d403980771f8e037406d90270baa0604453877124f60d841f7910a91cb060478246e1890211ec03d815f11ca23bc370820b040a037403b802b050e1a3433f82a9207d23be03b80731e3e3d942518ec91ec63cbc04a84c9050e3f12472c481008a11ec03d823302be037403b807300ce00aca988fb10946078c87494c920161a3433f8095099203cc15490a305b647b2370c2c50ea20684240804500f615b40af80dd00ee01cc01582870516239437084a30d1a1a2433f84af0552194c368861b11de3e9c800909d218a078c07982db099247ba477c07700e603d416a82630fc247ac8e9879f0f2201fc4778f91014a3b42477d49d0302132481248e58eae1694470c5d50b291b4647488e10e8622dc33f888f26ea2392240c07b04660b140af807721be) (ReplayFast.packedGroup 6 0xfba162c07b02625234162814d0b2611d423b88f300ea426403d817d13b244cc2eb814d08ea11dc75e8fd291e70b1403d859302fa0534087813100e601c40d289d912a2372479888f29b9301ec2c9817d029a01c40988073034a235c238847700ea019c2258dc9210e40d4810935901e607546f24dc9829a112c227807b0b2605f4038813100e6069446b847704b601d403384ad1b923ba47fd80eb0516401490d82d50f2247ac43c815704cd37260208dd292a3053423b847122461284256895093b3169429d837111e525460a6807b008211dc12d807521363c448988e77011e104c90d8791284e0a1c83342c580f6164c0be814d04b6254416285a50a760dc46e488f2858b25442c9807b02fa04c4039807120c60b124a8c0df019a2544282807b0b2605f40a6847108ee043c03a86e713b24d64843921b0f2247c4749934f1215276606f80cd12a25444282495180f6164c0be814d08ea11c423b825b223e23dc03a9099005a007422183b3074219144a8913513b1172e0d288f28b2705342c9846f08e601c42e58e9d00f605fc7328ea5005a0074a5f4ea580e204c403982c49ccb15ec2c945cb80f6164c2e5814c9b930ee44da491980ee01cc2b185a520c615ec4f445cb82fe14d4237810f026201dc0398071034a23cc2b188f70b9640cc71181d502b61edc3df87b90f3e20fc3e88dc908de037c06e807500e2393c73288fd0c4624647514e6580e2186c22d800908260d9c74d84a51b85372605f81f88b2701ec087814d00e2164c71581d51cca130422584c71d6e056c75887b709421e7c74f804f06ce12946e44e658b2601c403d813100e6069446b8e2b04b6075403a80711cae019c1458e7505aa212607c91e48ddf0a2c12d459380e201ec0bd8e2a84b701ec09894df109201c42c98e83029a130403d80731bea043c09880670346387c46b81d501f61bbc3dc88b102b6111c8f288d700e201cc6fa810f00ea392c03382d504b639a43bd804d050a38da377c07100e637d40ea86d18fa207e22c9c07100e6212403a8e4b029a01ec0988ea50dde39f4742840d0b261efc8bb81a31c3e235c73285c70da23a1a732c07100e637d40ea814d00ea392c06f80cd00ee019c282945d22561b9ca368e69099e03e4064459380e221240a68ea50dde3a1403d80731bea043c09881a31c3e07540ad852f0a76399483185929d4b01ec0388073109237d403a8e4b029a019c2568dc109423a0426384131c3e3a5e023808f021e07541b380ed0f421e743dc877b10f2096c0ac4e6580e201cc4248df5029a01ec09881a31c3e558c4798e850a76171c7434849909203cc075814d08e2399476f84ad2011399642480f300ee3f42730c7dd0461212603d804100fe21243c891f10f2601ec020814d08ee04c403a807300e2019c0d188d71d2e39948088fb520fa128445881d5021e43d426384131cc13a5e038807b026201cc0d188d70f2247c43c9814d08ea010403a8067201e3ecc83d88b103aa043c0ad84470896398673087789ccb01c403d813100e6068c47b87970fa601cc2e38e651f023edc74ac1d903f13996038807b026201cc0d188d70f2247c40a6810f1cca404c749c1e30a76056a732c07b021e1e448f887930082053403a8067115622c40ea84470a76112c3bc907f1cc3096c43c48498f2247c40a6847508e211dc03d807321c63ebc08788491eb2402429d88aa90930534238807520ea11d48708799100e1e4442491eb01be0374066807700e200ac282945d0d8e1b9ca3690b1099e188c16c830d24261abc15594192141397607592f09c8f01049054e438c9a1dca709c2b3040a0b5493980a507e21e843ed9227283609841a583610775382e16a80f51d29083e18283f8829b01dc107900b029a0a2c8004dcf83c255320a6c07b00ee083c805814d00ee01cc7c2810f0262549c03a8ff724361e448f8934f202e1e4c3ec879f01ea01046e790271c16406c21880a31dc60a1c7f69427012a12948124e0b80ee12b40518ee29b9f01d403b8ff7005a0074274847b1ed24b042218fed0bfe081411882ad1ffa0f040e4420f80f60534020807700ea01cc07981871b9e382c10780c503aa3e6c7e38fa708f6486c7dd87930f2e1e6c3ec87d310b60804039807700ea3e6c016801d2582110c7c885ff040a13cc18282309c170534079807b008201dc039828b11ca3ec26f5c1d5244908ce119858c9bcb486c16a91c491cb07544724de18b3612da6e9c1d51ba9373e10781d500e601dc0ec8fcb1a2e01ec0988dcf22be12bc0e74dcf80e601dc68b953a9b8b493c90d420f829a01ec0c380f30082083c45dd2bd0fa1083e0a6807b030e03cc0fc414d80ee01c403d807319a239fc6fd810f029a083c7548e2502f607540ad87b90fa222ec6e78ea71ba603b420a8dc49ba701c403b80731bf607540bd81f89b9f01c403b80731bf60754087817b02b61ee43e88a14917701c403b80731bf601ec0a68e2503aa043c0bd815b0f721f4445d8ea7142b03ec0fc48bb81be0334282807100ee3344974486b8126082c3bc474d808e0d9e07680a2841f01dc03885291d3201cc6fd817f021e083c140c131039d083e03a807700e239440398dfb094e12b47528ea7012a12fc1458e6f05aa03f43d681d51c49053603d807100ee01cc6fd8e7f02620534140820f1d52))) (q (ReplayFast.packedGroup 6 0x53403d825b058a030c05f844b018e13040bc856d021e019c119852f0b0e006c0ea80fb02b6237c4f484478f7247ec3d687d105aa07fc3c387428037130408780df01ba01c40338e27012a104c9608e19009a081400d883f109e509422d848d1c5e186c32a86c484670b14119825a818f05e403a807100ce111c2408e55018e38a2240c44702f20a2c023807500e2120470d81d50b2703b49834481808e027c0388067018e3874713941d05aa12040f18e2d0b8e418c2c5852f241620dca12945d1c5d12060338047011e043c90586e0818f011c047810f03aa03b40638366888f05e4087807500e2019c22384ad1b8e36ec6de8095098e104c0ea828b1b7e03e416a8dc90dc1111e0388e29088e0a2c739444783aa01c4757809500ea39540bc810f00ce03e416a8e46818f1e843cf87b90dc2056c06384471d2d112e05f84a7050201ea05fc0c3058a05e403d810f029a01d403880670dde164c372848110d6075447284a5017e393c7368dc305aa03e43a6879f0dc102fe25281d5021e01c4033840d009e112c2d2906311de031c05f84cf0dc21e7c1b3945d1b9923be25281d500ea01c44c18dbd1b7e0b5407c88ee9307075403a807100ce03b474b88ef1c920b64a2e8e5a8897013c206807500e2019c4c1853b0896372c74b8e5893070754087807500e2056c3db879f06ce36f46df8dcb05aa13343f949698ad6162a472c1790dca21ac08785c711ca103402781d500e212944b480bf099a4c1c6e5496980ea01c403389691c923a5c6df496983aa043c03a807101f24c1c6de89831b9523960ea807500e2393c7368ea105aa03e429d84cd0f5921ae0388cc10946037c066892929b112060a682c50186164c37286ef04b605e403d810f00ea01c4033848110d6131c20988e51c9e388c7368e8b05aa075407c950c91cb043c03a807100ce013c4728e1b1c424d3c3db8779040a24461438e1891cb013c087807500e2019c4728e6b1c924d3c3db8779040a0a1c71a48e583aa013c087807500e2019c07c89111c9a0fcc16b88e4922303e40ea810f00e2019c16a921123ea1dec1b28205050e38e2435c07500e2019c7138e531ce23a3c0ea80f905aa0fcc4724481829a0b1406185930dca1bbc0bc807b021e01d403880670902389c7298e9b1ce20754206804f01f20b5437087c710d6398c1e093f31c291fce0ea80f90f5912060a6825b058a030c2c986e50dde05e403d87f30902516425c44818dca05e403885c70b9a162424081d503c638b2240ce110eb6104c26380dd00ea01c401593550cfe0aa472f84811c3638744888e2c8903131c2408413098e01c40338e971366372c29d89689cbf01d403880671c9e388c74b8dc29c231d6425c47f3898e043c03a80710fe6171c20a8cd919823314664898383c614ec07c82d50f591fce06f80cd00e214144c181d51c221fcc07c8cc925d1384603a807125d2331416a8cc8930701c466092e88fe7131c3d6852f0a7654d2372c7f3012a037c0668071094a12bc669875b082a1b9428247f3812a023c06f80cd00e232ec6e392e9094624a428246e18f6e1fcc92a4593829a030c03886ef0dc2096c03d89830b260b546dc80f91b7205e41d981d5021e019c46c88e591ca07da4c1c07101861bbc0a686e11b720fcc2c982d501f207540bc807b130611b474581f903aa043c038806711ca024c0488e5f078238424c1cdb907e6164c16a80f903aa05e4087807100ce3a444c18e4791ca07e24c1c071293d23be08795210f5923963e887cd0f7221e43f9c44b02b5164e03a807111de393a061c2c504b605e40a6807b08e2164c3f980c3095a23941458ffe91cb01d42568ff51a5a043c06f80cd24361e448f88e932046171ca6c40c38fe601ec020825b02f201d40618edb050e03ac7f2828b13063fc2061c25b05161fcc2c9825b029a01ec47280c301d603d476e40c3894205e47238041021e019c76e80c3050e3f9a723c041021e486c3c88e471dca0a1c04a8413284e3b62723d21b1c8e1e4a472c7f3029a11c403d804104b605e408780671dc203ac06182871fd51fce2c9814d08e201ec0bc82c504b6019c47288f31cee03cc02087f3021e3a4c45590632a4139de0ea80f3008205e408785c71d4a4c1c73b8e9305163be2732c1d5021e1ed47324ea581e612b43f98e659d263c02472c0f30b260534238807b008205e4162810f04b601d447285c71cca39dc74984ad211139de07987f29ccb0b142e381d500f6043c0a680751cca42243da8e929ccb0b142e381d500f6043c0a6807509424c1c7788ef3098e104c7498de58f6e3726425848a93b3023c04a8ef092a30b6443c4593829a01ec2c9825a91e70754079810f24360b543c8879523e247ac455844f08964daa472c75101e60104087807f0f2247c4a9088aa8187023c061444988e211d4020810f00ee01d40338f691ff21124773808f01d60a1c7f780c3840a030c92e844727cd112622482871fdd112603a8ff90082019c10284a7051640b4801809508264f9c90d40c3840a023c075925d0f2247c48f5942702b6112406182628b2711d42c9828b0082374c8014593876605e4143810f01ea010403f879123e247ac03b80750b262394a53459381ea11d416a934f11e6164c1b088a723b63fba479c4752032413c4558205089e098a2c9c0dd01b6) (q (ReplayFast.packedGroup 6 0x226e075889a98930cec1e249e98cfa4e624f2c76928ad0e5e0a18396937f0edca1649b58cda464a4d9c05d04ad269e32484648eef188c3bb4983837e16824b8c1bf0b3e1c341e5494d89ca248617980e6923313842a59366922f0bec203491184520aea484c8b90e7d24169ba822927062252481c341071123f61e785a512151ea63d4800300264d7247cc6d327fe1d0a47ac70d071923ce0c3804126a123be19d83c691d705d498581ac91d30ab48ff48e789be0bcc33786be8eef4d8c3bb48e590aa49f2471c4e503e2170246fc5710a12150a46dcf1b1d09236678d8df51e36060c70f48d78d321a4c624486b8e6e15741c64669807e19a2427c5572291211e30594670d991f9e03880ff22d91e3e23f84f48efb1eec0ae46ef840a0b8413046e98e1e4a64372c5f70075036e38c80da8dc3106c8ac46bd8ede1baa35dc6332951085e10b918a8cd303ac9f2462589ba547a30ac1272459172e33f85f9092e19ca29ec76d1211148e19c8148890307b41f7438f8d76039435e436785420b22162c6990ec2233c40c888906d61bd431442818bb64f1434c937682bf1f643f0414d80b2022a052c71b0bb6522439f407baaca1cfa033c6232959006e033801b029a01ec03980a508ee11c47df84751f9e02fe2568280814b01cc0388131197e37fc239846f1bfa37e425580a5017e0dc4700853102be26d412dc7690eb5057e03980711bfe16042e540bf80e601c465f915e814b24644d3853102bd019e03980710036053405f80671bda11c41c780df019a536423a80731f11019e05f80730036096c0a6807b00ea019c020847108ea061c1c780a52a763e74769828b06ce37147d440a588e20e3c06f80cd29b2061c23a807300ea02947ce84a705163f347d484c70826486c3c888310915019e03d828100e2006c03980751be232fc12d814d017e0b146fe8751014a0a2c6f982d513d2237c07d84c101be037425880b70eb6245c03389e50d920c14701897107fa0a1c6fb86c31bde075c30d951880cf237c07d80670d8e1e044df81d712150b160388073197e54ea05fc01b029a01ec05f82c508e20e3c02085c70b9a01cc3ad841509563e0c7e08ecf01e6061c225c1d9260d0e3e03986e91a290b1605f807300e2006c12d814d197e24a42e3807300e238044df8ded00ea37c425584af120502fe00d814d014a185400d80bf029a0294374807300e237f412d8751051637cc03a8df1050e37bc102875b01fa1304038807300ea37c42b6876d0ee217246f68e01137e0b1430d94b711d2236447588e6858b01c403980751be2037c06e86c311c6380a05fc14d00360294039825b00f604c406e8075005a0074015804108ea3e747c494cd01e6110c96085ff1f26081492e87910f2620c43cf87d906ce08c476982ab0516129c7d48fcd055a131c209848d28323e82052c073129a11c423a8fbc8037053403b801b014a11c405f8f6904b60534052847108ea006c05f8075210a01ec0be806711e6376205fc0bf058a096c98e80bf00f602940be88d7029a11c400d82c504b601d403385c708960754079838f211223cc732438f80f602940be814d021e133429d838e889701d403390231fea078c266853b051641447ff40a5817e0b1403d825b029a01d403880a502f61d4498e844b0b9a171c7168cc10516386c6ef8e1c889701ec00d80a502f636e2224c6ff0df615aa223c6c10c7d029605f82c504b64c7405f82c504b602943a88904814b02fc162873b0b2202fc00d807b021e0534052846d098214bc03888f50b5a3a840f1838f9bc63a4a052c2c50ada02fc3a188bd108a22d403d88d7021e053403a807100ce121c206804f0a4610dc47c87130d121c6405289291ca902968a286210efa45dc749934f0ec5006e05f82c50ada096c03d842f00361d44052817b120a211c05280f300f60104162825b0ea202fc0bd81d5021e164429793ec814b00b400e8ddd058a096c3a8801b085e02fc2b6814d00f6029448294c711fa1c6c39e88bd108a121c2ca844909424d3447a40a580ea01c4033817d1c3638a4256828b1b763874023941d014908ce2cf849e81b71e3c3af40c3808e4c1a00dc2c504b61d4405f807b003605ec07d81d5021e1644297924a8037030c0a680bf058a096c03d807108ea36ec25380751c361d442c8852f0035031e3f082608187053405f82c500f6030c12d40a59222081416a80a51c661e840a8838e818703c402384750dd201d403880670c2a4c749608e1b1c321d6c2e4828b1c5a375c70e40bf80f60534162825b0186112c05f80c701b6027c2748615096d036e0a6807b04b60b1406180bf0896031c27482330cd201c403a8e1b03aa05e4087924b00e201d437480df01b614bc29d8e591ba2170a119c07b029a096c16280c3017e112c063810f00e2019c1198e270036025420992c10516113c70c8e1d009a081416a87e6846702fc162823300f6053412d80c30896031c30a85890b0a130437481790ada043c03884470a76120429e80950c4a3aca29ec0fb03aa043c0338e468903053403d810f058a15b40bc825b018602fc22580c7098208cc2c28589088e14f407d81d505aa0b8c16d84810faa07e2240c14d01f6130403d885b09e6120409886cd11421fdc15c93cb12411206a00873c888f03ec0ea806711b626d4223815a8467) (ReplayFast.packedGroup 6 0x7c48cb513f9e2a0f54a6a50c185264302887c73106820f141e38217036e06ec88751358d261c8c3b04ed19da20c148d85133860a1fe491982bca2631fec41683f4a2571a3c36646e980760d1c3744fc3a79e0f847e15121960a326488ec2291feb1c647fa511b99222fec57d8c8517664456182911384524bb279ccf3906a53fd67fa92368de308a4a06950b0de24ec2887c39112060e940b8510d95fe3e845db50ff976e0f545ff45f78e6a17dc38750d1842e0f12865c7090e0a432a867c3cb078e0bc415450cb84ea18fa860c3cf079142a638583c4a14f454439e50a38262467a850c5e32031427e399870ea13b3fbca03426f84de17dc10f509b86820fac1e2509381f25462848c6a11f264744a0b50898e220d04398870e925f24bc154508781ce0aa41f283c49c931a1c72447878f0e1cfa837c3ef0789419e34782fb0dd541961ea92eca0b7502ca3e50559f26474481d4ea1826e3b2a320d04f0c8124be2f88ea08c8324bc63e86510c81414e3248c8e8c831904827c4fd1d753b7603284428c8324bc76e8641091231ec640903f9dc23e4a81dc6a10e421d7a81ac3312acd3dd61398f749dbb3b744978b5519022bd47f68c78a0670cac89f4edd925e320449784890e3231e481982931dba4db2819c31f28e540c6397870e925f1a14497502d8afa2192814c341279e0f84398839f042e0e22811c3ed27d5407e398839f0711406622785752031407619892eea03340643a0501b910e22d280cc8bd1116189a80bc2290bb6511c7ce500384523ffe2ed871b22a53ff619887290f053fee2f186a11d553fde1e791ae9feb22dc405834d0dea454a7f8c32708053fbea2283529fdb08a47f5c5dd1c5d24be326892e9fcf535478a4fe5837e167c384870d23063f3630c8ebd894e072a498c735071924be7e6892f12623af46534931925e12447578489126206fc4b88ebd0b3e0a4c386936d078e2244178832b055200ac8c893eb07da2d9c5e08fa1160d3f4e2ee83310e4a3e74407880911021e0c28f940692633af464e492f89223abc49789311f9a32640df940912e2167c38683c705e20aa4015919127d60fb47e9857118c93f4e5828bbd1f9f08a47a4cf49228124c64978eaf1f9a124404e8489126206fc4b8859f05261c349b683c711220bc419582a9005646440e480e702620fb41a9834f04520cc455f4fcb8e8222dc43e880b280e14ac1a94931837e50244b8859f0e1a3e641e382f1055200ac8c880e707da07240988e6b177124be49781bf0b3e1bfc3ad876d16c524be2488489125e24c47e58fcd8eda3e427e5cb1d281225c45a482930ae24db49b99140926306fc2cf86ff0eb61db45b0492f926224bc27e876d0b9e15b48d488b7111e4db41498970925f0d044978fca92630d044988fcb837e25c41e382f107da3f168c894049f87085c4814fc18e6e05a42b24fbf864e1af218bc329062d3ea613991f89f4f08a42ed8331276218227d2c71b0e7d3e861148f9d86620d327cdc42929313e662b88c609f27178c350865a9f2306fc7c7c75b0dfe167a7c1c34107c20f1a7bac73512053dce11091529ee3006c4a44f6da88a0d427b5c6a119453d9627485ce9ec3134c26f86ea9ebb146c0e1859e9eb70d049f04f59a54223527a7c50918ad3d361a083ed0789264e00d89929e930cc491d4f478aea1cf27a2c4d30a093d0e396863e9e831ccc31f4ecb9d961d0279ed3b927893cee0dd81cc9e7346cc3a14f37893e134c25d4f3581c60fba798c89110fe51f2797c01b1341259600d89649e5b0f549fe4f2b8036266a794c1670ac53c9e01b802502913c963508c829e43547417d84e911f13c260168f0884b71c4412d4f1f8a2a00ea78ed2510e793c6618f82ce9e2f10bc274951c9e2b1c941ea87609e271c7c39f4f11836e072a784c0df093d3c1627486ca80f7178c38d807a9e0313a42ea4ef99daa396672c88ce9de715ec61d4ef18af630f2777c7090e061582774c69923853b9e1ea8b209dcb088421786189dc748ec3a14ee18e323b7648488909db7223c76cc8a10d953b5639086990ebd3b4e60b869918213b4619583529d9f1a4c3508c4a9d9b0edc2024ca18d261a846504ecbaa7e22da764c03b06923b1e28b870e9d8b0f3c4854ec381fa494a760d4151d093af638893b69d771db42ea4eb98df61d6a759c8eb03553ac6941840692f31c444bc4eaf816e06fc0e54eab889e189a752c69301b53a8610886189d37118c31f4e9786360b3a747c8d7189d39de8a28e529ce31a4c8e14e6b9ee24502732c65f0d26398e44988d10ec1397e22082530c31396645c92369ca71a64a0b4e4986461af2723c4410975236646c8a6d0ade29ea71ac01b124d38ce21b940c9c5f1c648a94e2da6e6197a713c2f32481388e3508b729c3b0bcc3604e1581ee4b4a708c24925b9380e0ce934283bb07748f44e0181ee4b9a042c0f7010937de07792028f1f03dc3c740c381da030a6f8c7211ee5378e07b94bc9bbf01b4a0f4dd981e64a226ebc2e124991e9616987a48f0b03dc3c248df8e3a237a3f3c0970fcd374634083669b9b077c0da4dcb8086506a6e3c0f101451f2608b87c89b8b03c49974dc3830e4aea461c0fb11850c3e07c830e916701bc459462583d618926dfc127296536f61ea91a49b7707c493c4db9824e4d4a458c06b1161))))) (q (q (q (ReplayFast.packedGroup 6 0x508e11482bb110a50eaa10c0b30395507ea1490cea6e74dfc0cf8290a35f06fca0a870d219e008c8c1851b26e646baa0ec70d0e0a1d5ca0583a50ea5506e114950b057622163fe8884a833050405981cca81706fca055415837e168c9c984912326170aa07c1bf0676502e7848933228e1684a01c4a903954ff61da8404a7f70cc49f6c22928c94d66182913d26b20fd29f3c4e9096944ce6428afb1922182c43f9132a6ef0cec0df9376a7cb12442d053d3804600d40a453b989ba16f29dbc137273308a4432451da19e0f2c01a80390a3a50aa9c1c33b26ef460c9b9c3af22e14b9e19d83ab25cd4dae0e481cb26c7016c0a44a7b94f6307c2b98a6ca6b7034c2e153598f1220b29abc51522ad4d4e1e7829318914d0e2bf91c115214cbe19d91c1875a27ba721c3a913dd033632780cd06764704721531f8a2a1c3a98ec69323154c1e0e2835c9c87193c72152ef891210bc25952e7a3060d62972c8b7116a223c8a291e894f715bc2be8a7aa5bb1a4c78a4933879624cc1e352bd8e42308a954c3050d9949ee18182fd019147ee17383c4a3771a4c392875ea3630fbc8cb50558d263d9e182918a9de70a4c32e4ef1a2da4ffc8dd438b873a0e2a723c3b3035930fe34986ca94230c143c34a07887e186246bcc3f152923262bd857f14d9123ea01873e83534aa41a640cd9c863bcc8c887130d124e340d4938f11b60334a04851326ae16e42d285a30a0a122424a8e4723620f8c1fe864501ce4cc40e4802900e205240d5856d091e281c82a8a10891f00a401588c8819b1a243898e43271a3bcc79b8645019a10fc8d883cf19024b74778857b11ae2072066c6890e264e3446d8f37232247ec30c80cd23060a1c142870d249e10041f183e501ce123c93d4e478d1202cc7234ef3837e3bcc79bc689004a02cc2208f369de706fc04c8e4303523d9c77992bd087e191464092e50af630aa972c7190e7a22dc44789b7249e0f141498c7b18fa4b862f186a10cb930fe2be8c3ea57b1a2430c8287050a1002779c7130d12390c9c683cf037e3bcc64042c58e4a0b12779d2dd1de24af477952dd98fa39c463f52bd8d2620723c5c78b0a594a5e198871f06d549ee93d84b9085a02b494b527ba37a12cc24780e69ecf06ec0db81bf013217c42f782151ece49ea8fdc70b0be2433a8d8c3c70792009c1a391b0a35f05240e44b3b96ce15ec59d4fe58af62e4a0d4c1a91fca06fc8c985c30922168c06c870d07961c1427084e50e12085c31f80e5232e0f3c2d280df0b16242c61f8ca718ce328c22786a12259464e06a91469fcb1a247f2898291b7025c04e80cb01b250da223c01b11e106a60d4858b088210fc72191af088e45ac46d92e522d6183c389870f06920ecc0a440278132009c95048db888210fc97388db1e12433c93d81bb27b601c40d5814891b70d240a4821511b6100414681ab00e64f6c95048db87c60f941df930b1072139e03881aa888f50cc8d78e430b7606a4220843f271e183c30b844707fa07240e788db036e02b425384ad23261c1c39c86310c6e0f1427386e92361464e8fd9192888f06a48d787130d12390c9c6858b257a111a8fdc0350a3a47ea46dc075042e18e692783c4888f037c30b860f286616ec2c58441087e072497081cf036e06ec9ed80ad094e12b4a5588db25ba111c38386310c6e18e427386e911ee49ea374c02b043e0a8c07344478e2647ec374821500ea01dc06e8446a5bb1ce48fd9193936e49ea06fd19301bd4af60e493db034d46be38986891c864e3496e91aea3634af493d51af9f0606dc0dd93cf042e46bc38b91b10e7a32028d8cf83036e06ec9e78217235e1cd445b888f18fa32848d852dd9902464e2b8857b183d390e721938e9e13026401890ce81bf30fc2b78c66819b033406f48d9866201ea0d4c5bb25ba06a49c787730d121c4c7848037004a17bc0a486190c8a0a1c13c82850512236449787390e1e07241df8400925f3e0c1f081b702e20e1a46cc0370072162c38690cf036e05c420083cf11b2236c4974f098d123cdc04b80b3015a037c549927a81bf037c784850509652a4e2f8823b0c3124be5498a951ce22a420d4d38f0ee6162c34481a90bde18641438285051210040d681ab07c20f9498541a9a71e1dcc2c586891e6e025c05980ad23264b8497784b30a0a037c07280e324f6493c49780350be20f141e581770c320ff40e2828903514bbe3448f37232602cc04b8f0924f64b9e8fd92e58c8a1ce2970c12f0a394b7634487130c824ba4259520b81aa482a969c5e30d221972960c6930e4a461a7b3c5c11ecd4af606e82a8a46b48d420252bb850e068a8c9c39d23254a861e383c90136493a944c09901360f2293dd24f007649b60dd90cea4a349442bc8581183d4946536857514f5493e1a383490075493638f871d16fd492e65c830516253cde79b84b8a48312e40818504a4772c14602921b860a0fd2909c2e70551482e0f591469193125401d80dd2352465c45a83cf1191480e8d0834ea3ff1a4ca9251fb8e260d1c2f8870ea3d3178c35093d3282d476e1828be69f531cd47d451cda21e0f3c8d9d4d50ec146c67c193cf036e06ec14982170cba46bc2f1873518f546be1f083410722240c1ce8170a3274f3c1f0892f05ce10028c5d401246d45b634c86caa293138c231514781c2) (q (ReplayFast.packedGroup 6 0x460c1e3835d06b20f3c0a191d107ee0fd48dc876124762a442c781d903ea0bf42d284d103961e0492a89830f8e12940d98fe29f9727ac7e59251219615c45a48f6b16a94ec60df83c6a4a33f2c4f592510ae22d245aa8fc59f8a329a928cfcb219727ac38c874116aa06fc1e383cb079e0a4c8654fcb93d630ac7e58e4324a23dac9d84a258afe28927e5cc2b13d63f2c1ac89ef230606fc9d84fcb98561c544f593e102f2050c1ae9183037e3f2a9f0d25123a24ec62bf8a84a3a306fc2898ca7078e433c1e58379285530ae4f591d10e321d0445b887d28fe30aa8e8c719037e0f1c1e583cf052647429bbc72302aa36f4469c8d30a814bb6149888f284940ae38c902a8a1b143430252cd85ae03f48e4528787363fc63b78ff098ab08a42ee8c54a4d3432c8d451d18e82432e45b88b5111e45149b691b9091216942d04fc5837e50241e390cf0b7216dc1f5802b1f89329e0df8ca7281142769d894069fcf08a419892cc9ed73c240df9183219e0f2c10b926883530cc40d44ca78b7224ca652c239049200ea633c22122fd2d9e1e78ca493d70e640668c9d073242746538b0716ce27ac11483411fa62f024f5cf6b073242745b38c8107322c1c11489eb194e06fc7c183cb2306433c5e0821706621c94934835118cd3dae1cc8c810732301c65385dd213a2d9c58389eb037e3f9c1e383cb2306433c5e083cf07da0a4c10b821d23221ba424885a31306169427084e523a2432c7b55269837e0f2c10e83c707ca50242db91910dd1480e1d99390a2a306fc3868341069250549c985a3104616e48a7d1b101ba434644a936aa13b43441cc909d1901451e8898760a1a30e648688c80a26b1a1425d50d1867606fc8c19171072a0e6419d81bf11de0f3c6538f091266451c2d081cb091212a48489435194619243b9492f8676390c936892ea13b0cec81649b78a2a4f82497d3cf07c20e4c10b89b70e6e24ba81ac76f262d40b60df918322fd3f9e1148fa106621c94a1488090f06169428393929f9747045424fc190621e72286c8810a193d6e15694249e6309241ae4ed19e625092581cb030e8532961ca89b6993f1c7c81a4c9b9f96319629285272139318639e8b03a2a250ea4efd28706590e664ef8399019a31e24efc0cd07324f0c64d89df20522ee464c81bf25ce2d84392869306622c0ca0489bf0b4a2a3c3af813724052c0e06681bf232232644ea8c61282a142438287090e1a0f1c1e583cf07ca085c9f58761092223344c188ad09c213942f1863f192d2c06a29889e93bf03341cc8c79019a0e646008b012786326c1828c99037e2c0c63089df0682443c1e583cf0d261c8c1498761119a1fdc93482b893bf0e640668bb918022c049e18c9b060a32643fec3d50d263f9a1ccc9df20520e643fe8b63160a2ef4198822929ea192c64f49df873231f41cc8b0318ca06fc6028b050ffa2d8c11489df2786329418294150e461c341e583c705260bc41e79191056e4bb43fa8bbd228a0fb43b194050b4a4f923fec39926ee31f228ec0c910e616aa1ccc51d0ffa0e647688af5137e2d545428c2b04523cf609b902c9da31ff457a87fd1da24f0c63f4ed1873214743fe93c30e5e2d545fa8229060a1a4c80e9113074626dc1e794170eca31ec2d28ed10b0e05a48a78fc0936f0d048688902873314743fe833b28b23c2457a833b27861c445fa89b718fe0c14349913507320d641ad82212226384428a8f5b18f63cf48f45135975a52347f34c55866253b228ec7fd0a3a40a489a8b5515ea31545d682290e464e0e19883518bba14243c1887b1012501c2958350a26b4f0c3fe851d0ed60cec1d583590442102420282fb079e2bd489a938318fd4f9e18294d4a4db00d493653838d26444e2ee88cd11a221f43fb888f0f12501c15e865b27ce1b3a80ecb55175a5234889451d8ffa2bd43fe851d2786407488783cf16aa44d4114943ca26b315489a8c7ea03b177480e4ed196aa2a1463f8229026e3b4228ec7fd0a3a4e0c57a451d86760ec43888731221e0e641f6851d06b206ec0b8827907194e0e3fe83b117ea511c9c181b728da5224a46c3d51759522662a8bad150a05541d78faca8db4f0c1f782eb18aa2eb45428c7f02aa0c141d78fa2a59b1cac9668f9ca03b2d541148c55175a3e74395901ca4e31cac19892cca35f02cc0e74e9b813a49c23fec7fd160750242d290630e22144c0df872f283e0d2419d85b70b72472c9b587110a2606fc397941f104622560df84952832493a3fec1bf0ffa4f0ca0a87090e1a464478483c70796433c1e783e507c60a4c10b802b01ce12444c185a509ca13847a188948ffb06fca0a87090e1a4f0c78483c70796433c8c183cf0526085c17891910ffa46c437484911306169427284e12196225665091d08ffb06fca0a870d0796085c14983c7079e3c249e191af0a321c2438280e3228e3a6c0e585a1013e12249b688950ffa24448488b02a35f06fca0a870d27860f1c1e583cf052646bc1d88b4916ca1c8c3498e62a8cb0cc409b834ea8bb0cc43958896a8b31dac19d9457875622941ac5447a7b605cc01a8349219d4b7e03092dea87b4864a1d51d1a84a47443b254378b0e50f29f3c09f085e12249f3542d8e461c945d154299b7a46847ce41a9845206a2731ce63284b177432e4e9b9c3a3a6a3efc6a10fbd) (ReplayFast.packedGroup 6 0x2d1c58d8b390a121cac8ec947ea053517434988cf1e293f9ea178f149d571a447554fc5819a3e4612d8f6b8e1a3d960df94030b4537562d6940887634924279403d876200f46ea8f6b1eca324a432c13710c93d967b28dd51ed603347c884fd1eb630d464a93cf086e1a4c768c2931da13e4606687711ed6175c2c28aff16be2a349db8c349ecb37547b58c931baa03347b5892f0e2a40d47adcc95176e1a4c7ad84e9186a51fc76cc87d1db13d6e3b885d50b4a46ec61a88cd10fa51fa6eacfc519263f140668dd50eda1a14a1a8aff16be08a461a8437280e21ec8a2888d23d2414a6eacfc515fe3f146ea8f0997fe3f145af8c9504520c143498c35108f10dc4234dd595fe37542748bff1d63325461a83050d2651fca3386ce9bab30744e6c7370e2a49b478489cd072a0d6c1ac9183194a0714a4d9299096930765ff90ff176e32543928c1c937f1db42eb45b38e4a0f5460e403da4da3c24066825b0ed2160c01e9459137e30ac2e985d7036e16cc27f84af039e0524011801d210e0f8c75883c4807b03344f283a300790dd678483c7219e0f2c1ba821d0dd100f67e280cd0ed2160c9e1803d17f62ecc64889eb15f500f67e280cd0ed2160c9e189e504b649b442f85d30bae169490584e9095e24cc0e78db9007a2bf49608abc807b04c414583b9051e052401e8f5b1baa2d749fd8bb49bab4d641828fab1cea40140f08dd49eb72cac9cc8bd893d70c141ea94d726b222162d28f6490bf03341d789e48ebf10dc84e43b1819a0ec442f89d50ebe13f475d920b0b8a139406684fd0ee21a1419386ea8ebf217c4ea8c9310be2754066877115fe317c64a87230d261d7c5af822906a20cc45db93cf07c20a4c203942505f64e923afc9d518be142406687711c8624bc5468bb702aa1d7c2d285910ba51d7e39188d30ebd217e42f8c191926316c9258b13037e0f1c1e583cf0526072c04f91310571217e066885f0eda1a14a1a8c5b13d61db4342943509fa027c3b68aff16be08a47ad81b71d76171427286eb05f650ec44282bc9eb70f2c149942298b71a14066876d037e1d9401590ce90bf217c62acbff15fe317c64a83050e461a4c62a8b5f0452444c3b083cf078a0a4c9d9942498ab317c3918aff17fe49b460e83cf21fe0f1c1e28397036e085c0b88395070d30763498bab860a46ca42fc0cd037e0f1c1e583cf05260bc439985b107da4e4c4c181c90a0e1224098936d1122224c42f88d10a5a10dc58287610d26314a582c7230e4a2eaa4f5c68509fa12dc32084dd24411d960df8f91078e0f2c8c885af0b624faa1d8d26d019a0ec481489d5185606dc64b876518622a2457d89eb276e2d6a4f5c9eb01991d969e1876515fa31745da87230a1231544f58b5c8ecb1da43498b05086e51fc768887b10fa0a4c8a288a1078a1b2c1e784e90eca16942ea4b059722307456d8725160a2ce41149382960b1a4c1d5840508120d641e782fb0442451a430c88f1eb50ec6066825b1f324f0c1d88c5b15f62fec2848c31086e3f9c098852d10c22204305950b04422c145ad4fe795f644cc110822906ba2d6a1d8c0cd04b63e643b493c31e1217748608afd18ba271c61987230a1210dc1d8910f07d60fb41e783990baa16943b188cd287a21747f381310a593f9e110822906ba2d721d8c0cd2786317457e8bfd0ed2096c5da8fe716ba0ec4a238a8b26ee05542d285d509560ebc7d750c18d26430421b947f1da221ec43e8293228a22841e286cd079e1d8439191db15d143065ec8c1d15b61c8c182913f239a2e427f1c3d51eb23c527ccc1bf28160f1c7b6c3eb19330fb43994c978ed228142c485c509ee175a615c0cd0ed2096c97381cb26d612bc2c485d6980b16941cc85d4960b0ebc1ac49eb8ed2515a4ebc0d30b8927560df83c707c60f94399cf09019a06fc86791910056039c24885af1305163e5db927122190e6627f84f701cd0336399858f019a27544eb8399193a3e642bf8a8f18f206fc28985a3112a27aa399c58f019a27544eb8399193a1c6463c81bf0e661c34197833b0b462d8444a944b151d27ae7b58fc48e67163c0668c79037e0f2c10b90cf043a0f1c1e78399193a1c6464c8741116e22d4447914523d21d8c64b85a52726260ca04870522de452a2c7c58f06761ccc6158b628e6730144f58b05180a1ccc2c7832f1fc614942938f6c9fc7163c38681bf0b46505441187070e6615b49c994e913d622545124c058b1e0cec5aa858f067627ac399857f14720d0458e871f0bba1c340df91512726168c2d28489240651dc3498b648e6727ac2c783411fc61ccc57a82291e922eb2399cfe313d6163c1a0833b0e021c340df91512726168c2d284890e6608a47a48ea518091cce55f871f0e653f8e2c7833b16aa27ac2c7833b0e021c348a893930b4a3a9481a8b649f972ecc7e78afa9edb08a47b6940699370c9407349dd8ede0c6420447338e8222dc45a888f228a4db486091b88dcb1ccc38785f58bea1b922c7c58f13ba30ae4f580cd2241277664d8c2b13ba0e647b580de993727ac582858e980b40d45df49dd8b1e27ac4ee8b058e322bd44f0c229193527761cc89eb037e3f141e383cb079e0a4c06f92688b1f3f2c5b1858f205a31f22c7cfcb16c627ac9a18b05180a1c544f089dd0e320e643a088b5118231f48a2882f037e))) (q (ReplayFast.packedGroup 6 0x3754592458f8ada03342c787650eae1d541a4915f1fda1c349c947658b1e27ac79787650e1a1c0463a84a389461d6a3b2c0cd1f321d922c7c9170bba163c5af4349837e29e4499870d18ea02748d880dd069129e606691930ba127ae2b685d70199047608e80cd007a27ac53c8dd515f529e608e803d13d62bbc2b78ae293d703344f58dd5205127ae066876913d6432c502920b192d27ae066825b1ed6502a08ec0cd0ed2217c01e856d023a37544f59053166927ae2b680cd0ed237547c8822918c90476066876904b6217c01e856d023a2b24502920b192e50747b2411d819a1da42b6811d065e4fb4843856f16a22c644f58b28823b03343b4825b0e2204747cc81b7192e2b5c84e856f0afa29e2579c56f0afa28d256bcb390ade2d1a564d0c114fe15bc539485f807a2bcc42f8c1d16262b5c58a8ac91f8a2b9a60ec03d15e6217c0668dd5192600f4579885f019a375460e4af3867615b47dd91c115e53fb606681bf2816072c8af84a513053eee0668fbb09ee0cec38a825b0ed2503c08e85d3036e1712579caf31f7a3fb486050cba19628842b78a1ea19715f42b98ad8a18315f42b98c24a05b29d452385b314ad3fb62be857317ae309c2d98b8e9f7b29dc2b78a829f770cec06685d70ba21d5c9058933037e171407284dd1f764c1c25b4fbb87de4de46244af395e615cc5174df99f7a37e423a8fba9fcf159c99485609f9f2e24531815517dd064623881909f974f6c0e44f7d8526271a63ac1bf0b4530ae159866897a71b243c04b53819a1da4a414b3596ee2cc455989eb164127863908c74922f2f4c60c83d5122d271e2448660925f034406783ee922f2c4c5bc8bd31972445460c411d819a24cc8c9811c8a07106c23344fb89f6140ca0248618bba196a08cc75f019900f608c8c5b10c2033408c8771007a245c497870d0e021d6c7b28b34925f275459a491790c2046401e833b13aa1c64618843718ce5032430c0cd02321dc44308701262e033408c877110c21c043ad834106761c3401e8f65122e24ba430c119007a21844ea89c71efa30ac4ea871916a6278458d4b538e323f3c5a94f7d819a1dc41f0926498bf00ac15449c7823221844ea80cd0ee200f449789d518b6033448bc771138e3f3c48b8b5c98b70334602c77116f70f84a494861823221845b3c3a7272121865b38119019a1dc401e8861125f245c57e4861925e03343b88861138f2ed448bce7106a20f3c48b48618e3e271c39e8c6106a222dc3498860938f1c7c06691d70ee2271c8bf8741230648d445a81b7079e0f8c8a28c050ec52d9e8168119807a046419d834116ce2dec59a4b6782320d0419d832f007a2d9c62d93ed0bba2af438f8c9f0a3e416a62dc5dd16361c7c8a0905b116e147c4564b6796f604624efc1551f69046608c803d16ce180462d89de96cf046401e8c5b16ce30ae38c8741116e21f4a3f8ada96cf00f408c8c5b0c021c644f0871916a71d0445b887d28fe2ce259acfcb16b5180606684358eda1c5498b4119807a046421a860115fa32447f68b5c8c0310d401e81190c02277a506c30506a1277e5ad911d15f510d6066803d023206fc1e383cf0796072c86782170546277c8c1926d235222d48a291b90b4a260c252936b0ba24dcc0e44119807a0464506843519221c643a088b710fa51fc6194b11994a0d6221ac60115f646a418288bd11821e2441786cd0d32322c569843517652b4e1ea83f4941b2fec5fe86018d26470c8d483cf116e4bb41e2443b8a122f9a21ac73516ce0fd21a8c693280246a219bc42f0149047659a81ca823300f40df918306b20f1c1ae9257028604c41e582f10526433c10183cf019a375439981d10b620fb49c989830396141c24484a5013e1d0c45b88b5118221744479145102a20bc296936d087610d408c8b1115a62bbc48f8ac514563c54729869f0d3a0fdc0aa81f523de0da208cc7190fee0aec15c8601115a470c8dc82d909a20d4408e8119066e48747be435186a2283c5068c170ef20c0c92a4351860a0c1c4be897b23cd00f6066803d0e020d443afc76d262d0d4601e875f068203341a88dd516a6324c0668dd51eb52d4e06683511baa0d0419d8b25964a2d7a59ac75b095e1752592cbff15fe2edc64a90ff22290d461a0833b0e020cbc38680cd166a1dc43ad8b251eca324c5828aff18be08a41a8434986760d2438681bf21a2168a592cb7916a62c942ee85090e561e0c43d947f16892cd61a0833b065e2cd45bd858f0bba324a5bdc34106760d2438680cd037e4e4c2d185b1013a453a59acb3516f22dec5a98b250bba1a4c28487231fcd163e62f85090b1d1d7e066876906820cec3809317185637544f2875f21820ed482950c193ca160c3b48ab316ee2c844f583b516611d7e06683410ed2160c4f28dd50e024c5c19d83b50ed20cbc7c8875f20532af45678afd15b63f16349947f24323c527c8cb2b16ba2abc4f58b1a985703343b4834918563e4438080cd0ed24c5c1a090291f8a414e5fd8bb307aa446a814c34106761c3449d8b31169e24dc5908b5b0a1206fc9c985a30b4a22549bb8a3e9f2303343b483491f2230ae61583bf27f93e4638080cd0ed24c5c1a0833b065e3e442ee90530ebe2ba455e8acf15fa1424814475f84521d7c84ec2291fa62e42843cb43162e27ac59350538bba) (q (ReplayFast.packedGroup 6 0x47baa02c47309dd4ace33e92b2a80701ac036836ea7ff52ac14853fd8d0e0b229f6c7b90ef6143c7c553e5823e05ca9f0c1ed02e94f5609b94cea76f12fc27853b580ca095a9d9cb0502914e9e19e803b027a0d6a9d2d42f0ec54e6638687070ac921be2d581b50f8e21ba9c8c67f12f14e1e3498ed928754e0e34c93c526aa21f41e788a128dd4e0636594670c0547d640e918b079e47d27b0cf610d6619ca966c4c303ca4b329bbc3e908014dce1e7825907114d7644588d0a6af0c6c6e853559ca648649e25343872646b28e4c0fd09864722902c5dd1102224c9028604a64b1a4c828840705f6462a76dcedb0cb54c7e0328e2aa6331a1c9c64f998e4a3e628ccc72523324692983c3c70e020f2404d875b0cfe1a348cb52ed854a0a6c066527d81fa49f2937c06924dd4b9e020811101e606d4883808085df026c17780e6a58b131c2098454a58307646ec52b78cde3872959c5ed0ce94a0e83e836521b549de07a8082a4e317cc8ec4541837e1c341e34511821e14442a0526d84be18a2743cfb729b63a1a8d8c4cf040a46c2934c76f278114fe284853e81b71a3c06d5251876606aa91dc7372475492e9ff873ea4770e54a62523580ea01cc3858703071948861ca9170a43b010c70a5205a84a088414982c8a3eb0bec20151dba3b20a8485451d98d024e02766c76b1d990a0639082809bc713046f1519382f6464a8e8c0b726a947363b885d49cbf1a3472f47e783e21f9a502c7691409449607692c4874b1cc43b483a52249384e0758e1282ff05fc95b51bf80d647d28dcc06b2ab546c6311920500cd464e0ea8f8aa2a311ec0228080a29f1f943cb807f000e098a455c1811bc611d48bb88ab002e00149ae514b8122544a02bc057234d451e0cc8f32a27f4ea4066432186420c4c07351338b22361a898c055011544962c48752a2471a343ad5121a70e1cfa88dc0e101c61b02889c097013a12e2887c099013a168a763cdb91d8d05860b0838c804f026404d80d501ae4c94013510d8be208ec136821ea20f1f1c3c949e18e3227827f2c5a50ba52f067f28bc0a1ff073c0e5812124c507360318148837b06f409d81cca1a300ec0dd92a0a197145421650c78682316a7c8c737263d095612a8f90a1831ad417386ea9e3715c42bd8bd69bb73c6c70f94e11bb542f604c809b0795414e82991069c570274715509d83e20f1a843c1bb027e0732829d1230eba4492173c2e705da19d2828c3cf103940b60f381709b8f012c6e3502986760d6a799c1e7024e05ba791c33b1c8538ae20e803a9bcf38ac7998de703023c8a7c5c10f02b538ae7158dff030e3e2a715c17b02fa38aa811c38d071207b40b84fed8e263ef43898ec726ad2036406834c93af033c4eb49e18e462782362c2f90d893f4627084649f8b1c949d34fbd8672521a739ce73217a11c48634fbb9fa2387a7cccf9d24ee4e9a7c8d157067a04fc1ad4f6b8082020259ac1d916693d9608781d50f593d7e1c68f5b82561c3a763c7371d8d3c2609f803a867b0cf419f803a9b730d0c6dc4eb186e61c3a72cc1ef035538062aa85490e1d36e61a2803a992f01b48284c65831a380228bc7370a2e0d143874c5f8b4a245a62dc737237d315605b84b6983b3a143348efe980f050c1af4b53980e15ec5ed4b47a1b642dc1f99010966b03ec7af47a980de1ea2592c1b90b452c6640c88ce960b048c092870e94f31c6458249d58242072a4e6c681054202dc12382cc922f3964a92473387aa470a378c3e326310dd63409484869302ac19082ca823b047462d803d0ada04741ba8349019a15b43b885d3241616942eb84f709fe475c7628407080a1bc438687010e0e1d6c25781cb039e36e42b38315115d1bc620383c505ce317c941458f8d26461a1a4c34901990dd6066803d023a0dd46ea86f10b1e324a378c0cd007a15b408e877106ea37542eb84fd1eb6163e06683b513c90dd6066856d06931dc42e9920b0bae13dc2e281bf13aa072c38092b2823b00f42b680cd291e00f42b6811d0e660d2457d803d023a0d241ba858f0ada1ccc3788b5a8b1f15b42bf8733072e2a221bac03d0ada047439983750e6e0d24649803d0ada163c0664349807a2b5c1a446f18a4a1bc21a4c11d06ea00f42b68733019a0d2457f8737122d0d2601e811d06920dd439b856d0e660d040668f09122f15b42c7c76927690dd601e856d023a1ccc48b83750b1e324a48bc03d15ae00f408e856d0e660d0462a856d16a51cce1a080cd037e1ccc8c883cb219e0f1c27b802b20451cce0df83cb219e29e4151873286eb00f42b68b5302390d262b6891706ea03341a48afe922f15b41ba80cd0692324c2b680cd06920e5c2b9891706ea03341a489cd09d23ac24e6c375139a033248bcbe50afa299a2b9cfbd0afa15cc6144375868203340df891711de46448c184f707da0dd41ac49cd86920d044e64917868206fc4778a7907d61cca1a4c76927a9047601e856d019a523c48b811d007a15b41a48ad70af6414c5a04aef87aa20721a4c0cd037e072c1a484af094a31d44c186ff22bd2b5e38c8ac98a4a416a48bc33b2382245c08e803d14d315ec2bf8a1e922f0cec08e803d2382245c4f5c57b0afe29ca48bc57b0afe40b242fc57b0ae215fc53447658af615c456c458f8af615c4612411d807a217c08e80cd0b1e) (ReplayFast.packedGroup 6 0x7540fc50c78e6e0d041c690c70ab2052438a8e9e86530be40f881cb037e238c8ea84e50b8a073c0dd809928ae4ea49b787152a0a502c194810aa3ab475498a4deb830237aa973c18725cd4fde26593f6ab8b018c7938442ab874d0423145f5828e04fc2fa55c180c64c0aadfc693284956f6264848aaa0355ec2609500a8bf0254a2f4f1f80d20b548f64125824a3c7aaddc3af13b556e69c582512b3956de9a08466ab6b1db49e055b384e6431aad8c679094e0b32a91c67f2a4556be2fd9592ab5b067ca9555ab875a301aad4c68105420b32a40c87d101652043024f259e4a3212127c147049d3c6634382451e31569e0a393aaa3433e748d08f14a61b1ad498655a5867a0d72ad1c131279556863469434aa97090c910424f849e4eaa9dcc1eb27713aa646b847b1d513fc67f88652a03f17cc2f6865288071dac201901ea703176c9c053ada8a6552a953c33f027e4eb215ac2b5254e0d32acfc6910d9556763458618ab371a3c959559981f2471aacbc42f091247427e5cfcb0345565619893d5116e450a2e1c1f10b850ff634082a10cf10de61bc83fd07dd564e24c9326ab2319fc34680cc98ab1a3462a55778e161c0c1c448b18986079443c47bb81f255da133c36511621eec133558f8d12096aac6c2ed0dbe0cb299bc0fb266d4fde20793f6ab17017c7155589871e1b0c26f8678ab0f025c05990d0ab0b124cab4558385f6042aac0c85509dd55fe022847b287d55f63199412a23f0b4c88f557b88ea50fa995c47f265650faabcc07701ce00cc232557785b24842965c4c108da4b2a1c1c0e90105086610c838304ed55d62f68618aae718cc2df86bb0d7e194c213867d0c313ac60ce817102de15242aa8eb0aae3075c948540788361aea918c109246120f641e940708b516f626b85c70b7947768ee815aaadf0d94130556d8cd608caab5c129078d55a633f9360a4a707649294e15808a385243bc8770fd1559e26282e5242150162609404aacb18cc9ec523185da48c2ab1c0f3031a02028dcd1b908a955861b2877d04cd557e236930eaabb186c361555b8dbe14128eed1dd24bd53762a98590a44714ec22c426983da05da00ac4bf081e1232007c1e100d60d9400792112446489c00a8268801f003c00894dc9d871b247614f5b82523d6a929c4c324a555660eb82d710f1555604982dd2421554e2119158a7c74a649f1554f83de05c2aa6c01504c150fe07b8082a23f0ab4186442989ba10a244cc2ad11313ade07e84c50d9213ca74fc631287d235e46b8e9f08ea447a46bc46d08e23ada464c8c911ad151e2a885470e1d552e8088e1f030a3e02512ca25160d55262899394aa6f54dc73e5547833a332aaa2c1d50a6a0572a73d4e71b5d550e9db865910a6212c246551baa360b323e5c1db0f9606d26ebc2051bad550607b847f09ea49ac040553d80be52b2a9dc41d088554d63d691b92a67005c22a5531879607a41e2552d963a2afc1148bb89e8717cc7a154438b82510c073552b820e44c295ec723257954a601195278072110aa92c0632559548604e809b25f10f3604e809b01320f3438685a2a873025c04d9438aa3f17cc993551b803e00c4a8d47ed81fa1fb2a2cd4591b79546e18f8256aa2f1a04988528f807e4a3ca365513a62619da937c4c724dd517e263945ea6371a2446d528d8136026498d5217aa563bea6e6c83f28cd266604d8099133122ce459928d1b99210690b8840aa234ef499f84b6a777090c60350a7a14e51f2190c4bb096e10bc24493ba86271a3418983210732124425b550d8136027497d550784860b22a82c7550b0a175aa7fc7130dfa1bec388865304f618faa7ec2f90ce953ee26f92daa9f34f14314822104b20a42a7bc4751a8153ce12c8628a9e31c4c38882730ca553b631f86528f5313043d454e9821e078c0ad54e788ea3682a72c0f701ea35d2106c205041a0d3290fc71f243e3e72a71c6f5069953860df8f82a9b74a3c96254d985424f3a201c27b0805535623e847f1b29534e17182d51af5533e10294cd85aa098aa65c793298f1e7c3a654c5a95a017c0e754c3850e332aa60c0f1297f53e496254bd83c23e2a8a8c0f722a152ee3aa81f10ba552e6a5c8d931afe11dc1478ccea97311bc23e8d81051e3342a59c71f224106960d2828f034d52b6389929ca4cb1d5493254a98e6a0e42a1ed43d12ad529e34094a38be619d2247c5e30d22123aa50c3b526e1527e17d92048b2f152c8b744298852165c24f549b81ea4972763cec70075526624c8982a92b139426e9360a13b07ac84e549380d2524a714c0f501f203f4714549380d601bc6fd527387e60b5c939548d807200c401580230c71522639b81690acd234e39188d30ec5521ea3f857b214d520e349865ca8ef1394a2b527d898a49f2a37c7e10f3e4912133c2e104cd1dde2678776a8db03ac041546783ae03ec3d9545d89aa11a2a2cd4d328e1492e92586d2a8af0be436048058fa62012a29d4e3031a06047da4df39be606340c08faa9be737cc0c18e74a897045c0ad48bb91760802a23c617276950be20984c708ad50ae01f8080a84707bc0ba541d8f8e1f3a3f6c207055a1fb29efc6850cfe4f7aa0ac61b040a098aa07c7690bad40b6093902ca81701540a4540982ea05cc06784db8042022a235c4db084611aaa03c0130032)))) (q (q (ReplayFast.packedGroup 6 0x104c44e8eb7216d227631194af0fd220fc44e828d1d092d8e0f493ea96b70ffc3ad4b4f85e619bc9bc48f58e0a23d246bcb4f11ae11dc239846f1d392d3e5a78b5b08fa11e47534b5ba22e11fc74c4b4f9d5244625a0d50921d52cc6381870b2b6d2c863b592f895670c0434d86cc947f0bec369c4e90da524ee89180cc92731c4ca2844398d1e245a0a9cb6308722de43b481530b4a574c5bb8939169e160c32585d716e213a4a77493988722de43258b4108722de40a985a52ba62ddc5b8844f26ba193c5b5493782e20e940bb49358ee24f1c9cb45e1a8021cfa242c4e50d8110e60a985a512160f3c5ad848508722cc41a08ee6890b054c2d885af126e24ec1f38315193510e69d88b5a87cf1dc4203422d8d3220720a9c1530ed22de438c87711662574c5bb8935127238cc5a083e716d612142c092371de223e445b88bd116a230417d830506020c2443e8789102a20bc365869d147e49543ec8ab3045a46148f795190bc2454a116c6f5066a454c301843904592ace3b48b79246e23044178a3f16e22c841398ab316821da45bc85810eae24e48ba8f47016e45f251fc771166207cc1ec83f6890b38cc1f38b6b090a2d3c51f95d302a61da45bc877116622ddc49a8939246e22f445a88c10f124514417916d0da61b2c5b8830106121a747808b211b7a48fc43c87cd03f251c291fc1d928e13c061d095b2890b28fcae981530ed22de45a087190ee22cc45bb89390aea1cf477888bd116a2dc44228789228a205436986cb06020c2434e84851e020d841d08f4722ea0f642d4902a9e8f1d543ab907b125241f2780c1530ed22de438c85750e7a230441788b5228a1dc4598893512722c847738dbd0b5221e43e681f907ed12162ba8719126a24e412c827316423b9c6de836b06d216a437a853b2422454c242879524b938ce1f38b6b2ba62ddc5a084ed09d6054c3b48b790ee22cc491b88bd1182222c4178e331e021a7c3648f4707e945560bc95c49e8f2dc449c83cf07b23b9c1ea875d1eea45d4139828b20e13c06ae98b770ed22de491b88bd111638cc5b8878909da13ac3b88b31126a24e4366881d122e0c041e783d91dce09cc39a890306820e841e394a9205a14bc28e4e338e321a64052846d2ba10f9eae981530ed22de43ab8b7707ce19141238b710d32462c17d923e87cf574c0a9876916f21dc45988b7715660c148c5869907cd04762ff811c82a7054c59894911e02574c5bb85d30ada38cc5bc91a9117a1e2436982fb126e24ec8e684f70de2101a1f3c64516e1054eae98b771c662de478085d30ada1c643a088bd0f123d1c78081530ba638cc1f395d316ee15b45bc87190e8222f43c486d305f602dc87f82ce87cf574c5bb856d16f21c643a088bd0f120f9a7a3d13d156538ce2e9856d0e221d6c9c7868d007a2daa396c3cf090f0ed49cb43e7a27a1a34559415382a62d3c2c285d282a70f9c7a38b311dce1c8c78095d316ee2c0434c8b7102a62de42c4872d2735054eae98b7707ce3d1c5988ee71e021c8c580869916e21a7c34e8b4102f224d449c8153121622f42d488450f121b4c18492110c8a1e545b585751c6610dc92e84869e8f1c8c78085d30ada16245bc873d117a1e241d995d316ee102417d86d287cf24dc49d8f4716620e742ea939707d20f9c1cc4f47874a2de40a98b5b117a1e24ae98b771e0244f455991552725054e3918f471681053e0a9814f23cd53ae38994ea93bf15e44ef55d58d0e5212ae9d04f0ca22de4ae98571169e16b45ad55d38ca22de48d488b710fa19343248b6b16822dc42ed84370c0557462ed86269d533aa4894552780ca549c12b55cf8886017c25b55cdab9a32dc3508cb8ab9b1a4c34c8cb49f7340547dc81811d11572e3448495087e12e2a9cc08f00d203aca9c555b89b2556aae4c5e30d4218a2ae3c1d903ae40aa9aec5db1daa4d746f84ed98d263b64a3e55b58cf219cc17986c2aaeb1dc4a1a4b0196021b2a9c0c699270148ae049922aaa0b018c22154f9a28a3c1aa71c2a7043d52060df90cea89f3fcc7cb81811c954f7e0f483eea6df0ebc99d5313875645c297cc3ab06b21c1c3a9523b9cee21ea7f6c3391fd9468e8d1836aa45f1a648c551d58cfa55d2863c5db119a233c43e888929f137864448df09b7708a4a4049dd845221f440594e30c091bb62ec86ed289e19d2471d5930e124e822e1c58728610ca695592f88633153c816427589ca0be40f881cb013209d40e781210652475447187150eaa170c18c89dd1b764dbc2eb810b0342502a6ddc1f11b76072a2e1c8e30eb20ca48ea82f903e2072c0e7809909ca170c6f0862507824c4a6f0c7130eb21c541cc95052b8a12ea2e1c09903e2170c4eb83991bc1238e19491d5039609d40df88e327be5212831c325081136ee0df922e86530ca41e7868f0d890ca62d2871120c6192c194427583e2072c2728dbb037e06ec0e785c504ea0074863923b0291431e0f881cb037e13942e282751b761cdc039834100ea0e841c646c5903a3cba194c4e5260256d4362427585f207c40e581bf11c613942e281cf0376026413a93010d8a1db49b793c10cf61c54a8281cd097509d68ea93df05f207c40e581bf11c636ec27285c5039e0f040dd834101320ca42f98679073212ec0318e2b04ea087c86383a124cd22ae26088aaa8af) (q (ReplayFast.packedGroup 6 0x68a100c771081107ee2d2905e80eb00ac03a8073072623d475340bb840202ec0fd418f82a23edc0ec818e8a1701cc0388e87099a142a4b2c471204d25562c484e690e31a4495446c5a3d61e4493b457989821152285c5ab10e2483498784550a1614b21b8c09501223dea19bc287275500ae0158579075e1c5419b837125061d7c2ca4371866e00ac00d8371132e15e41d789a10ada25941ca8949228222d48a28f07133915e61b8802b00360cdc2bc9283077601cc2ca85910e6e26342d6947a8af31d44015437180360dc42bc443986621c941ea8f15119a233c7f1880b1032490c1b64371803610e44c48649133a01dc03a83710d1e1a4c7a085f3133510e619b852f0e764a0c2c843718e760cdc2b6801b12ca01d403986c50e660f3c4a4834129510cde015801b12ca0cdc7e4828b133a265c1438579087213a41b889890e3a492c18295b286e3006c1b885798c96268221cc01b066e26542bc895513120dc603b807306e2555c2d2843892ab01d403989af06e2169448583cf12ee3ddc4aa49958c8a265a2bcc57900561c7439f88c1105e0a2c941801b088e3cac14395dd1ba2243a2bcc02b0e3a1cfc45b887d05160cdc941801b00ee01d40388447132a15e4a1d905b29ea1a54894840d08ae46c441f8e5721321e6cabf54f580560a2c39f88c1105e4a0c22395dd0e7e22dc447801b132a243c82d959710c13f2619b801b0c92265a71ac28b2b190cde7e483370056006c7978995075e0e8c14582871c6a252419894f5045256ceac6890e9f930cdc3278f2e866f0cdc7e4802b00361c6c39f88c1105e4a0c223828b2bba56cc48755dd92ca01cc03883051be6083a19bc337003619344ca4fc98036267219bd5dd066e3f24015839512ca3e9445a914500363c544a44337866e006c4ce8e35223a243ca8e84fd13253f260158fa52bbe22d48a2839512ca006c4a4857f1f9205544c483710b4a36f2aefd283088d57762ff873b0c361b1c3294fc980ee01d40398fc91f3d4a0e01583a12505576638d95dca50700ac00d928307722682941c02b2bb24a0c00d89490c9a006c4ca921f223a088448795db863e5632941c01b12921c7c9418e350662576c4ca911d236a568c48755dd8d221782aedc01b129225944ce871f0c8a1cfc4cb94f9116957661d68e34abaf1cfcae9c8b710165746ad1919eab930becac655b3850e563605b956f8d1a0b3aab0c1a127954a0e1d6802aa18f06fc49944e780e6139a844c17900e601c4014801d0292376a7b8d2831f693d0e19d93b080573d0c0158993003601cc03880dd088e4eb42c88dd5131903760a18f7080573dc40988f431e5e006c06e807500e601c4014801d005638d40a481ab0ada264c4c6858513121c748db832f066206fc4a481cb079623d405b93a105513dc603980710346376c2234f439e8601cc03a88f5246a42227a1c6510c9e3dc44b280710e4a006c4ce89951e863c5446887890d9a0bec32590c7132d3d0e03b80750d1e1a6434989971e86266aaafc5db089e180c5048df09f93188c7e4443980ee01d421c8f40aab71c3428d954d854e0f2aaa2c2a1273a0f24385834103e249e48ec553587861c3a78ec27929d9064e0fa8f1d01ea064aa8ac69509d61b2aa84c03700524eec7089220a9231d542e74ef7a9223bf407e8ef6a92303bc07890b4a8db1d54204512f898a1344265912ea3733c6c2b78bf2802754d400991b8a493212c9fb4459899e1162472c4c511c944a689486c92191483e25f84ef24920282763cf911d8d3eb603784cf241d3e8e7d683f31f454d96387851b8a36146401d5209a41220da883c73f116e223c2f082ad0cb9123e38d848e9fab0ff426f91d89eff0fcc3f54f798362441ca0041db9ef2074c0ed8f7e9ef33f547bc51dd830a477295cc2a125714d2e0be9538a40342dc9b2934a8efb07841b2877d2401253604d894ca4ff024493f51ed81ea01a416c84cf23d94bd606780e30a0945a697a916895bb15ec56e5451893650aaa25d24f126550ae2d785a0a8030104079818700fd4ff604982d324214f1e0848504913b440482590f921da227483e5285a22e4a1496253bb872a46b27accf591ca54ee6217939b848e56729aec4992ad1468e8d183f6a69f47c48c9524787ee491c91b52f59fa2555a122c06525e908de11b82450075201607c830b100a07fa97cc0f31b9d4b9e0f09560a5970e8ca1842dd85c20b7483552b7825209a28cbd289232d2de60e98b78a47f1c84ae4493ba58624ea911c1d325cd4806170956ea34f1334911517d830655127b0c67b1ec100f62ff803ca22f131ca8a4b318dfa2cc2860c1092ab542de260955ea0330424ac64fbd875a4eea7afc0eb28553d1e19193fc9e0300fca364eff89be4ada177c07505dd009e019802691cb03e4472405780e2015a374c3470dd105fe087817e9dcf0d147af4895813a225275bc71d20313aa60779200810b06340424027803e009a753c7151f793a7633d90c08ae7217c2b945f7868617da74cc771292124868b786e1096d19e6339867909c62482719c59b2771326e03091a696f303b40fc4b7783b6512a5b8c75709652dae3dc92272a9a4d3a44ecb6b113a3bfa5b5c20500ce47ac3c880492af63a14a37828d216d227610280670fd220fc31192cb21c6227425390f4913b081403387e910b6) (ReplayFast.packedGroup 6 0x14945c889410932526447e854092832ce488e8ada91b748dc45b887d1722252c19d88db12822b2c627494191b614945c889411295268645a9145116e223cadf935312ad250679180cd007a2c5c4f548db9296236c33f95751879236e4a59237117a1e245c887190cfe266419d917f074e0884814940d162210bc2e584970d1e3c1425941fb8ee21c640fd85d7079e13a41f382fb2495149691b88b710fa2e4438c894b11b62e6c2928c4b1282313a292c771261a313c2ee905b0a3e14943469435193e2d0a46dd237116e21f45c8894b1862236c4a08c3a91b7252c5c88c3118ce0a8434088db059a26841108ff5246930c63b89325261a3abc618530da3ae1a04150948506921c0437e83c51faa1bc2625cc6718963ffc110935698cf545c63352a18766165294bc6f10c7144a61d9820098cf1a0415092710692319a5c8cb950e322e4459e8331236a04c472150518ee24b0a721d4d11859319e35b86b90de2039c0db83c89723252c19d8c37185a390c9508dd529a216449f29128962f1dc499249a193420a84347905118912b2e633943a931f49c41828ade92972c5c5c8894b131e06fc38f9237116e223c94b8be3164e4474565930d079e15041e4848905260a849b68be0a61b48dc45a9145103a394c4ab868f17be49c45f05297916a451445b888f101606fc0138dbd0b4a4e4c4b889830e1a0a4c24493b112664db48d894210262006c8cf8152931f2f6491b88b5102a451438f83d51e2a36f42688c331672263c783921f0f0e3f1494b924706120754a8c4b179722009c19d8b1712962f6491b930d1865268619d824f13414c3645a91451e2a1a3c1ea88c1105e1c7c7838957185e30c4938925115b53ba6121958c93434e740dd89a09723252c5ee83d5188a30dc6168dd5184215c4399902b0d261694a4c8c42962f06fc7a18077194e24cc98681f1293200f24a5cb9517362e444a58ab91dd2447458b4ee9837e0cec7a18ca7079e4c34774494b8e32252c9ae8077162e3fd42f093618442572203bc1bf06763d0c03b81f112654d7634786990d262e5c9388b98a63f1694827531586360f9a955ca0102a53ba67388ee923861a3c955530d8ae6050c0e452ab97324d745cb49498d262522950c56d126a417c1d485ad0ae54a5625281cea52715fc5234935a3ae24d482f41fb83f6242a941c2431c6949461828ad2a49f1adc35c80e6a00b010c6e94997932e4d8251fca3f2a3937ce6f9900496072c0c0a95235968a3ffc59f5231a956073a8fec1e90baa12bc0e551b183d207228abd5c5039d44ae9448f2b864a3caa894cc21172a29bc0aa83a71f69434611095da8037006caad494d80362532854c01b26c9146e00d851a9d8f006c7634c9b8036326a11bc01b046d426600d944a8cf3006c33c4b6380362d8a49ac01b12690c5e00d83168653006c194508980365692842c01b2b71049600d81248dcb006c37245f5803617d2813c01b26193fb600d95869fc7006c8fe4fc98036562a7bdc01b27c53dde00d931e9eb7006c918431380360c4a7a0c01b27153cbe00d94429d93006c7644f2b80364a4a31cc01b0c713c2600d93a69d57006c8684e2b803638aa12ac01b04a93a9e00d8fec8de3006c378433d80360cf21ccc01b073113ee00d84fa9b73006c6dc489580362252652c01b1949395e00d924e9c23006c9504dbb80364faa41cc01b10712c4600d8e1093f7006c98a49f780364a524f8c01b22ad039e00d80e68077006c01d4941a8fa50ec2178221128126be388899a9353192c53849a189ce47624cec4972a09266e89192c30239265e8b7863e93271c549e0498d84423a5a4c4c817233925de2c4940e92ab0c6cac64881844256aa3fdc7fb110244e430282930bb219d2166c68d016e0b324a4c789293e1b324a0d51d23a256340848f44924f006c9d081c3272a126433d83c1065219dc98a8501015302a425b490f854242a41fe45418a8231d247bc70d18e90b9e1738101065923c6ae791888de71bcc1e093a0914b13948e546f38cfe1264ac986770be64c02285c8a12551139e00d92aa80ef093c03b444780362c421c9c0ab2571063e149959a81bb1a043ad4077803625c49c9829d0a3501d634484ba805b006c0a38f088057047c0b8401d9eb605c200dc02b003a006c1d5802d22e1006e00e802b076a006c4c9801d12aa01d2016c02b003a0ed40164075a11223c2039c471210901c62f18eaa805b00ac00e876b114900a61d39170803b3cbc016807300e2262400e8595275a00b447b801d805a111c7978989005a01cc0388029003a537c9d68131029215b42c880750a5e006ca648949228222dc45f898d10ba1f0c2d6818f0a1500b64c9899701ba00b44a0899709ce15b48d48977072604c401583270ee222dc45e887d10ba1e24487852d0de6142430189a900ee4aba487c8bd0f1222dc015831b133610dc4938dbb121d266e01583270ee201dc3ad868900561dc44fb867f264a27c203bc2fb00ee1c4ca7f912b13ed2506015807300e2264c2c29250805b25dc145802b13360a144c98771134225dc015831b005a00749c789fb1282110c21b9044933700ac1d980dc932f0ecc015499584a20b3a03ad23500e925de7978977131300ac00d83b307360e9c2238949124e56544c4898d1baa264a4bbc993040200aa1c9c07300e2))) (q (ReplayFast.packedGroup 6 0x1a8c5308a570a120d8e2f1807b089e18ac1b188de8d47493439e88b5116e1a8c39d8591117e1f0c433885d02aa277c1438ea70ca617fc28488df24da2f7c0c88131275506460c8852ca4db0d2c926873d117a1e24445844f17c60c2c9d593e51f293a9e326873d116a451445b888f10fa14247538bdf28fe3022753c07b065e47a2351c73b0b220eec4ef8a611462142435149df9d4e50244ef480194b25134594430b8bc649b424786912bb2567c103910701fa0c2c400822e9d4f277c9f28ea6abff1a64880506fa0de1cf27fec5dd2be51a8e2f18ffc88a7178c35184530c4d49b62f186a524d957ee1638b9aabe70dbca3e55ef885e177aaf5c699255157a639e88bd0f123c22aefcaab10e22d0a556c78911162d444388aacab3722d48a295eb16e555ce01e93ab049632a24d5c91d167e29c461188b7101622d47ce89ab233d55b611093ff85920b3c89d93fea94357440a94ab5948201c451a4aad955a01c455a42c78bc6123c34895d9052618a417d82c704b24ffa1e6c3cd2b3507ee39d81fa88571c24215540581f65012583c0fb160d22ae07988aaa26b13f489a53ed8ed6528295bc381256d053e035814e8807046c9f6439f873e100aaa1c4bf2a8555661dc81a69c2700fc709545f80de517a78fc0f51e3d4cae27195728f97045c3e548bb81ee4caa437c0f31175077e0ef886e8dd300c4374417f808205faa80c4752a0153260219350a66f03e4aac528983b24cda007c2e1001d10ae215956c8eef0b8c3bb4b0783b207f256ecadd160d4216a3190848c734a2431c40718e4e01c212ac2552b2551ee0b586490c8a5324a3d55c7a7aa298aa3dc743116e223c43e81531e723c129c4c74320df22dc447887d1e731774a3e8f31a8760dbe21782210bbd04ce5e2911d1589004630d801104460cc4460882f116a20548a288bd0f1222dc3fb813306de26acaf88a9a9357013440a8331280657ca1b7d3af13f104ce53e89ab18da54548c692a9041e1a5c0f9817b23de0dba008ca2715d6013445a88150662500c45b888f02660554af7836f00224e24a57815f0461177e1668f7d23a110ce21985df0c053c860a98743116e202c43e8f391cd60d3c1108bc517a21bd401e8603085e3c84ac64f05963e2db4af68b2c994b4f940b9833f06b5302e2bf857b14ad2c260dd8ca482d705ac4d0c2431c6a45c22fad53120dd0e3691b8949117905ae322864902d507d638a95c11e624c0a0b5d32f02d60e3430d85f503ea0e9c066917110470a1410041f58e32577c39e88b7111e5784460882f116a205401e8caf178e303454d8c6d0e663cb41ea8ad302aa1a9cae381f5233a57a41b446e58bba416c28f87828beb0e3439d80cd1baa07ec2bd803d190d0e362fa83970bea05ae19c8735072a09cc1c4838d03da3c1419c8735072a09cc1c6871502d6111e4db8999088d1b4e41185130dc917d699785f50e7607ec0668c0b0da61c6439e8b09134200f45e249a1917a1e2434989a1170a4aa45604c0b8e3215d42c08a7d14fe268491b45f58e7607ec4cc85f50af62c2401e947a961300f48d488c1105e57ec584925118151b4e1d386d2abfb0e642ea55fb9ce257b4a21c3cf28853c2634992a8867b0eb419e8f08843f0a4c10f5595ab2a2db2afcc1bf29a24dac01a8123219d57de58c8956abeb53245b655f3826657baaf8ca9925ba297a7e5c3b31f9557be40a8155233a0dbc10282e104c61f843bc85e70a1e1e0aaf6c6930e6557ae0a992dd165d3c267848035088d57a619a94b6abcf32bc65595e58d421ccaaf1c3a712695786507937513f1388e7118152abbf15c42bf8a80ab2b2f1c54d959518d92d262b88b48abbb0c6c89455b9949a0f5452f46c189b21b0293cc1e924f156ce0dd803a989323bc62481b725da039a9c5d38b16d12e862b88ba09167045c4594f1981623c62592c1c1164a1684386909cab5719042d055878e36561aad2c33b23d14e3634187132719562eac982490472562aacdce572761564e1ac835f028e0cf2ac5c02d067a0d6a9efc33b22e2562c9ef9182ab170cec8b893790789561e38e871f174955d6123958caab7092cad555578e321d82a8bc3d512ad53d62d284e90ba1537e404881523095326198871f2b4646daa26c71f06625132a4fcc75112a329aa3dcbb9289737545d754439e862fda9f5c6a70a394f8e8bb8f8aa74f047caa753a180ba01840e7538b8d42470a9b6c24b24414d96126823b0075265634589948a2f00b49dd439d8e2617b428b4165873a0fa40b28386a6bb15c45f44ea79d0a3d540c3901093e327c42f78ea6a6b7140427c80e6a6a74654582530d863e3742943c31f24970a84a39523587c24a1a8bfcf050719427e06780d30b81419e067935a9e470a7416443ed87d60fb40734f0586720ddc0b8811f06b5319e20d914898973ecc0c08e82987715c461048038afe15ec519430d90060c32618c1f101cd0d167ae936a82c30d140b04b91a05a0e42588c3cf0c192b2e1f0839b1ee927ae773902292833c548338ad291fb13f4ac68c552a3a0194a9d45f5874e40a419d917f0472092438a85f5024b049484f46d38e3224d410093970ada0bec1e7873d205622f42d287890da6473246dc2932905149628a86e483f714945c8894b11b6250447e80cd007a15b40fd494195ca44745a148fd91b6) (q (ReplayFast.packedGroup 6 0xaac6de87332bca3cb456986a70d52076448e8a032b31064e310830b0326191438f873d116a451445b880b2bda1b948cf94650a421a8a372ce231e29188638f830b0e7a22d48a288b7111e064c008862102d61b9406688bf867637548f48bf88dcb092c38f873d116e223c39d868b28721a94372828b273e10fc12a46e5a54e1a2c4ca950701620a4c84284a7269a2ff49698bf88d4b1dcca7546218022188438f873d116e202c6ea86a48c43188406646a59656519452d46218e760eec38f830b0e7a22d48a281930022091c345864527fe0bec1a88c1317fa237481d430b8c9a064e0c986210d4a0c2c0b588be86171c7c39e88b710163c14a3295ed1535064e0c9871f061605ac310873d116e22d4460888f228a20bc37280cd0f871db434284fd12811b96ad28c088c43064c01e430b83261c7c39e88b7116a202c8a2803d0c42033498f8dbc83271b940c9830b02d61f0c45fd5ed2bcd1f0e753830b83261b948a088b5228a22dc40587c30e760eec324830a8f8757d478294652be1177e8a088b50e3e177a372c1930d4b1a940b58c090e3e1cf445a91450d42510ca0b46a58e3e1cf445b880b0c43297ca328b2c83230eec0c845df86621b9229fd5ef28f90c2e0c88221243e0f549c541938e3e41ba0c8c31f0d0e4ffa008c011032605ac0c88b8914a22e9c5e59143117a1e241858c1d158a57ac3268bd086172ab40c94191832605acac380110e7a22d48a285df0a7e18840c985df02d6561c008873d116a219c8a286a503222a7c326830a8323142412595870e7a22fc3e188b510ce22dc42e873b02aa237c2c889df0c9a0a2c4ae844f032204c4ab9495d95c6313c9d5830527ca3eaa352c16b1f9e304446f844f17c118860c985df02d6561c008873d116a4514310853f98e22fbc326853e8c4300440c9816b2b0e1cf445a91450bbe092c39d85910c9a18845528a631e0e2a7a310c50905561cf445a88670696055446f89df05160a3c13e924d1bfe3e547d58f9f01ea010c16a86211b961f5c3ec91eb0f26098c22780828bbf064c0b5801124da177cac3873d0d4a22d4433815511be00f4654844f18851a9601e8c6a8bbf29cc54f8a99086e029229fcf0718ed114e54f830b9e0e2a920c9c01102a6064c185845314a22e9c09b871d0a122ecc8db878b0d120cbc21781bf1526433a229c01102a60c2c0c9871f06621cf445b88bd116a230440595c70f122054433882f28061934322946514e6240453f8a9f154a28ac2278ab3041e44f4954853f03b2131427691e48617064c38980110e760eec322830b17962ef429e838f0b2257fc5e841938022054c0c9813302a61c7c39e88b7101600f4218d4651531064e008815303260c2c52881371e410c2e00882c78e8622dc40594a0832700440a986492b0e1cf445b885d03262e645288ba7178a04dc28484370a59064e39d83bb0c921a1c18f801102a60cc4ab68ee280230c2c008819302d6561c39e88bd0f120b1c218864d174a561c39e88bd0f1239042298bcd141a2b0a229c5e3214d10c61638c1d03250b1e556819380221cec18583bb0e8622f43c485df0c8a1934ac382c71c822e942188b2314a6064c75044318e8622f444580712bd22b0a0c9c5090e8622fc3e188b510ce22f444588b710ba2c8c529895d179a2b1c09b85e308a63adc2278223044e064c29686a511be10c40a74ba5972e2ae44388b9a858f1914ac3864d0bfe1d0c45e888b048e1a2c5f88ba9058e2e925f8c743117a222cac38bf10e76164482582ab27fe0a3413d8e8520fa010c10282310fae47ac1328f4b0bc61a9475b4bf1abf62e5a2efc30b0e8622dc43e80110bbe31840fd947f17e25652630c5df0e7616441dd8d8702312ad601e8b948bbf1d0c45b888f10fa1cec2c883bb00222ad40fd947f163e29345d1813727aa1c747658f550dea0884ae285de956b1cec2c883bb1b0e1924343831f2b0e14f49ff822118c22ee2008c01102d62ad41258f18a81306442a143638a121c7c1b14f198e2a1cec4cc833b2b4e4eac098813f1e821a2430c8739085e1c3c283878a983b30741258e34983b092c8b84ab580222ab60b58f1913571cec32940118e76164418580110c8a3c6460e89ab28121cec1dd91412b36450445e888b156a277c5565409a28222dc405919f28ca1484af686a29357450445e8789116e202c38f89ab0bc6577c64f93e18a42467a60ec73b0b220c2c1dd80112282230441782ab048e02dcac693cb05f60a349f283f928a63072008c73b06163c648a088b710161c7c32981fb290e49b47828f9d0022467a936cf190e7651ec3294f19a4da180478c526d9d4e3c6639d85910776361c08c873b0b220eec3268d871e324ba4a8e953b18a949360b993db27c255aa853c6a11d6d3a9e12195da9c832ea45d2887115752fc65068ac097db31842ee836f214d2a868a088b7111e1c7c46ccc610bba429c400c36f00791a8e55088d914810c2e926873d116e21f41858b7d28fe2e143228b7d16fe493439e88bd11162e1c038864d17150c2e39d924d0e7a22dc2c8887d061605ac1dd86490c8a07ec35189df28fe2faa351d47f14bd0c2e39d924d0e7a22dc2c888bd0f12222c43e86a317ae2fb4a3f85e317d620041a5824b0c9a2fc4acf86910616189c8258475051e3902351d24d0e7a22d443388bd1116) (ReplayFast.packedGroup 6 0x4d4008813d028a10ec29786a70e3e1cfc45a914525ba1c7c39f88c1105e22d48a28afd139227141ea8ad3248e3c546de86a90606094209ec33d002204f421d8011026a0514353871f0e7e22dc40595d1116a451496e8b5c867b051421d80111f7a1c7c39f88b7101657441b788b5228a4b745b641458c9a004409a86a3026a0514008425183b24faa0a2c71f0e7e22dc40586212ba20dbc7de8b60827b518c1288145027a421421f833c84a30944346835d0cae1c2c503465784a2518c1ae90890e16397a21dc695026a004421d80cd002204d434a8657087716146ea871f0e7e10ec5fe46578e761a5435281350d2a004432b85850e3e1cfc3e1843b18191f0ea4381fa8caf1c7c32b47338bba3cc482d46a78a26527a34ac695026a0044351c62101991a56326813500221c7c31086578e7e22dc600888f0e762d4c5f646218b0a523a2f4c6870136025ca8d82ca887722d48a288bd0f121a4c8dd94f50d9510c619d8ca6826b04d4185d32f0021088e755830b007504d638f82230e7e22d48a28135086210ec5a445e78af615c459b443b8ada15c4a4792dd16a110c638f873f116e202c8cf8527026b10ec111801102f204d432695ed0e3e1cfc460882f116a451449e8b51127e1ccc6de86a70d523cb456985a9109104d6008843b0bfe1c7c111873f116e202c0bc8331233e188409a8521193e01ec2f385e90c8a1c7c39f88b71016467c098921f009a22d440a8331280624743bf87dd046210c4a688c8c88631c7c39f88b5102a0cc4a0188c1105e22f43c488b70fee4ebc10792a9060a44f407d86970d2a10c43c346218c9a10ee21d86210cae15c45a546578e3e2b22310c62108a715ec61d443b88762a84229871f04461cfc460882f116a45143e18f048bbf0c7c47e443b8e3e088c39f88b71016467c09885df117a1e243fb86572ba2148464f94d1039e321c21d8af68caf114c38f82230e7e230441788b5228a1f0a229caa116c21c7c39f88b710165744066443b813e4aa418286570571055e1e9815706d90c5e18b86ea86c700e418f82370d0e3c8a111c01108a6556c2298f1b06c619349e5871f0e7a22f43c488b71016534421d8b2b17b22ff4567896d12d62f9c198919f069a04e409a8c9f2a2a39c475283510b52088c2f383db060e479a1b1c71f0e7a22d443388bd111622dc4058131233e2ca459383630c8a2cba229c6a300221c7c42f84531e361cf445b887d086a22fa229c01110be1c7c78d873d116e21f422988bf83f651fca688bf688a7004442f8f1b279622fc324871f0e7a22d443388bd1116114ca4383631811217e09881430e3e1cfc45b880b10be467c45f8b2d0ae200f242fc71f1016223c8cf8b2d165215c45f646a3a6ba1a8c5f4871f0e7a2f6c45a8867117a222c1b1864518052006aad80108d471c7c9ae873d116e223c43e8c010bba51f4400943a88a71cf445b888f11b22f72008c01108a61a8c2bf8a508d47114c351871f14c61cfc460882f116a451447f890107aa3c546de84d115a652cc07c82d903b247922c0c1530262399a229c01108a616042bd8a468b0300442c0929308a71a8c229801110be03342bd8dd514d5217e42f8010917f2ca456693fb17d5188638f873f116e202c45f919e88a71c7c00884530e7e22d48a286a30c4219342bd951714e9188600886211d4e23762bd81fa8c4300443108802917f14a482d436f8e7e22dc447836e8d4715fc008436f8bba416c1b791528c431c7caeb445398160042218c3d323c90c2e0dd91b12131064ea8e8e2b18a9064651f958c802300440c98191177a37545d942c7885e04c44d84191832600440c8816b058e114c18591a9116e22f445a888f0f1245146ea88bf157a2ed421892a888a7064421a82c7832205ac0c982c706162e0c3a188bd0f122afc5df887117750c2e4d08190858f03347538191832600440c882c70616114c3a188bd0f1237545da8f091579114e6ea8b8088632ed43488bb08617064406642c78c9a00440c981910e8622dc43e82c7156a51fca2542c78322064c3268743116e21f45dc952d2875064639d83bb03261d0c45b888f03220b1c123868b0c8a4ffc17d8351179a0b342f186a11de50b1e163801103264e24a2542c783260b1c3a188b705561cec1dd830b0bfe091c345864527fe165417d904b051a09ec742907d0086081411887d723d60994377871b0f0d0c2e447887d1e722ee20c8c31f0c9a23f4326819117710b1e1558193128a251c1638b8b0e8622f445a8789228a1a4c1a88e7123fe4b3436542c78c9a2e140c8c5dd0e76064428641938d46064c185871f0e7a22d48a28011058e10c40b580cd11ba37547838c8a88630b1c351819306161c7c39e88b5228a22dc40581530c423e84218864528ca114a163c2c704861a8c38f873d118220bcac682fb15a523766ea8c908dcb1034a8042c783260b1a351c30b0326305c4be897b14c61c7c39e88b5228a22f43c480110a5e1a8c0b58c111da6394c76a916d23160f6c1ee80fd09861472351d44d02a50c2e185860106161c7c0c9873d116e202c0a986211f4210c438986838d0644fa310d46514550c2e18f8ee90e3e064c39e88b710161cec0a98f9d03230884324819083271884af68011061618840c9816b0d4603346ea95e519191a8e38f873d118220bc45a91452bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c34791c2929f1c544cc833b22e240a4ac58249027e1492302c9990676562c4ed80cd0c0a172a4a5c1bf0a3212742d1494581ca3cd24a0c515206123f634a93ad11f922561e286670eb5181630286510676276c0669029133200a438a864b0cc622541e38c49038a1364a3a893a912b4b6c17c8f348c0b0cec4ed80290e2a08d436a8894846b1dcc49d422f8bb6189c5048604800f08bc00382348cdb092c8ea466381a2034c3614215871e139c336866301ae0852176c2ed0659211e1828846885b1274216493f8022573460a8f15179d24f64a58be507aa2e72480c7690ea523fe9ec85d4867b0cf470f48fd968e3dc452246a781c2033c19646959e664b241e343a78bf20e9a10ac5f90fba085436143a7892e4c9a1afd411011601541af426984d22e721adc67f1001050e1cc91cc8053475c1d3802904aa092c353402996ce0e9c19d835b028e04fc01491d702861a5438a86530a4a562a014c2850051237e31d8290917f3ecc86c836520f522564c980cc84d331441348c528a8f18bc2a348238aae17421f4c5ed0cfa19e21c4c389112a11c423d910a87134414745847522050cfe23d8475217509a6392850c848329a42be8a2e82870e240a1828d0d29050e1d38389028624d41008283180e16420a1c3a70712162c1348143027e051ca9594ab01160c942048757097612dc120917084d30e9c1c4934306be0d6c141833f0802073c13483ab834e52aa1d4c1f123f90e261c483e90ed60ea41d5858d10464c4a1f4c3890b161dc41d4859087130e2459082850d290e2645f8b67074e24d41c48617087e4c6cac9438991be0e9c49a88bf16ce194c8eb958b07120fa447cc41f0e2a172c19d8e9e87132d9c1d388df0ca60e2465293ac87d30fa454a48bf917e0e9c344824b273d237e0a18e46917f2d9c1d388bf0ee21d5c8eb958b11be12cca8e84970199237e32983a723ae562c3b892f50052090c06688d98eae125c2e584b9015a493a45fd5e30e2a24ea1d4c143075122eea57826305aa434a44ace8d08da3a42440cf8307c20e1e8168386909318d414844eb89d62122436d16f282627a240fc81f1c9517f66fc85fd10d90e26139838890db21b46fd485f9d9e3a3a3dec443083a12da0c2d07d030a3e5a185c7bd061521760fd8a76909343b44bf8e84903f41dc23a907a9003562433a47dd8cea19dc04e84e68d2b0eac3b5840887530ea434a8404867b0cf480747c381da4782158d0391dda0ac48354697a1ba3edc1b2907e80e701cc34b46a98c6e570a353c689087e4e7a1f4c73b02d6194a1c4c3390e6a0e241f483390e6a45fa352c63726820854ae142419eee107412084428d4738f471f846d1c751a5e72a8e4f08da394234ac35b256e068a039c07308f611d4841407380e6423a32bce6d08da39ba310c0f303fd17f623d84711f8d16063b890628a1b1a4c580435d96820d74a978e8289db43f48798659214913ae2758e8308e639fa275c4770bf910ee102946f29990c2e18590e286df1c8c7fd435daa0611b473e433d88f64022185ce8508e243b2128d01b0e7d06f64eb85d0828b21f4447947d25de218209ec7190d26441a09ac71d214104ceac694732a3a3154108809b00ca10747554011826a04f400881330c9a2f4438c895912b62e240bc9237117a23043c4882f028a2b149548305227a083c34f869d04a1051609e8135028904ce09e813500222f14185813d026a054c0998145816e072c0df8bb2827b04f4322835d028a00440de8585026a0cf40bc8719071e1cfc45e878906de10ec880881d206e0a1c145828f20d2434ca648ebe88771a4c3508bcc86bb00449e581410276475c1ae813c86df15ec5d28b7c86bb3d049cd843f007608fc14e82cc86a3130c45d41bd837a200409e41bd827a04d400881bd067a1c6439f88bd0f120d445bf8abb1e122ea21a8c73f116a451445b885d1016004409e81350ae214241a8835d141a2af439f88b710ba004409e91d70d1206fca689419026204ec7a0852d085e18648c1870d112a168a1aec6891646257c5da81bf29a25064098813b1e820d4c772852c86a325144a38b8b156e47fc4ab83510b52169c17f8307103d0cf6326813c837b02dc9e581cb026204ec0a091d71e8206f40df8b9e837b15c428493b90f1504f60a28135002206f409e8585067a2ebc2d6934d0ba2050c94a433d802206f4185cfbd023904f60088135037a050c09e94d1175d04f609e81bd828a04d40de944b037a04d458f8ba30e3a1cfc45b888f175e53440df8131236a1bd4197893307963df4592425181f609443c341bd823a1c641b7413d802204f42ee888122a5051609a873b1782051409a8011019a2eb40bc864d016e4c6cae5830b04a608fc0de803a861719345df8743118220bc45e87892b1a0bec47c86cd172613ac27686971706254c4a783f907ea09460eb91e4828b04d40a28ad7177105160088135028a2ee42ee88810a19051609a814517722c74a968ff4828b04d40088145175a1a9c5d041458e8622dc447887d17721774af9850c827b05acac3413580220514aad8145027a04d40a9825106621c7c8da81310e7e2304417864d29a22bec9288c9084a304d40a983310e3e46d409894d117f50516185813d026a054c198871f236a04c4a68811d190904f609a871f00223ef42c093ca826b) (q (ReplayFast.packedGroup 6 0x473474c84f70de24e5c1f383c7036e0fea423c5a51d8a4e5c14583e69047413c27e868523ae0c9c7df83e713f602b413a434986921bc2204c3b308111fb60df93932842006a30ac7ed1d5515ae92b861503910a0614080e7266246c40f88f270ba611942b58590900b1f4ca2b46d384421b4a3f6c2a70c711d9634781448caf1a3c93843fd89320ff448787090cad1bce96186ff0dfa548c9ca868f18bd1b4e9be8ff71ba10a0633d80e105e20a02300c6991d6d0fa6a8683e886c700c41b144df86ca1802215c4df08550fee1fd912a880701ac20146b3805a4b52352c0fb24a519b6207954287531d5c1d44657924e1bcca4c460185c22daa2fbc4711b2d179e34082a123b254c492788008a4b5114a85451b9b9a115228bc2d917a5114e39d8b3b223a2b72223c4530eca44742f341618e0605847a0443586822e441e343af81e2483a1d6c26d29c50ca639b8328872f0d041f093cf042e0ca21cac2a12b610cfe16b83f310090ce6102946f00cd09ae1598efa82d706744b4413f8be6265a038c49301cd00be3848672805b04fc325813f005e1c5401680710a2617dc4cc813f06721c544db851680e304fc01683390e2a00bc1ca89b702d62744ac5402f805a0e5c09f802d0e6a0ce40388273204600bca844239833e212209fc71504720ebc09f89e523ae562c19d89412b760eb209fc239075e00b419c8731072e4eec9b7813f04d509de739833f0cad09262219112847305ac38a8999067600b4aa5936d244208e412482771d8e5424273844688630e6425b4277805a0e548d6954b0676266438a8431086a1a1498b958b019a172c24b86b30db612dc0e280ad04ed10c60169221049208e41ca936d2a960cec4cc816b00521c548e095092b1610c4223c11d29023222218c67f2586139c2e584970ee656d427284d90b221742216c4410c310eb62fc80cc84d709e4811424b84d600ea0dec5951192379a0b5c9a102d6092c0de4387808655ea0b5c3870c0205aa1c3c16b00e2266438a93172b161b542e54329870e0f1a140d0270ce909de1f683c684d7146c216407780ee5482121c03b093a0ca20b5c02d067201c438a89ab0e6a09cc0b585f31dce0e5c22389ea83eb4d549b98280837b4884016414789ca56d203bc709221d01c61ca802d837a0ebc0388525005200444cc8077005a1c5429e8c8080e300b4326802d0c02051c014833b005a1ad42fa866f037a0ebc1d687150cf64ea42ca807104ee266498b86db096612dc0fa92d1015a1ce4813909d0ac5051e4cc85cb028e4eac58481c8843f36dc092cf6908f62592038c649005b19b4092824b27560cec0de83af005209ac008802d18362f5465c838f2b9a32dc78a85e3119a223c0388ef3048501c678a88d5105e233444783d519722c5432e829307ea0f2c15682af038a3baa016c1bd024a092c71a8029037a0ebc092824b04d6266403895a7275604fc7a0866d27ba0044ae68431005a0f3c1ea8f43176d00b612595a713324eac09f8f41067600a400887210ec223443c488cd111e092c1d7827d25522c4c21f92d3043e00b2218c011179e24fc58783d527cd01c601481bd04d600441d78c190cda30545f28029075e2e34392807112ae0f3c7a18bfe80e3233c444807117fe10c45f9466d8c8a0492135c029024a19b412593ab0bda0cec13580632a1a04fc21f803a8487090c19d80290bea0c4495246958fda1b320a3c33b133206f40148357028e04fc01684e704d5149619d8029066f090c1508dd1062217d2135d4e3054e09ac2fa42779e6624cc0f683c6824b06f41d781250ca509a60728276824b06f41478125048638d40de4125824a06f41d683af00520a2c14393ab0e2a0d540a3813f2a0a00cc29288f90b2215cc9f28011023a208c54e4125837a4a0c0928336846b04249a291fb0659049609f8147037a0d54014812500220ebc11a83ad0e2a0a2c35284e904d21a54369884684d324f413448478022211c2be8823807a37cc6598c0f060a2c2a352c13f028e0d5438a80110d4a1b4c46b811d188d1b4e008856d0b2200f43698c888d4b18dc9a086a50b22118c27085d08d4b208c8b94125824a0cde19b81bc824b21740de835506ae0ebc1d6827d09d204fc0a385f30e2a2664a71802d024a1a942b988d90b96252c347889514f22c0464a48d991b23a7c2e548d98be61c1431f868f238622561e783c7112a06dc46c485d837a0d541ab8029075e0eb4145827d10b9208e2a3882290bb04fc0a385f30e2a266434a94e3024a1a942c8857311ae21740fd8c5317ca2b9c1828df291fb2a9c3498aa8908f2a9c5548a9d1db210dc54e4235837a0ebc0148715046908562fd82148c0b39647594233806e08ca1afcf4509710856273821501361f720dec605086a06f419d9171047240a44f786950052181412589db0e2a211c9ef948101a20d7c329876913362a1c1c78f251f71211e3028715108e1da49614847a2e2092c32981bd8052253c325833b22e240a44ed89ef04724f940de8011290225620dec9992b16172c014894f0c0a192c8b8833b13b627bc32290291332562c4a588fd04421a3c9f28591108e4eb41af952b0379211e5548a9d145e299c423885c92b30a242c893ad1519254ea9585d691fb253c19d89ef205245c44cc958b0c9600a4142828904f215cc2c888fd0b96) (ReplayFast.packedGroup 6 0x45bc49084b88e834864a8746f38bf245a2374c41d088d0bb633182ec86c70d8c01d41478cfe4e5424c81468dc709cc49846d580c2095a351c931023e408a2ddc68f0ff516d61a083ac8b633784451445d8dc612da1ddc16918b623d49cc94891fa21174abc42e7853a5232140c28d05125632124c7012751007e00f8033049109de1f08902847300d41a1826d2045036e13b893d0022036c11c82810dae548c37e92e8850300b406d823909fa24fa11cc93d005a16c439d801101b60b9c1dd85ff0eda19fc32493a90e021bf474e85f522760a9c11c80251e4e172c12b86d924620a4211cc67f050202cc11c42818cfe4ea43b686fd0dfe3ae4a2084430c2a46f44a282808b630b9c06d893d002217fc229c76d0baa510433f93a9124e050435187010dfa225405685b085df016422142e785de00b4452893d0e7600b417783bb0b2a361c06d80110bfe4b0c36a85cb05ce111e2219505235d0bbe177802d08a50bbe22382ef01b624f4008867f0bfe05041738443253a00cc2e584970a2a1b5425b93c11d7202b438085610b6342748134447927a004406d82ef0c9216c4147828904fe361c22386d51335111e2e584468b63036c49e801105de05e401685ff02820b9c22180390b96252c12b86d50b764f046d88d471b5e34cc59a8cd6888f119c44e42e7805a0b9a177c02d05de0224043819f01b624f400885ff039250cc17384430b9606dc81342efa3ae050406d8649127a004439d858b005a19fc2ff82e708864a7401c85cb092e0e9c28a82570db21b5425b913b1d72266c05682910e02409c84e816a85cf24f40089189127d036e49e801101b604ee05b896481b704ec01680db14d24474401413b8de6050449e80112892036c2ff82ef09fe00b42b6873b0ca6407c22382e70b6255a4252813a8b6318cc794924e85cf1bcc49e8011289213fc2d285b51216493c17342ef8de6036c2b6814123ae17442d2893d0022245c485868f05cf0f3c4a0429f853e0b3206dc0db04ef02dc49e89650021036e49e873b005a036c1dd82e71b0e004437982770cfe1c643a088bd0f1216c48af82ef293225722d8c93d00221bcc06d873b005a0eec2ff81fb05ce174435194ab0b623b047da929f26511a8e33f84b7097626740e745b1927a1cec01680db07760b9c80885ff03f61c64a558ec11d0a10bc802940c85cf24f401685ff03f61cec00886f301b609dc2c887190e8222f43c48a0112ba0eec17382ef8be619fc98884e90d961a3cab493e9094a0a940e581b707310b9e2f9867f262200b411c80ad016652ac17382ef2b8a110c0e485cb036e493a177c5f3005a19fc259835d092e1aec8c088df054e26ca13bc5ff0ca508e68ab84ba8447095c10892d8843f19fc25b8673264e02b44a641b983760f2a06dc6f3127a00442ff80db093251244a5821f09ee13fc4af85f32ad206e42d8924e843f126433f88f081b7036c49e8011005a257c4ae8743117a1e2427486cb0d1e17ccab484a50cfe4c4449e8011028204ee0e7813b1129036e10f802d0bfe24f400886f312be257438c85f30cfe4c442e894950282036c2da82230b964fa422191bd054a039a111c67f26221a3c92785e1015a0224ac140db8de6087c0a0895f127a004433f85d1292a16942f993110b8a07ac0e4813b01b6225210fc93d00221bcc4af802d12ba1d0c45e87890be6161410f84e909ee13fc2e686cb0d1e55a49f484a50cfe3ae40e5813f036e0bba10fc95f127a00442f9867f2622186c10f8141127a17fc00887190be619fc988842f088650342e58497044212dc05682e7249e06dc9bf82390391087e37981410b0a17fc0fd893d002219fc25984bb237a124c24b916f05ce087c144827f033e07240db86e90445087e0bc8277043e0d74714819d04fa0a1c2fe807328ae0b543e887d3244e453c13182050d45257e2ff89aa92bb2bf488e8b5c828f051c33946f3805a1bca4acc4970075253e109803a8de7253c49e89590e761bcc1dd85951b0e1dcc891495b83761f724a7c94f12ba1bce49e873b0022256c4af87730de5256e39d895a92cb4ae414295a892bf1cfc5d695d316a92576229894e92b71c7c5e0494f82f224f439d877312b20aac05b912312b655846728669129e332a4adcd8719de0a3c3348cd692b324fc49e801110bb4e8c384885c929f067c9e549418b96185249fcaf5223a2d5249ec02d07f524ce3b895a0924f06ec09d81c8921f07a40f881cb094e168247cc67f0926136425948dd81fa03d474148d9824207322fbc0fb25450fee1fd80b7039617dc1e0831b28e517de1fd80b70d1a0c6c74b8401076643fa1fdc3fb0bee033244ac5cb27d20a9c01d4141828246ba2fbc5f70e76407c44a48d78e1642f42fd85f91fda3aac8a685fb0bf21c2c33f83c51fda19c425c48a58e76289488e857f147122561fd889510ba2bd2038c67f27d219cc9768070912b0fec88e8b5510bb1264a919499037e2c9445241b98cfe1264a9181b9249e56d20dcc49903721682423c11f26d517de1fd867f0ede463ca9092690e760c9c90184531ec216546c38d77050e09f41478d471ab6335c7098cef015a1bc493244318bee36821fdc82307f50c4e05b81cb03d61a348eb83130b3651cc1f382f10861208e05b868d2bba43fc74b43fb904617fc46e803d0ee24b0c380884723ae))) (q (ReplayFast.packedGroup 6 0x72c252827b02f23a0c1428e391c6237bc70385f71c310db63e787c727e10d9e03880cc8653026406c8838822304440ef4141a1ae435437290d880e30e6c1f084011f0606dc1cd8341217a0f84795807107160ca2038c67f00e20d0485e8acb246a00b49e782a707c20e7c440814111ae3aac33988f9087e194a038c39b07c210047c181b7068242f45bd8771279e48d477f8671064a01c2194c27b07c20d04194827684bf07c46dd413f84be314c1b38be3005204fc1b38be30e261a24a428c3c86cf0d9c1e783d506da2e6a20cc44123aa3cda1b6c60d18650d9e1b3825f18a6267c40e890b0b4a0db462787ed18650db63228ece86cf097c629802d027d097e61e87690c9e26bc622422fa69a16b425185ce83eb1c941b58b19234904fe38c873f116e31145a1911d15ca04fc38c873f116e223c43e8c45168644745728733189d04fe09f82212b4654fa09fc0b72b51046e3588419023630843278c27185204fc6118699103a0f3c95e81f517ae178417d83e7183d07d608d8c21027e308c0fa869906d907d60fa91a1171e1064613822f1852046c3278c20845f0d0409f8c23246e207445e83cf0f124aa456c83c5112a0a4c2478c2483eb04fc95e811b184208840fa822f0ec246cc466888f06da0bec09f8c23060a4b4c56c8c250d160d9a117c1f5027e046c6108c23079e0f545c7825f0832309c1828ad9112a08bc612441982361934610436d8c9a309a12fc11b18421934613864f231630a2117c48f0c9e30a20fac13f257a046c610829303ea46cc1e783d5279a2e3a0fac29304420bec1568ad90d160b2208dca09184a046c56c822903ea4fec5c741f5868207d208dca09184a28ac5eb8a0d184a2e3c4d58c2927da0f3c19882ab027e308c35092bd0bb6262c4c387611cc6424446688cf115a206420c836d06d6046c12e825f052a1fbc906877b258a08ac1174a2b9412309409f8c230d424af42ed8a0d171e0cc478a8a25919a202c9f088ac941b04fc95e8c230682283461492e50e7d283609f92bd1846176c32887310746309c50688d10d1a2522506c3410d42255c8f483cf1122240c44494f283eb04fc61185db1c5e30a43288731074607d46134a09827e4af461185db141a30a488e8ad914123dcc9864a0d8ca228265048bd7027e308c61386990a162b6450682fb133a1b3444a889f079e39da285c9dd0a15283609f8c230d32374411091a126aa2e3c1e78894941304fc6118a0918521dac1da8a0d184e4e0c110822915b253644ce8dd0941b1c449344a0986960fec88e94d915b104fe325813e8d6300b459b464787463dd209fc6450c8e04fc3478c2903f609cc39a881d079e0d047d484348c8f1914610813f0d1e1ac4612864718521c644d5881d0e7e0f3c45b888f284a281e14993cc827f04fc3248c26827f192c614802d166e04fc56c8645223a308209fca070d021914363864b1852281c0fd873504e604fa503c64b1852281c5048645184128267f58c24940f192c6148c25005a2cdc3228c2104522b6491b88bd0d1a19244a48c2684a71c94afb836a847f094c11f803a93df188c26794b693d701bc04a84c72421277e16a8f4a93b7047c94c8c9a93ab4cec0e64989a7aa26224afc95f039d26de2b385630a26427a4d9c55302e526c67fa8b02935724f400845578aae232a499c211005a095a411c9331045268610f885c8e831d0476a421f8cfe12649d19499164a1bfc384915f043d2676150868106220c6c400870b0be91d9627e876d0d0a1d9437548c584524c8a36cc771271d18be23a90d68ad303bc9fe4551897e23120c5c18b26410d4680780f7040a010c0168d2b280e405417183510c3618bc31b826323d61e44a1f925d08fe05e4808899d0aa60074071936686a3501c80a841b201e010c2818fd12026154480885d108fe0d4434c8c388aa3154480780f7044200b4034807927b24ef4809900d098602542b486d90a06154c7c0899d03c6471236cd00f098601e419e921c8ad3096414882e3202a138c36c8568933b03dc03c8d2b2afe497480481791bb65714031860f276526668f888350a761334a998e92932f0114040915101e63fe24caca4b07aa29722e2d0c70b8924063988900932738347ee84751fb525fe77d8dc108ea3bf24bdc06900de39fa4b5c4d1099e43ba4afc9d52815229626c86c2910322941cd8880914b09fc4af88a50c9e0e6c1f885910ae63a1413d827926ee412c01580431f6a37ac808495f914a193c1cd85910ae63d543278591073624d4a70895e92d30c6caba4965a00a344a4afca85026e2d52457c8af0c7d23c683b84cd20fd229645283e107362b2c7f848a587362294478495d80da082c16d922a88d70a2430c4425a7ae11ac23384250b39229649a88a50b21252e33e9484914b4e444524941a6b612da49fc8a1013e1fdc15e49318bda548a47acbf5060a2bd23dec43f088236e2351c7350d4517e634380b709fa05043de91348bcf3b64acb8eda8b7702bc08543eb8b764aa21c9cca115210c762a492fe846f0d049be939d07d602c42f3831d072502c62fc81bb09ce08dc05895a8872f3f0c39b839691e316348d5439f86820f841cf48a58ee227941f09371072d14b6296950e913b48eca874883892e4742229c4fd0bfe114c08e452d8a5a220a44ac34126f914b6431852c8ff7) (q (ReplayFast.packedGroup 6 0x193c63c850b13ba1a644148c7b07ea0f3c3234419849e064c15588f5005a2d548c5911d0d321062280c3670ca2064c640802d16aa4474280450d8c8a02c2280c64d18f1106663c864518f50e3639483d50d3246ca1b3c3670325093e0c9824f06cf0aac2fe424fab2200b45aa8193049e32041b38c7b0c8a447463c4367805a2d541278c8106ce064c1c68c7d200631e420c864d2a1a475463f843f09f31a6440e84eb879e18521c6c19305561954066436786ce25e46404367844200b45aa81930556487c1b38bac832700b41c684eb1902064c2fb896918f202dc3468b55131a3fd2275ceaf0bed0e360c9824f8e221dac49d423d837e0a84286419389d617dc345819301b618ba0c9c4eb0bee18bc2fb868b0d1a0d040c9802d047a0a847578c7f071a31f20c9c341032608f415090d11fea26c456b8152847b0b341e58221037e3fd45aa4193a51a02dc843824f09f2064c11e833d059913e627c850107da3122345c23f1d5e31e2317ceaf190117de2fe8af489d717dc2fe84ea8c131d4486445fd90ba03322fbceaf09d51786a8e86e918a913ae3288af517ea08fc63c802718fe13ac1e783d5175a1cc41a08895078a31f414995bf112221fc1d189032876088413d958c89d731fc11f8c79016e1a342758c7d06422524274882d270e4d841fa45df8d265634a398221052656fc7319033112113ae63f823f18f202dc34695a905424ae411082fb07ea20a4416882710fa1e248a286ed0c123c5c05b92b905f60a84367868f046e529c4ce43c3860a419214fcaf518f240745fa429d82fa19a2123cdb9240d08fe275824727964d2409080990e260a7411f843f23a20f0c7cd429da7964d24090829f01323abc79b8f410539091e275934901324f2c09087031cbe091c14ed59d087e0a7401d429f8bbe17b472f950d047e0a7c01d45df887e220a286d54512e102c60588ca2867b0a74153811c81630cf464783cf0162305430683d5179d0cf6647850d0eda0d4410f833c8a1b02c460a8cb70a1a2c3c18283f5104e4514647821f1baa32d44f089568a1b3abc64744eb848e0b321a8c64d0bbd02c6275868f06a202c40168b75240619345518c4d195a15f421b886504424c347a38ed1196913ae1a880b109d60f941f18a0b26b63922275c35101620c8c3b7840686e30a6c16540b1994602c498a835081630d440588cad0e261a2ca428ca281630f8c1a88a0b06e21a0415088010e1602c41e54371996e0dc45e78725079e0fc465a95cd0487255c46887891cc650f434a850c8387070c121435199460d4465187710679123e18a80bb2bf90ffe389894a86e30e6c1f08f83272e06fc640436d87c20e6c18d840086a3087c647433da71e04746564329a586054a17bc38f05ee44ec40041f7916221420d5c40f2b7a05967e080a28283135c6184125833e073205dc3b3062a0c9c0a0816501760a1413d828d067a3eec7f48e1f06a23fca05dc28d064e0c541d98165091e04941f0814107660c9c18a832502ca09ec40f84eb12f60d7409283ff03e205e41f891d706da3cac4fd81a3097a0ca4a7f82e3255e2d6ca8284b112fe072c04780ed077e4a643a2854d0e72186c05d91e50fa607548a78df4824b0c9c18a83b3028205940bc83f1035612f427084e5024a01a4079837103ae07dc91287cd000621e4172832886e304940d584e107660c9c18a814102ca18bc86c4125876639ec0d584e107e20ecc09284e50bc203ec0bc81d7239e1f344bd8e891d020dc49b445e187660c9c18a81651d050dc617182e504f639320d5c327062a0c941d9814102ca10149cb8f2f03d607bc0d5876b0b1614bc06a837102f2264c3e49454865343f4744847521e1059626b8165272e4f1a0a0c3b3064a0c54193814102ca4e5c8b2416583e20ca44fb414182ca05041d9828d1c3d05960a083b302ca0a3473f848fa3ae0dc21fdc7e704e905960b2814107660c5419383fb091e128e1468e890c4609ec725448f82ca05e41f8942f10761f4c05d43fba792186ca17883710960fea242c9fb012e09d21fdc4c7082612141c4c65509190dc609283b309c23cac0f881ef080a06ac3ab891909650db62a7836c82cb050409283b3267905061d9817907e2050492f87970fa602ec0bc83b302ca050492f87930f3e4cd41b8838909ca3cac04b8ede87130ecc80a437182f20ecc0b2814124be1e4c3cf933506e2402c76f84e1012e3caa1b8c3b30eee09ec7f9436da6163f2a0b2c079024a0ecc0bc83f101c607440f881eb03de10140d58757096624640a0925f0f2e1f4c0fb900707e2497c3cb87d303ee1e4441a879500d20c5419381651f0e0dc47c48f852ace50bcaae8f8c82cb0fc492f87970fa607dc3c887c527e63f5a0a0c0f301ee403a092c3b302f20c9c04e84dd1e5607440f881eb03de4e5c76681cb094e12941b6807903560a1413d8165024a16942cb858b027e14bc0a083891f663e5c7d880f705c21ea21c4c38920ee3fcc455907a8283410c021814087130d949738ef91739049603c8597024a01cc2fe92f907110db6146836c87172f541fd8bc686db0fc41d9809d09ba3cac0e881f103d607bc0e584a504f605e41c5848f1bea0db47028e0f1c12473c26f87d086db0db48e78e211bae386a247ce551d2237f46eb8e1687170ecc04e84dd1e5607bc1f881f103d6) (ReplayFast.packedGroup 6 0x4d7c040861b0f221e6c3ca883110b60e1c36386c921024c0435f90730caa075caaa801520d619bc83c4387843a41ec260836701d213d2108cff30c8e392a032c00d01a6353c2a586a927ad003683f800d20ee01947768ff3011e01bc10e907b09860d9c07483870422087483d84c30762392c082906d05a641ac2a3885310961e7c20c9079082656f220cc0e901a219bc922903926f20aac05343b1843a41ec26183af86ce03a4ac0803f00f20d9c10e907b019e032c6a7920d0f2a3d7cab18179289e061c14f907d1e7e047c015852f0e6e152485b857920ea102c64d89d484234204108906d020a392c7f9806f06ce087483d83af0832230c42a86ad07611066108906d1fe60414725821d20f6130c1b380e90d3656041d8c367019e48343ca8459234e3d7c2978f9702f2061c28043af9fe6023c10e907b09860d9c0748387a5124a02108c08f00de087483d836705b21b243528ff280cb003483b806f20fe0d9c10e907b020241b47f9806520f20254108908105b21b24352421181fe392c10e907b20fe0d9c1c3821120e90e1e2618e14842341e404a8ff303b2040483680ff1c9601bc10e907b06ce0e1c83582d30f0a0844352438780be41e407f8e4b043a41ec1d783870586185c49943879c960e1c81c43af843a41ec261836701d21e443cd883510b649d427a82118c361b1c331406580ca1e6c42d8367043a41ec26183b080cb03fc725821d20f6129c1d7400da0fe003410e907b09860d9c067854710aa214c3ca879f00ca41b408081051dda3fcc725874d007e3d7c79f956302f2513c83e85530055019610e907b1a9e0b64169908120d618c47769245207208446e3907500ca18f420c8ff28c7b034c065841b007611948bd863d160918c607f8e4b2102087483d9407075f55fc83a400d843a41ec83f84c3001a3bb407f85471c9601a47f9821d20f6130c1b380e910a20ebc93f8179031a513c7ec907d0aa640b22a3c367043a41ec1d8c0e909dd0ebe034885510a21e5494480030101003610e907b20fe130c1b380e9011e00347cb806b03c64582006cff3011e087483d907f09860d9c06883b10a5e151c418928900d200040068e4b020a41b48b79079075e123415582b3055e195481c937920d5151e1b3821d20f603a494043b1a0fe0764047821d20f6130c1b380e922c20d9c10e89871322154c2e84367843a41ec0698d4f06ce41f423f847908e6392c83a9077020a03fc20d940720da3bb47f9846321021b2416c863120fe151c0ec88cb0762156c0358f968c63087483d836720fa11fc725810520da11cc83b847920ea501c84082d9098a3fcc07f8eed011e1b2407492f31f2e01ac0ea87808a8f087483d836720fa11e483a847f1c960164239907708361ce21d8c21d20f6130c04780e90f010d9e318821d20f6034c1d894072afa18cc83a85530a960d9c9de8f9720fe041407f907913b201ac8368eed1fe61ac43ce8831251200541698655253641aa1d8c63101d2034c6a790810dd241fc1d890750b7e106c9b385470a5e154c7cb806b03c61bb47f9944f0ede3cfc03187388edf1ed48c947398196395a376c21d20f61314074810501fe41b477682d9011e2c3435843b1843a41ec26280e908f6392c08280ff20da3bb436483b10d611ba610e907b098a18c407480d3019e24642cb854b20ea41e4231847b012a00dc725810501fe52c47f9906d1dda3e5c35882d900d607545864631843a41ec074881f20ee041407f806f098211b48368eed1fe641d404786b10f3a1e7c14b908105b2495494481d303aa41fc317cfd91f2e066c18c4297820a41b4037821d20f6130407f8eed0d621e74418862f20fe0a5c88b907888531b1c8b34297820a41b47f980ff1dda023c99b90731a9e1074214906b052e18c2367c19b1f2d18be082906d01fe3bb410e907b1fe61ac43d3885b098203a40ec84f30d8e18ba214c66f077a10a474f94a4852f0124914808f043a41ec06982d3052e47cc94486551fb241fc2cd849e8d634914318c289207118be10e907b098201bc358907900b203fc776808f1fe6041483680e9051240e402482b30c5e1e74050462f81d2353c99b887920e60b4c83588e7077a18c431746b181fe3bb4082906d043a41ec260806f01d2034c20982892072012492282b30f3a47dc41882d3091a41ac32a8e1c8c5f1914981421d8206041c7768e4b043a18ba34ac47d08ee41d42b4d40720ed0e0e0cc802a843b041c725806902063bb401f808f1fe6042483680cf0196353c0bc818d289e061c14f907d1e7e00ac08f852f0aa6153c83b88f120fe076434a83830f221e5441a93370ad24c3c22a907320d641d4205831d043a018c01d4695820e392c7f9818d20fa513c0678179030e3cfc0158553023e1a2ea35802d0399191e0bc944f030e153c9d38f3e8c5f4c843c9879f020e392c0818eed007e17de07480a28bcf0f04835450180563cfa20cc74d1e7d0d9e725907b103e11ec2df9074853f3fcc725944f030e4b1c79f424f8bba02dc19084e90bcd064e1b38361049e064c15585fd083231e406d8c81278631fc47a802d053d10661b38193055617f41278bf5271e193463f877311ea0e343218c7a86cf10641b38bac8833064c15585010bfa10620a3c1470dfe4b0a20ccc7f083232041278193055623d40168b5517ea)))) (q (q (ReplayFast.packedGroup 6 0x3a40068e4b020a03fc8368eed011e007483e891920ee01bc260801b1e7e071c023806501421e741c3887920e60b6413a9080803b00740068e4b000600247f980c5043a41ec50a87d510b6040402b841b280a41da080c21d20f600747f980030012031450a87cf0f3e00340da8e4a818b075c0ea9073256e3e5a02bc0ff1dda000c383870d0196353c024804720723cfc0918056803b3fcc00480030e161c1c0678d4f02f2060c00e8f96801b3fcc004821d20f6034c0628f97001a41f4080936720ed040629a88aa802b488c7ec400d9fe603147cb81d500f202140348003043a41ec074891920ee13041d7810120da00343ca93fd20d6086c00a8095012241e47ec812d1f91005600180791fe6246483b83af020241b403480c51f2e075410e907b098203a4042800d0f2a4ff48358015077a41ca00ac0791fe6246483b83af020241b410e907b0982021403493370f220052062c079010a01a47f9800900060d9c10e907b01d2033c95b81292a9e05dc8398343018a3cfc0d680411232020483b879109820ebc0808fc920da049683c8095266d0316001800902524adc839954f1fe6066483e81d7043a319483d40858012000c3858707019e353c0bc801d289d0196001870b0e0e1c346a782af00c9002610e907b0a5e002483a80c5024a392c8a887910f2e20d48f887d3216e41dc2a5855d20fa3e5c042907303c237647f94125818a002483a80e901fe04947768ff320ee15747cb8185100a1e8a0c2c21d1b8e41ea062c0c51fe6049483b854b0aba41f40c18f96824b002483a80ff1dda012c10e907b0a5e42dc41b879f03690316297800920ea087483d8e4b018a41dc02286e4818b152c2ae81848013087483d8009098a13042b4908080cb54d483540159c9600361b39260801314bc10e907b001a41f42a5854f1f2e005472580091fe5005600a907706ce03a4082906d1fe6075400982d9052d0056001821100ca3fca006c00d018a392c00a818d1fe503162b680030e0e1c340658059018a159c20d8e56818b03fc77680590a5e000c383870d06ce087483d80cb070204a42ae8fe720ee065479f8047298241e420e8e56802b00342978003043a41ec7258ff3018a3e5c2ae90771bc61f4c50a81d3002903167f98367010a45dc3cb9260810b14bc0018b77002b0efc7ec400d9fe641cc297800306ce03a40eb80151c96041402c906d08020b5c006907d0a96153c83b8f97002601960bd8f3f003700b40918124801b0054725810520da0fcc16b81d7001a3bb4047852f00060d9c10e907b019e032c00d81790312060c79f8f970aba4b1c83b8db900de102c28d401b811e258c3e1401583ae00347768367043a41ec01f800920fa558c3cb87d31bb1003610e907b01fe0404725906d1fe60fcc0eb8009010a41f2004c54b08b241da001c21d20f6076c776801520ea000c25f83b08007019483e80091c963fcc10e907b06ce03a400192f72ac5000e001852f002a41d47f980091c96003410e907b0196353c002804100863cfc81c801b20ee22ac7cb855f0ab2276a00dc0030a5e3fcc0048e4b00ca41f4006836701d215747cb81d523b9000e032907d0012392c0ed8eed1fe6063410e907b020241b4034836701d2031483b84c10036420416c86c924fa55044288003008221e479f81d3038a3f6200dc06520fa00247258ff3031a0d9c930821d20f6031483b84c103b63bb400a907500be019483e80091c963fcc0c6810120da00340748d4f0f2e1e6c3e9885b0f1e1b1c00d957120e5006e06980cb13ae4b6ca3b8e9f0b32006a062c01520ea034c9b3401580ca41f40048e4b03b63bb47f9818d043a41ec080906d001a0d9c00a89970f2e1e6c3e9885b24fa154484090790846151c062862107e20fcc839892f10d618cc99c41db83b63fca20cc4bf20f1076e0048e4b007e019483e83672ac61e4c3cf85f6801303fc776821d20f6076c83a800920ee019483e8ff3020a41b4006836701d2371c3d187a70fa6216c277927d018a420450a81832afa15747cb41db801241dc00680d31a9e106c2ab84628013087483d84c11fe603fc776806520fa0d9c067940510aa214c906879f0e9a3cfc0da800908aa14bc29a8f97032a00aa0dac0ff0bee3bb2032c00d00ca41dc20c8eed09ea076c83a821d20f604148368367036a420493e88530f3e1ac20dac21d20f613041b380e9036a275c29784ef22c642da0dac21d20f6130403783670a023f642cd9079250a14bc0da450180963fcc082906d23e60b5c1fd907283b713d4082906d08323bb410e907b00ca41dc1b381db207249143d3885b24fa0a5e14b908083b713d420c8eed00ca41dc0068d4f0a0206d67f9821d20f613041b380e913ae13bc42987c710961e7c2fb91170e9a001483c8f3f0b36067c9d38fd903b606d2280c0590a9a15143878613260513d620c8eed1c960d9c0748f01007e496a1d7ceed1c96087483d84c1075d1066006836701fe392c7f9821124c2087483d806520ee13041b380e90f221e6c42d841909e11166297854f11563e5a20cc835001a019407f8211002a41d47f9810120da392c10e907b20ee130403783670d8e1b24840838720e64c0430d92750763129c83c4387879e0fcc99b840112cd00567f9810120da03fc725821d20f641dc260806f06ce03a406980d1008a) (q (ReplayFast.packedGroup 6 0x3c40028f3f008e002410992f11c95084e08b80051e7e0024001814d1fe6066c109421d8c924ef20efc0051e7e0024297855329d23e5a00dc1df1fe5005e20e93bd0036005c12a8e4a803741fc8b7852f277a107425084a71dda08747cb801b04ab01646ee421d800a3cfc00481e31f161edc3cf874d1fe5005e2cb907d08fe005a10dc0051e7e0024109cf9703aa030a108c0051e7e464ca6387b683fb001479f84a503b63bb43d087a30f3e023c07687b90fa608447ec81fd1b7e554c7cb852f232508460048b7883fb001479f81fd03d6166c2de852f0a9e464c7cb41fda0ee01bc0028f3f0012000c83f88f103b206ac92a8f8b05a23e5c0f38fe283bf00242e381f903b241fa0eec00528023cfa0edc0051e7e12940dac74d1dd906ce07c9290835714bc29d815b205a3e5a0cac003013627ec83f80051e7e002426c8ff316c603e40ec8fd903f250740d84125801249cc1f98eed03fe129c09287cc82e3485414a415b8a6214ec367907c825b045c20d850308c6138409687fb0eae1752096c41b00be3772091c00903de048c7cb4117a0ea00142958f3e82034544935855081d741d4053d07d00af00142948f3e802f128483d40058012005c83d80051dda3fcc0e28fd903a603ec0fc87cf0f8e06ca00bc01720ea00147768ff3038a3f640e981930012353c02b8e4b008a03cc0fc87d10f2a020423e841520f9015e0028eed038a3f6402d8193000656b483e808b032a3e5c08b8d4f094a12bc83c915f20fe14cc26481de802f001477684ad000a3bb47f981c51fb2074c004907b01f607e43e8879500ae005c725881f24c1005e83d805720ee13047f9800901f6000c053907d08e6005a02bc0051dda016c0c980030836015c72580a70ba23f44048c64525390216253841909dd015e0028eed1fe607147ec81d3001241ec07d81f90fa6091404840058326027c0969075000a392c7f980851fb2026409080eb20f6040402b881f08fe1d5c20d907d2a0a09540e68585124103ae7f980051c9604b483a81931a9e03ac83e84ab125103ae01f80eb1a9e12ac051915f0f4641fc3e992c0810b3fcc0028e4b007e03ac004930516f1015e2eb85d51232207a00dd07b1c9611fc40f855320f900167f9800520f604b483a81710006029c83e809f0012072c042907708e6130400bc017003a3e5a00bc1d528ae14d400b87cc800b04b483a81710006029c83e800900ae3e5c7f994570fa21ee4002907708360214030801a800b04b483a80571f2e00240b88ff328ae1f3c3cf87d10f72075400180a720fa14d40ad80050145061684082d920d904b6096817181da3fca096c171025a3e5a0b8c17120fa012c004811f0332496483f844b1fe505c60968f9702e2007472541718096002423e8104825b012c9fa80090fa6048ea2b8ff2820b3d7c075925a802f20d48f88455002e056a080c0fb001200fc996401d823e01540ca801c815b0cc4a6f919e814f067c0a640918f2e03cc004925d20710216031929d08361a240e286452a210186297853308c6138483f4057832a456a00dcb771fb100267f9801b1f2e05e40bd8f3f0012392c02a80030115006e0048e4b02f2015c093806120f6006c001814d20ea40b42978dbf05120a3483b94ab207241b477682b32401018602b80990012392c0bc8003051254aca55828d20723cfc776906d0312023c0769273248a41f4839879d1b7e0c64958907720fe23c4840806f03b2254200dd07d0312006c79f40578012392c0bc800300ae3cfc0c4806120f90196001806189b6496483f8f3f0006053483a804f1fb2353ca0894ab20723bb407681ab20f20a348369273248a41cc3ce81ed02de05c4a58831d20ee23c4215806f24fe0b6484040578012392c0bc811f003700b4a05400982f201e40c3818d289e3cfc83e811f0012006c2a989b302e21a8c0718468803701e40c38f3f289e05e400d802d108d006e03c818d20fa0844478800920fe07640c38f3f289e03cc0bc81c51dda40b42a4852f1e6641dc08f8079007e015c83c8061003652fa030c52f0e6e026483b8d4f06b2084c03089f11ef61acc83a946b055648249874057a05a152479987370132047c6a78f9b19360d64047902d0a5e079c08f80690006073400d9075261e20dc906879f2422371c1688fe320f500261a080088037047c0e69075007e01e4a35855322de06ac83c400980123bb403c818d20fa08440c38f3f289e047c0bc93e5136614bc83b88f10d16006a00ec02d0291006e00d907500c60cec0a4401b881a4a3c22a400980f2063483e821120fe07640c38f3f289e047c079806902f200240f681e71fb2006c9f289b311e241dc297809120e6038402d80970006353c02b821b0076102c00e8455241a484416b82e520da420416086dd05524e449cb859480af41dc83581dd2aaa005c9068455003b207c256946a8037016c08f85228013016ca27811f02f2148c14f40038012000c83f8ff3043a41ec261836701d2023c277885310a2215c3cf87d3160e028c0008049007e4a2481c8e4b050641b417e80a6801b03fc0e54003801a41d410e907b0006392c0428dc5001302b47764003801a41d400180091fe603141b3821d20f603a408280ff20da3bb46e387a30f4e1f4c42d927d21020fec83983f303f9003600180091fe603141b3821d20f6) (ReplayFast.packedGroup 6 0x41fc0099079012a001479f80090d1e0b940d79075010a3bb402380ed002e02440bf8e4b22b6069c979907700de104c7d6936909461f340d9906c82ff01a40d84091800a3cfc0428eed01da06bc83a80a120e60b940eb805720fa41fc0099079012a0244725806908ee484483b817f25e63e5a048c0851dda001479f80ed035e41d4050907305ca075c02b907f002641e404a800300b2022c0d392f320ee01bc92a879f051202448924085835e41d402b907d20fe02140e98e4b022606d20e9c47f03690216050907305ca075c02b907d002641e404a80051e7e02147258069008203cc0d8d1c52ac502160d79075014241cc172805720fe00140d8907700de02140dac4ad20f502160099079012a03ec042946683634bcc1d541af80ae029a0d2d07300ae41f483f800529560a340d2906d0802157497e83f30c9646e20acc0f9022d028602b907d000a3cfc05080df8a5241d2050d07f01be028472581f10006135c6dd906b00260a24146903920da056484086d705f21b04a8f930082b3081c0099079000a3cfc32c87a5095a3bb2050d07f03e2000c06f84d71b7641ac02b907d002641e404a80051e7e002407980a108ee1a5483b90810dc24bcc16f852f1eca3e5a050c0f3000a3cfc020907f03e2000c06f84d71b7641ac02b907d2ac61e4c3cf84ad1dda028496b82b1050a41b206fc05720fa004c83c80051e7e002483d801701f63bb406f8e4b0082040423f956320ea1e6c042c85b0109037e1468057002e3bb483f907b01f641f4089815920ee000c04b89fb2102004c83c906d0d92239409f920d0ca24b1429789bf01bd0566001809713f642040f8801320f213840ac80e71b760b44175906b20da49f436488590cda21d483a86af08364c22089d07d000a11e423994ab20ea41dc062d2f3034d015e83f801320f202540028f3f0012015c83b806f098e104c062811320f6005c40f80fb08da3bb413a907529560a34144819b20da40e47cb804d021e06bc83987e721020b648df87f323ce1cac29c833504124e920d7c0fb0249056600980030fce07c46dd9468825b0c3c99b87fe822741fc26b85c7000614146a792e8818b41fc0028f3f001205640d78e4b008203cc04087930f3e031425681b4818b00240028f3f20fe06bc725804101e602043cd885b0f221f1402b907720f6005c77680c51f2e07540fc81eb03623f62062d07f02b2005c776805f012e41ec096811b00ae41dc0099079098e104c00480051e7e06bc725804101e602043c8883508ae1c9c3cd885b00de15b404a80031a9e07bc0fc81d3018a075c7ec9073024e4f6c4fd838521024a6430e803b04061dd408981150df214420fcc097002641e42638413106a115c0378095000621e416880e709ca420434d84f0835f07e400b8eed20f609d4009907900ae41dc263806f012a06bc7ec81eb03fa1394840811705b23b0a0fec09701f6004c83c8413098e01bc04a800301ce0b443d541af835e00140e441f9800605640a6819b03b712b410d8eec82b3004c83c805720ee104c26381f908ae07f412a815901e603e483690c10945056612a84d7002641e402b9077098e104c096907503b61f3c3db8793000a3cfc027806f012a002400180811c9609d492a82d1052e3e5c0878159053e025c0a083d120e50a7e001825509ae004c0fe945a852f07bc0cd948a84ab004c83c805720ee131c209907503b6214c3c981f908ae01bc04a800920f6265c07d93b71c96095492a827583a6075431742558d8e186c168869b277e42020fed075002641e402b9077098e001479f80090b8e41ec07d810109de392c42988570f3e1f4c3a68eed2956066ca2b8f9683f3004c83c805720ee104c263883703b7212c009848b20f104b602b9077002641e40028f3f0a5e153c96282971f2d015e00180570a9604b49ec864b020b152c2c5405789c2171c282864927b1004e02b801303b6165c83f401380263bb47f980051e7e005c12a9075009e015c00481fd020a392a0edcff300263bb400b805722de077c3db879f03b5004e7f9801320fe0764252907b03f2004e00990770b2e015a0fccff301f6002413a81f8802700140e4829f05fa129483d825520ea11b42608ff301f612a402b809d0012000c6a781eb01ce0b443ad85c91c6614bc2a78f9703aa004a14fc4a520f63fcc07d8009053d0bf6252907b1fe603ec00484dd053f41fc13a8e94852f45e48c942758f9a09d414b87cd04ea0a7c004825520ea1f443ca91511c96483483f8ff300ae001485b81ab02b62664032c0651f2d0a7e12a907508da0a5e8b7907684eb14bc12a907500ae20d48f890b720ee152c0ef907e820b51ac0824255894e09547764057a0fa09d477684a700ae41d213ac0052465095625080168427392c08bc28d20d900560028f3f03ce00547f940f1a9b60202048d039056641b40028f3f008e00241468e5d1c95005e08b907b000a3cfc0238009042641f412a8017012204147254091822e095402c80f101224ef2078d07b20ee130408b821320fa095400b80f1000a3cfc02380a30f4e216c277401788e6005c83b4255842641f408b907b01e2001479f8047001241e405187a710b60954725827508e641dc8b3828d280e41b4364908084eb001479f804720f641e407880a30f4e216c25f84ee84ab11fc0824213a0f6))) (q (ReplayFast.packedGroup 6 0x87c05380c18d121c4c11f85fd290a00441a080bd9eda1832053cb6d014e2d442b8871d0c0e22dc43e888f017a054c01ec733007902f65b2821f16b9029e5b68b65027e15ec3a188b710fa51fc9558b5c814313fc8de409189fa0512042c64d147502061f8800680c3192c51e400780220d840a98a310e3248dc45b88bd116a21f4447888b0f1245140038061147650ec2ee8081147a1a8491f94172076189c7c986ef099a104caa8408182a6001c50c9237116e21f451888bd0f12018451d943b0bba04f4032c6491481018602b871302a6286443886831481001e91b88b5228a22dc447887d0022054c1a08061000e50ec51d864523d228f2030c5dd0bc628ec02bc6451479001e1558011068248dc45e888b116e223c1b081531462015c1e783d7078a0a4ca418a410c9228f4350923f284a3d2c0af800680af48dc45a91450e32054c4ab881d14821a843248a3c809f555c32e8033879e281a00dc3cf0932150200bc71b04a218a200ac4510bca189a009c039004a095a004c767286100160cb926680073fcc00a80171dda013c83a805720f61694001800500d601a40378f971c9641dca55841b03361744146940720da420436489e3134e1944324864d01ca038c4f385030776036c4e9400580ae005483d80fb002641e426481d9012a00248f28015009e41d402b907b01f6004c83c84c903b200240308f9700ca0014a03908105b241b404286c70065001600a80171dda41ec83b8005103e11cc06294aa800b004c83c84130f2a483400a907b01f6001479f80090af2006c7b58e4a80cb005402b907b01f6076400486d080c3005402b907b01f60764004806120da0204363808521021ed40028f3f021e013c83a805700120192042c2d1002a005c776804f20ea000c6a782e505be41cc83582c109622d6c1964081802a015c83d80fb002641e426481d9001200ce01984f280c3001479f810f009e41d402b801520f603ec00990790992076404a80090a2e420403084f310aa1ee4032d1931d2614bc633907680c3001479f810f009e41d402b801520f603ec0ec8009060207fca0387d120ee1ee4749404f802a005c776805720f603ec00990790992076404a80051e7e00240808e4b2956013c23c846d20fa41dc0cd828d05123e5c836806b021e145c840957d0a5e077c2c387ad0f7e0b4442d84292655013e07d84ef00674b8c42b40158066004c83c806120ea103c0028f3f00ae13240328eed009e41dc6e48014809f004c83c84c90006353c0278de503bd0196207874d1f82122a027c4d5095e24a43ad85050ece162a00ac015002641e402b84c903b20254037925501e603e4109403380c203aa00ac06120ea029c00a8e4b0122000c297801b20ee4564012808b05a2135401980e71a9e066c0278fd9043607a4776907305ae0b948369081082a4302027c0151c96015c04880030a5e006c83b9159004a022c0cd8f97002641e40309075081e1f2c42695bc8037015c0028531035614ec0ad806520f9005603c80910a5e01846a7801528d6135423486330c6e4204ae182e505be41cc1de906a802b018403c80eb012214bc05e82d1000a3cfc83a804f00ae002400180810f2e1f4c042907709aa456401980e7002a068c00d858c810b00240028f3f009e02f4040879105a2004c83c84c926be266430d8f97014241b404286df11490216840869b010a04fa048c0bd000a3cfc0309075009e004c83c800901223e5c0608e4b01d6037c83b946b01e1037e168800309aa154c8ac846900664cc4839863305ca4202062c19b20f903060488f97022e028600182d705a60b64839906b2102026c958409181820b44009907900c241d420780051e7e013c02b84c903b20254004810f23264bac3db884b0122392c1088eed018a028483640c58406004c83c82832072081c83582c107120aa2050c2d705a60b64839906b032a4202048d1770f2e0772042c6e70dae0612030c1db002641e402b84c903b202540028f3f00120184725804101e602147ec81e723be026400182d101ce136484082e505be179c83940859c9600147bc8f3e80c3004c83c80570992001479f915b033641f4030808502223f62042c0590132021483b841b1bba4572042c057002641e426481d9012a0024001806f05120a3481c906d01f204948f2907305b24ac484040618a5e14c4370907680af004c83c80051e7e41fc02b907d010a131c2659077210202840488e4b0082558c3c891f1035e41d4979841b1f2e01848c94091a0fe015c0099079010a131c83b84bf20f6001404880ea814341f400280030d2a392cabe86bb0aba00940d3808a812303148ad408580ae41f483f80852102024434a8e4b014241ec00b81131dd90286042908100ae41f404886951c960564050907303ae41fc0099079012a001400180df20ea456c0d381ef25e6253483b906b05ba01bc3d8880705120a3481c88e920d9037e042908100ae41f404886951c96028483f846f20ee0694abe8eed0a5e15741088f968123021484080a120e6075c02b907d20fe004c83c8095000a3cfc00180911c960104079956302fe1e5c16e87d302462532048c0a120e6056406f809105ae045a06fc05720fe01bc83b806b1f2e41f40028f3f25e6037a048c0a120e6075c0099079012a00248f24085814241cc0eb805720fa) (q (ReplayFast.packedGroup 6 0x8a400d876b076a192c53881ff270604fa0ffc6510037006c0ff813f0c9a29dc0c79237223a22f450f8687063e192490286a114e107fe53b81ff031e1774717911d263a0884ae48a1e83ff29dc2ff92370d264c7445a881d05f645141e78a6d07ce295c96e805283fb221c31341f99fde231200ac727002903064d080c08367075c0d94125a17a04920fbc41f088507ae2f986f283bf17ec2da415f8252057a0eec6b72b0905ae0b58594837b05e40de41db840a22ea0e9c04323bd070e3408394836b17cc10a41578e56055a0d8c3b70b1224d20b0c99b271e063a057c71f07aa1e1a029c1ab031e006432780af088210fc344842f06821c4c326823f027e0334a428053186a02d401a85f1221a09b4151864510be48dc45e87890d9620741e79197036e13a41a090bd0e2606c448b811b0b4a1cdc12383911d62174205ad0bd2b66433a029c23f068252049d8910d0546326200cc18f0c9a063c0d580af036a17ac327813f10be0e3c30880b5003209fc13e8e8921ce413407a805101061e4c419843d081a103c87893bd21ed00660c785eb0032070c1478003209a277ca378f03012e52ac0298160838739147518e5b13be01443f08833087a10342078ead277a3ad200cc0f50032422c81e805101061e4c419843d081a103c84a93bd212d006616a81c320ae011400c92768387010c36289de816b063c2f585d903860e6c1d0828b051e430c8208e7900a21b3445088a31152223c45c8889105e48dc4d18be518a202c405a8a770cb637c41ec83d7231a49ba0e1c703217209ecabb8277079e207405acbe5016a02c20e0cbe5060a2b9a0dac18f0d12193430c8645050a0a1c13c828910be0e3c0018e892172439c022927705aa00663c8879323d620cc1308019087902be3278193015e087c61a40afaa1a17b41a08713015e046c39b839d1f224d941d691d508823b22057c0710c9a273409f8645015e10bc0d8c71d0e7e22d48a288bd0f1206c40da85710a121e2c09894d1185d06d676a86991ca648bc8b685a725520b5c18384ef12ce258c0fb41b195c2394c5888ada815f1c74297886d0c9a04fc33e950d0bda2a4c30c8287051209340d880af0d322b820d8c73f116e202c33e85ed0c3208841a686f506a622d48a288bd111602144b38bdf1e3648bc7788ed51ca637c409b81390a560b5c18384c103ca477c73e41af8c9a04fa0d5c18f032b19343278645027e2e745cb92371df222f43c485a50d3208fc55c92a922da2df427491cd1725063e0c780771859063e6168195172a063ca708bdc832b06ac0ca85a506c207ec623818f17ba00a459e8331186e281482f8a6f0b06262408d41ab86c207ec623818f17ba0f3c2438c36832b30dc0c78bdd06c207ec623872d031e2f740148b3d234a233440590a31c85063e0ca8b9507aa04fc0168b3d031e3104729838d119a0c1440595d115bd063e0ca81fb031d06560ca81930ed21c441a08c2d0c1a4b0c8918f6c832b065462341a78b064b2a0cac13f0e321cfc460882f116a45141a08195079e0f8440e8e5312ae2f743478c411886263c1fa4195a76230b20c7c64b188d051e394869907aa2eaa042c73f116e22f43fb8789010344e40c792a880c31d4473440578322013e16393ca803700b4003c01b1482013c521800700ae28ea027c01b1482013c51a8a33010228ec21b955f00c10206027819314662bcc3b48a35003629043218a3d0d32113c51b842501021d448968085071d02065198a350036109404080858bda051a040ca3d089e006c5208699071e43c2032c7690325013e02787110326160c3b4822f146d013e00d8a411486001c38c8a3b10061cf445e8789009e054c3498194809f064c5008a368037021400386511485001e00d873b009e28f403280db1472001c00dc73b034e006a003c73b02a6001c3b88693073647d2003c0071485013e0a985dd148626ac7d288b7116a223c8a286a1009d006e521801b146224f4040839b072d0206521801b034a28c200dca43003602020d3c8ed07fa28da00dca19146e1c6403b80a7003628420d2c0711279015e4018743117a1e240ca868f00ae24c451b405782a61a4402b4195847e28649548a3114720ffc3b8932502a5061637883ed002105fe0bf8e2501f239ba0bfc0f501e640020afc37302e502d639091b2815f245c2d28adb1eba092a03bc145015e01dc05a415b83325492092c6f1078902a63ad8701078901de342849900ee238cad786770386070435a902726b602a205ac0b50d0a02bca1a86410b364c5c38083ca815f1a1405a8499015e04943ad8f8f09221c0486782a3013642749ad86851c4e0c5a092c59b0eb61c5432040b58d0a1d6c37f8c74815f1a1405a8125164a051449c95a10bd20c7c0ad82cf059202bc14d894d26b61baa0adc1250d0a05143ad89392b4217a459280b502b60a6c161894082b70c7c38085e90d0a0b2c1e280af13f61bac0acc4fd032505163b68192824b02d42cd9348816b51840928f5d28c2167437f8519028a02d41b14145964a1a1425b845d06e24d6a092c3fd005a1902091c1bf0d2656fc4308293091223dc1e541178d261a341274113888210fc0df8e57079a46441e58945121e36ea088c1e507bd0406349824281e300b459140ed85960f040e540eba49e49c206fd4ab12bd03165ae80a78326) (ReplayFast.packedGroup 6 0x42a424f41278dae446c758409b99d6358c1578d7080bb0bcc33782a90072127c03b8efe80b70aac859805b169e1294135904680b7129490b4025804a43a42a9957c804b016c0128127023e3f7c7b18dc32049009602d90c51b3a0674155922d2212009402e902d02be05cc7ef902506c20dec1be908d256a1f8c7b190ab136a1c3c2d0916a80bb016c8628d9d055615242aa809b21560abc1568f0b20b2025c02e894e813715542a4819d245a016c6ce89b52a6a23bc9b540258072016c6ce819d0556026c2a48555004a42ac17982a90cce24a42ca874f258500960128d9d05560abc1568f0b20b212b413b86b2813700940ce922d205a3f7c81292b51ec623bc0a4405b833a154c15880371c061c442c8400589920b4487a90cd00b6026c7878097020600149588f6f222223cc81740058556026c7879257038a001483082ad215e0bcc8cb409b85560acc157906126f642ba02dc4c9099a092416890f5219a0aac111805b1e1e0acc830902f005a06a47b7811f032e498a02dc667136a026c081867903ce40bc7f08dc31ede065c02d802d2559088e15592fb215e0abc1568f0f20c2017433f802d04450b4626684c90492108c35d42cb8c66194a163d26706ae4b7a158c5532291001608f800484930aac89390c9094a3c3415982af20ba2d3c856420988464cca0d4d4cb2801048e0ce8f3281db1bdc46940ab81c20f940db9306812b064c09180ab14ce03b404a8955023a2a7204ac1a9005a02520d4c123153a03b408e412381561b6453340ed8326087c54640ab951a02ac54e80771552064c6ea8a830e4603b44d08aa681db048c44988d125ba03b44ab40ab80ee02aa076cb1114a902ae554823f134217f45178aa711fa37541828a830ffa1c8c52a80a7962246ca04ac0b721fd024e25881cb11b2073a046c0ed011a2702047c67f092623e4339408d811a02540478093054202dca39828b1de902360d480ab0fee0234076808f012608244889385005a24ac03b80a6841324544d08094835303b4165808f011a1fdc04993850c9a06a2055c7f7011a023c049891b270a26ec03b89f8812b025407682090156283c03b89c2815703b40468093246e22dc04787f7270a247c75789c2812b0b74055809513f206a616889c8812b193403b89ba811b06a404688b7111e092404a82b100ee03b44dd923512790ac607689f9034a578204ac8b7111e4e3404a8a0f0db221744e44095812a024c33085e3056109260468249116e223c04a80930cbe03b449e82c705bb27cc4e182d1818203b2165c0c112290b1e076893d13420ae44dd42c3a90a064a124c8b7111e0234124937500e253844e1424984920ae636c81928563191448e424980e202ac4f9408d8572023448680ed223a25cc060896c815703b404a80931c5a48da046c08d015626040768095012606a445b88b5111e451432f897d112a0f3c40e8e53058506a691b80ec811b0ae44a380ed002202340478093049224340d4897304221fe415d822123aa044c4b64249849208fc4b9424981b603b2055c0ed0c9a25cc06d802d124a064c32689730eda03b404682b10cf6447448680dd04921bf418f8f6125724df405583ec856319344b980ed12fa082677093748353023c04981a881db08244e780ed0fea22341048193012a024c03b8a170cbe087c50940ed84120b1c49180ed130a023c0499385142e19344fe891105610b1e1048eaf139d0b0e32b891c841308240c942b9805a2492104c7110ed2448c076825b0ed21c4404a808f0126563c34292c3133627cc48d897313f24e1416587f481db064c3b880ed0e2208244cd82430052162412d86d9137619fcafc40ed8572064c0768a1306ea1bfc4e7831327290ad634082a1069103b615c82b5079e064c3b8809501260f941f083e312c21c947328a172baa1a1c191870101da13ec05585d5090a1af215cc9230586284c0c98771011e024c0168943058e1fd440482b905f60804204839b120e51944b042c7858e27f43268a17012a024c165c88d0cbd0b1e047809312090b0e4918193011e024c1ff89fd005a01c44a181a912c10ad6158819307ce0c6c4918193272e0f9c17d8095011e024c1cd832712c2285c19882b5057208a43fa89fd111a0ffc32f8a12856300b44a142a386760cda14fc6852471022e04d809d01ae0364a89400d801a022a14bc09d12b10a0e85990d707e6402a13bc5ef219509d617380cc84db33f43ad4269a846174a12bc5251f41090e1da824284ab5114a8742518886017cab7424f88ce11a401c8268849700b45a64247886e557a121c935032508bea1d8152843700e42e59212842b06ec1d384e70cfe18e493c867484270c7c3b242118e3e2422101c207040508263889122840f1c443b491228407006c3288a2d0ed2080c510872f0b06466c965864b143a286c514820729f221ea101c01b0ca228b421b955f0405081e21b950f0407192c514401b803629cc4d08a6a83ff096c0c9401b8036193c00d8655031e080c0ff83f10c9619449f68a7110be04fc1e78721048507fe00d81ff0e4226a20ffc02d000e063c2ee8a5703fe04fc1038a4704120f3c3068a6a841300b4003818f14ae07fc09f8693040646cc17d85de840f4b7419887251449080e0c7802d000e006c50f820314ae194409f86930a15080e0168007031e))))) (q (q (q (ReplayFast.packedGroup 6 0x32ba080c28d014d007600e85530041029e145875919961b9c6c2801b08f611d46bf8d81277a54f425b40a58b0a064a048cccb00e3361423a8d8080a70f54198834f101600f641483f707aa205c41488cd230a46740ab83f51b7a3c5417180f90b4e0d2200dc03d03fe006a01ec75700361c440b0401b814e014c0168071031e48dc45b887d111e006c0a9871915ae00f200dc0a700a6064c038818f1fea0474110818f135648dc45e8789116e202c43e801b00ae04fa038c0a700a6064c03887130bfe1a24a4280a5002101c601681530c9a04fc58b802d047e2aac0a9864d027e2c9c18295d90285014e0538053012207ec03880530122029c08081fa822745bc33c85f3166104061a09237118220bc0c7802d13422ce45ec911d1fea1b4c56d409180a6063c05380db014e014c0c9801b831e024400d85f908a5014e053802d022604040d79237117a1e2402985ed03262ce4a91868f07fe4aa4593405386c217fc029410182260d842ff8053005a04020a1c645167d044e3268113027e050c0538195060a02ba0a1c0a7005a044c0ca871f027e1cfc45a88c1228a040408dcf070495044e016811b116e202c0c985ff035654341ff8b271f3a08848ea811317b1046e05385ff1e2606aa080c9cd1555029e0538eaf1869029e053818f023a268461a40a782022f94153813f047e4e3c0e08773186a37544d0811b18a21c8c3fe8693014e2e72080c19300522d14153813f180a2e7415d83cf0e4a0bfc00d810118a2255c466880b28c904060148b4502022b9c15d83e3079e30145ce8771015626941ff818f1f4220248a291a50b4a050a080cc05173a0aec39283cf0ee20fc4153813f29d6063c1059355020208849ab8c5084170aac39282a7079e00a45a28331027e269405882b518a21a4c1298e6304160b6c4208294856b0ad42f98fd485ff1dc405589a505bf123c89442bb87ce1dc418a9307037e30d2153c07718690936126842c842b0d1caa64099813206ec273867d0c32085421f82a707823aaa14cc08115f10a5e3228af8841339841044261821e0b7a128c67d08d506ce76e8250817702ec20440c98366032463441b384c202c491b88b710fa06cc14b831f2b1a02dc110943b257231c214bcc73005a2d3413080b11fea088491b88bd0f1222dc405887d00ae06ca130c1b3040e318a125cf151b7a13441ea8331105e204c3c683f507ee3e748c280f903b20b9a0d9c24b15da0324634911d016206cc3b48c62836703246348aed223a26bc05840c98c9e03240584111935a36f41ea94711e2a13441fa80f903b20b6418c40c98182316200bc6990bb60d8491b80171df248bc7ff881d117a277c4458789244e37c48b684c101fa09aa05ec1d705ae06cc3e980c8814717f410f80bc810309cc7d4902d295101ce1ae89290615011e1fc83f5057a075c2c94019844209243fc88a30102006414982b705760bfc18380a30442092446787190e7e22dc405834d06a61bd4199804700e5028e126823b0442092445186cb0d1e27a414b809f0e321cfc45b880b06a604c479d407380e21c6439f88bd11160d8436480a30f421e7491382610c5219144ba95570646245a00cc22104921fe4451911d06c24acc97d868f0d9a1b2c17f830709d2006438c873f116e202c1a683530666044415d804701461e8491382610c2e01ca088c22104921fe4451808125661a3c36682ff022101ce02986bb051209e4039401986c2108c20e828705120d7400c41118caa088412488cf06c21c6439f88b710160d3419982990fe22084aab8111122d092619588b928f20d32063c249018d04b637e871329d90236046812c86b3023428b4357811a27ba0e9c08d03a50d2604691e4868702348f6433b811a424a0a7c08d029d0cde0468f1e866b023499b4327811a1eea191c08d11610c7604691de8633023428e4317811a100a189c08d23cd0c3e04691c885fb023493d42e7811a546216fc08d0fe50b760468c9685a302343c042b1811a5272157c08d296d09de046942684d702346ef4249811a1de2119c08d0f65032604680c88447023443c4213811a4842104c08d0efd05ce04691ee82e302348ba415f811a471a0a4c08d118d00860108d86814b0d84029409182920244052822906a2087c56d40a5812219240168b3f09fa029476b8b38812319240a4802d246e22dc45e888b012208a40af835115c5057e0a482250452223c2ee815f04262b820afc3610d4248fc40e865d05c21bbc0b887e0812348dc45b8153167e1a843428090829300b40a480771671052691b88b7026e54fa095d4a30161048e2c181928137171c0c940618ea20d7202ec64f190d016e5ae8afd223a321a01ac0611ce900960aa946527aa20443e0886910c65022010c52719f9001626484cd097a0aac2d28005004a082402e8021094a026a010c4cd0b4a132400280250412016c01a8373033a00843358e010746164201ac4cd0b4a12f426480250412016c0ce82ab00ba00843358035024648b40b781270cca24a409586db25e904ae3ad81278eaa101c9674123825204ac252809b0e1d00d60ce87490aaa1642010c4cd0b4a12f426480250412016c0ce80210e0a0df42aa8123046605ca010c5a5097a133426480250412016c155805d094a026c36b80210c5a0e3a010c09d024e00d401080370252) (q (ReplayFast.packedGroup 6 0x4c66080490b8e336402281d90e261c44329861b0026330c0078cc9198a10ec19d8cbb09921294669404999821c4c38886530c36330c0078cc90b2a162c0bc852f009232fc0ea8045052233140d094cf197a4f8c3f24049801e06740b4946d05220bd42404005809200140098cc3199a003c66480a70c3633040eb8045198a10ec19d8cbb097a040c252850519a6171c2648cd8808b09f46654005832e0124053861b0026003c00281270352171c02281a311be063a022c00f0eaa101c37d870104fa0e449678179008a06ac07a949b0f221e5c8f587d3299e35746938d5103ca4a420d5c00f1ada34a46a682671a2106a638885950b1606f40d1852f04fa01140d5850522ca06a20d5c043001e03a4081807f0f221e4c8f891eb0f3e06ac6b694bd1a2106aea67924519c106a626a8448824f04c400786fb0e0206a431d88df0722011409341a9801e006c0c78179034221240d484711b0106a600781ab1ae206a46c941ab801e06ac6b68d291af6344426782e5029106ae034949b0f2206a46c68d2d1b36133c19a41a9895a526c3c9879f00864914673935119b9063e38885950b22171c22440058e261c4400d81970092029c30d800f0e2a06a42c88553000a571408f93630396451ca78817f08e2063c6b7417f801e35c46c78d2f24e633aa002c0490e2206a42c885530b2a171c00d81970ada003c37d81ab08e235c46c78d8102fe34bc6818da305ae09f40eb83f3030e0cfc096800503a506ae0248711035216442a9852f0b2a171c053861b001e06ac13e8de91b2636346b78d2d1b32354c16b80f503ae133441e41ab9bd235fa0d4c01b032e010c02480a70026003c0bc819d0332237c4248de91b0211c46c68d6f1b3634b40eb8342832f012405380130e2a34f400d81971a8211c469f84a1095a350c66f84c7035634340ad8cf7035234920d5c00f1a720b5c389871503c24d2ca9c915519ed065e0078d3901ea18ec46f8d37020234346e781811a490406388819d29b9012608080a70c36004c007801b02da012466b80ef9aee36842388d97095a33bc6c3843b04fa356a024c01b0026003c0ca8cc9199a334416b806f08de333c25084ad19a632ec263804901de0acc8fb81d71981065600d800f0e221d6423e84771b2635c425682cf19d60acc3348179048105b66618d4108ee351a080c0130e26006c0808cc31a8e11f469f841b2a0a02a2080c0a70c7618cc0b681008317003c664847d1add05b600d80a70c36003c389816d199235ec6a6847d295e35bc8f584ad083654143c88ce3031633ea0b6c0a70036186c389875902da1fec22f81cf2a0a063c23e8cc5087632ea0c7cd53087633a20b6c00f0026237c00d84a52a7a05b46a9847d198905b63ac86fd0ce6186c10294cd23d61e440b08ccf199a336c2bd87110a5215f42b78cbd11fa4b9c0cb8cbe82c315f4a4d4101801e029c319863b0c3635dc6d98d5b295e10ec3f08cef10961294a9e8da91b2e103c265848a814f1c4c3888652808b05e400781a1033a32f467d8cf919fe382c67a4013850e09e40228d7f199601a40078d6b01ea1c4c38a800305aa091476e8d81094203dc0098d83007e0aac263866923ee34ac0f98df6808b332c02280a71b16003c6b5871104f2000c080801b08fa361c0b0916f0b1616446c185c702f2132c6c48d2b03b20cda0b0cccb001e35ac6c5854b0aa6362468984d103c6024419b41018e261bf437d87111e39029e0158ccb1b0201e6238801a80571c4c38882ca801f0404015800f0eb21feca9e916f23a200ac007875922de1feca9e84b322b21c4c38a801302c100ae1458d810516006c23a8d85003611c41458079014e00ac33480f79afe12b4672402b801e05e401540a7850a0aac00780a7051a03dc8ac916f0dc2517430d81611986333c669827b2afa331466d821b295e331c92487e082c3003c07b86e102c2003c388828b0dce05b40bc8573226505b6695870110de0fc411a4161808a010c69f40f7821205b43aa828b0dce53fc80c84d90de21012053c0a705163612053c28d02c205e400d87130e220a2c13d80f7014e194a0b0c00f0e2215cc2c8816082db1c4c3ac801e82af362429d8d128057055c0154101851604020b0c28b1b0d055e6658d2b0eaa1d6438a8091030e079c423826c805734ac3aa8759199602440c3802b04d904061468cca8123055c689400f84f60a3400783150202006c0b080d901c611840ca828b01210586007816123ae3caa0b0c0d5051a003c19283150eaa0a141458d3b19961014695933112c902a62938cf6801f04043248701015208d400740f78c36332c0018d3b01ee11d492e8d810f2218cc8f594af1b15003e080801b051a09ec14580a902c2186c2978d851996000c07b847508fe05b46c08d871afa18cc2a98d8b1a261314007416d8d4e4fe2054c0a902c205b40f6828505160a346898d3b19964014695416d86220fba054c28b020235f415587550eb202a415f82c119ca0a3413d8ccb1a76186c00182e1040a098c3f0879f113505860c7816d02021c040b0418f8df61c040c782eb05d248f20c7c10104e606ac0c987550bae063c2ea41ab8e261d6400f81958dfa1bec7ad88ae831f0404380854f02c30a2c37141018e221c4c080865282af332c0c08d2a827f1a8409f414399521a4c655413f8d32) (ReplayFast.packedGroup 6 0x1d5423a803f00ee13f414f8d31014e573c6d380390816131c0468d45020205e40c092591a31023601c8d31001e35d402080050d8e1c4c38a93b50b7602344fd8d90820334c40078d7529ca01a402080050d8e526c04687910f323644418880713f60be4246911f0b7619541548d64814f34c40078d7500821c4c20e84a72a0a3b740858d051a8a27ec0c394c91b2101de389801b08ea00fc020800f0e22162c2ca854f02f201dc6ba8d19014e369c20e84a71dba33b46158d44814f006c23a84c7001e35d40bc852f014e356416e81d51a6101de02084d7000a1c0403b909d0b8100fe0078daf1aee128425680f51b5233bc01f8165222d0246a5c8430808300140ac804080e30acc14e40498e2244ca020c049199601040248cd7012232fc0ce8168809304040488041000a003c3aa87590dd61b1c389806929ca0504024816b003611d423d8161253e501c0388da31ae248b42618d8f020613ca0b5cdaf02d31d5438888e08093003c00287550eb21bac0488101028201040b48daf0aa6067402441698036003c00287550eb21bac04881010282010437d86ff08f60584a038561033a01c20b0cd970aa603ba0a0cd190892006ca03847b1a29040e42882d7064504060208005001e1d543ac86eb0e2255f40818101003502460208005001e1d543ac86eb00360244abe81410203539c3aa87110201050604880410eaa1c44081ccd7020317542c540ef9b26365423a8cce81231d6400780050c92052c22493bd0eaa1baca0384b2808b0b540228cc48107003ca7280fd199101062b68040800b001400d4041a922064a002c04101221c4c3888083198a001466780ef1986194c102861b299a10ec3f08cbb109654f42538cd1222e334a077c0832985001604194c3000a020c66a846d19a21c4c38886530c66336c262861b08f2335c02080fd0122331400782911986040407782e6810701040488005001e1c4c38894e5010635640818d9529aa11c46d78d9f0ca6186c6c282870202351468c94cf23d61e4492e81811a61040e00280830206367c23b8daf02820a1c6c241418e261c4400286530c36040c6cf80911ab2003ca7280411a8a533c21d87e923d633b441f8791094e49746d381790826131c2c8852f08b5040e3898005012235640208759083654f476e951119da351430d843a81070104048847b08ea020c6a98d552a7a0914a038ce11a6e357c16c93ee810711d423d8083050e35fc1228d808107010416a847f08f60244002800f0e261c4414886530106018c69f8d47083654f4a0389190202541466f8d4b1a92343467b84c503c64d2a041c61b05aa11d423f847b001e539438894cf0fc2489c8f591d30f3e1e4492e81790106105c6cb86330b2204046cd854b1a2a13141588d98810705e438987110e2a4a7cae292450106340c6758da102fa129c2c88d171b3a153c91684bf1b4609ac6c7408382f21c5438995c5298901060488005001e1c4c3888d7519923534a7280410f2247ac00d847b08ea35bc6b88245280e194c69c94d328290106007871302064d1c780808324be34e4671804102f233ec6b580b7058d040e007957f1ade1c4c23a8d71083654f4a8281ce81df32fc0ea8cc0814f09f46c240918122029a054c655071d024602280050c7609f40244063a9ee3512024c0710035004e3378216800b0014009800f0e261d54388801b0092194c30d80631992335c6618091199e11bc66886330c76336c66294cf032610ec3f08cbb1096025c08184a519a64fdc66382f10282174a048ccc3001e33243898759095a007c65d8193248a13dc27f87a12976489c07394cf05ea3312031c7130e22004c02486530c36006c04880ef1a8e11f469f94ad00c602a2077c7130e22004c02486530c3602440778127a95a54f48a640ef8036001402487130e22004c329861b012218cc31d80ef08fa062c6a994cf23d61e440b040ef89aa01a40078d771b66356c07a82d903b610ec3f0922719de212c08184a52a7a36a46cb93f70996359c10981d11b75024600d800f02da065407740498e261c443298169024e169400280490026003c30d816b28da0a4469d8d2b1ad6237c6c594f105ea010c07981d905b225ac2408091063905ae00781a304fa04040b58d391a5235ec6a68d1109a2534c0a4416b80d203d40b58d251a9634dc68681d909a20c9c1578181257d05ae0b584d10992357c6d6843b094a33ca0b5c0f502d6349c68581e305cd05ae07a81d905ce357c68782d9029105a609380050092004c00784d925b6212426c92db0b4a1bec38886ff005618d40b58169031e06742b5418f89b24b6c30d82f9001e1c040c7817922520fbc2fa83c103a23bfc0cb81a91a8234bc6aa8d9d09920cea0d4c0f5099a06a468682e71a1d06a6266853b05ba355c4598d1e832f003c6b88d111a4222cc6b9416987420ddc0c74127800a01240098169032e049a0d1c6fb0e2209f40964197800a004c00787130e22034407282f905e20bd428285c70ca635246bc8d5d1b6a35a430d843b113233c432c84a51b5505a6009800f0e220d84a78829107420ddc2ca85c71af234d46ae88a71a39049e00787130e22049c0b48d491af234d4329827d0c363574a6791eb0f22526ca0081811a12495c68e41698e2207c42e392a107dd049e007946d1b1207c41f74049800a))) (q (ReplayFast.packedGroup 6 0x426c7a68e9a80c7003c64485ed047e2bfc34486c713a201c430c808f0442018c0418bff0ee602840468bb707860242046c34107da0f141e382a5036e039a041c00f05723222038c00f191211044e8843f0c2a0f3c0078c890a1a003c644823f15fe1a643908bab05722ffa007c07110fa003c046842f0c06182c2ec82210106070c57f408d801e01c443e89d1011a2bfc05b951d2b524ae40848221278a4d2405881b701d502360468070801f003c649408d805a27745af408384520242038c8a10d8e2744031875700e20234041809f016602dc2538aff023a026c1d393271cae06e40da409b885e0a4ca0d8091805a2d7a041c08d0122018c3ab89d1064212dc649809b28ea020c1528f1101cd020e0318757011a02441908c9328ea12dc04d95a915fe17fc36389d101064aa45ff8f11024a039c38586530d7219d204dc0630eae1b1c068809b067a17ec1a3826f1001026e8c881bb292e073a048c42f09d2128461f86cb2702324c34795690161023600280630eae064457f811d011a0cf4048868f0d32172c05881dd013613a489e82c317fd026e031875713a234048de8fed07da0f3c3788bb7005a2ffc88a8b5e8123018c3ab89d10d964aa42748bff1a0246f425980b3092e124c3788614811b018c3ab89d1074e020c36592a909d22ffc68091bd096602cc249929681071a3c34c812a80e34e840318757119a22842ff89d100e22bfc08e8933074e185472b83cf0796394c0dd80b10fba1a3c3b092a90e4a2ffc5658bb680e3018c3ab89d1016e045c64982a125720e9c17d8e570d9a4e74347895a80c700144cd938f1911012640491451fca36f2022c4370035010607c815e807f0014891402b98ae193462e402198ae279463c401f904a21d411982b100da0da200ec0f903b2057a007c11702390016015801b007e007c002800f1b1635ac16c80451b0a00746c0846f00820a243638d3b1d5203da00ec005008a3614083800f1ad6007c6c580210036049c26a8d7f051209fc69d8003003a51748b784630c36360c20594cf0996554200ec00f1ad634ec002803f04fe000c10281790ada007c38986fd0df61c0438887590dfe14bc62d801d1a2615943be946d1afa07c46dd86750592358400882ad086e2c2a022c01b007e11cc23c8d81024e35fa010c03f0ada00143aa87111192254c010403f803e00140318289051e00fc0cd804904fe362c0018553008a188c6c04063807e018c038801f001e1d543ac804101361baa020c01f0081018e038875900c624642cb85c7096501c6389871100e2194c00f8755001e01de14f819280e3186c0028289003e003c147827f1a76362c6898d891ad6000c26881e3067634aa022c005001e52ac69d8d6b000610ec6724041800a1bec388827f025900fe002828f1b0d007e00f802b851e001200fc1930036003c6b5802b1b0a03f400f80050e261c44329827f0512186c31980031a76360416a843b040a13042398ce502e6361ca55819b1a560754689402b800a007c0078d6b0e261c4400d82890056194c69d8d8104fe186c001843b299e339407b87e929561294206846f107e360c6c384c70b8e066c0ab845a803f13f43aa801f007e360431988fe807f003c002801b1ad6361407e86c70e261d6403784c108da35fc02c84431d7634ac20e84f3096e21443f383351af9007e6c28d87003e004c6c0401fa80e35fc23c801a802711cc00d4005807e064c009801b003e11dc23f800509fa367a01fc0130036007c0c9800509fa003c3aa87590dd6501ca6a401f800a0564009801b000a003c3aa87590dd63354239847919a2501c6674013803e332c00f8cd700821c4403b8cd10036004c667846d19aa171c2c5854f197e001436b8cdb099e003c66482d90b2a05e429781a11982098465e4013803e335c0208713253e004c65f954724b1004e00f8cd700ee3344037800f1992004c25684a719aa020c0228cd3097e00143638cc103aa0b42009c01f001e332400286c71976004c66d82d91d52530c661401399761c4c0078cc9000a1b1c3ac86d7096e107476e81b319863aa416a82d3198a004c663401f8082003c389801f007e01dc6bb8d972a7a106c9798cef2a0a3b7468d8d0700e2351a03bc041000a003c3aa87590a96018c2e3957d0dd500fe00f801b0082003c388847b007e01dc6bb854b0b8e162a03bc01f000a0874020801f003611ec01f800509fa018c36b8db31b52132c03b855d1a360b646c382871a8e05246994077800a010432493d680c71c44082403f8082001400787550eb21bacab28dae803f006c02080050d8e003c388801f012200fc23d84711b3e35c42e386d70b1636942a782d91a2e018c6a08ea919d612946ce84cb029234ba031c471050e360201fc01b01220104002800f0e2203bc6b78d930b8e03d436b858b0b2a366c297854f02f20b642678d152296348c68a800f1ade001436b8d9b05b200fc69f81491a5900fe020803f19d2071495d403f8eb2027c31284b8803f010400787130e221c5401f8da11ae2007c2e384ad0b2a33ac0bc866905560acca938d40803f001400787550eb21bac389801f0036010403b8d9d083a129c76e810b00c627ec0bf40779b3e001400787591ae203d438986c7091212fc8b395cf10a6102c6e4403f8e264a7c3ac801f00d2006c0208005001e) (q (ReplayFast.packedGroup 6 0x5c57b8019840e003a00bc193002e003c02e800f0c9e0c1400b82ab07e2006400d800f0ed2069c62b800f0746192c6418699089e42e4a0990b28033003c1d28a8706960e8c32589e50042320c176801b089e1a6409b8f5721e23c9c23340178ca2003e0028017001e0464002800f0cf6018a00bc005001e14f40c9400f803208fc02b8019001e005c91b88b7111e21f40168153008e3ff45ab40578032003c00b9237116e223c43e871900ae32443998c8680af003c00c8017246e22f43c488b7101621f402d8c851fea088402b405b801e48dc00c8719116a451445e878900674c7461f895705f613a41e781328033003c00b801900b600cc0388afb00ea4c72038c00f00e244745fb9055190900ce03980170032003c019807b263900ce0078071002248dc460882f116e1fdc5fd8afb243600cc89c407b801e1c640388017002248dc45b880b00b6006445a9145111e01d41828bfb069a255c1a086f5079e236c1e24075801e1c640388011246e22d48a288bd0f1222dc4478acf12262bec180830912ae30fc8ff8341079e0f64261831923d20f1c297829880e7003c00c801700e248dc45a9145117a1e2445b888f0e3201cc322801b00ea2b3c4898afb0fbe2be4180830912ae47fca8a813507b20c6203ac305055a2fec9708bf880e7003c917931d0c8a322a02dc019001e01c400b802d1656054c82a8aae808f08bc5ab4019803200b45ae401980e2003c00b834b00b632440089237116a451445e888b116e223c1b08645003632341b7903f25c21a8491f903b09924a2c40e81e510ee16aa00bc00f005a006400b805b002e272c11b80170032321c06d800e802f003c03a80db00e2003c03a807b223a005c567896f046d005e007807500f6447491b88b5228a22f43c488c100e608ac112811b008e2af4489801715f20d04041881d0d96245c36683cf07ae0f6407e84c3078e0c642978080810700142f9873506821c3c2838273246e22dc43e87190d1e1a7434f863f088a006c2198085079e242c3c38309010502161a0873504e60e441e3855b0101020e91b88b510ce1c643ae912103b20c641a48575029e150a023c075001e01ec91b88bd0f1222dc405887d008e015a03dc00f246e22d48a2802d00e22cac041808516362bbc783868f00f50216041802d125a08da041c00500e200b4595800f246e230441788bd0f121c6455783052bd628449548ad316b20f3c3478b1b0be609cc1a087350e1e18fc8fc83910ab610d203ac019137a003c91b88b511824514041823700e9020e002800f246e230441788bd0f1201c45fb8af7060a486c1078f672bd644f456983cf07ae0f643ae868f0d3a320c07d8baf1eea17cc0b8873504e60d0414590710e1e18fc84e884e80e7003c00c921f1fea26f45d79237049222dc3fc882b10160d34197823715ee44e49e8921a808f088433f8073001e00640169237116e22f446087f7101620bc041808506a63fd457b813702720c1402340858f122d5c1f58aae810700b400c80830cfe022c11b4083801e036c5d7921f16ad01ce0078019005a01c45fb8ff5165500660168071001e08fc0398bfd16562b3c04182210032487c5c0408380e2003c33e85ed049a543432291d5087e13e45fc4073800a003c33e85ed049a543411f8083010a27145da8afd246e22f44608845105e01cc32291d5087e323400d842f0f7a15ec0ef86151d8e0f3c62e890b103a0fd489b84d10b520c0c1ac4073800a003c0418085176a48dc45b880b005a2d7433e85ed049a5434110823b069a0d4c1978ec70c8a04dc54583a10c2e094400d886d061601cc2c54085811e08ec110800f0106023438c8085000a003c33e85ed049a543411f8abd246e22dc405834d06821bd4763864515d22be4300801a811f003c33e85ed049a543411f864523aa10fc91b88c1105e023c27c8af8811f13ac90d408d847e00b45579237117a1e2495486450d322d62041c361001e19f42f6824d047e00b403883d5010627145ae8afd042202bc41588cf06060fdc78a8dbd03b21a3c26882fd13d21f4c046822123aa026475e408d9f323d240c194568107003c057800f07aa08b411f8305052d01ee9388b5880eb2ebc0388bf705463c1c1258b5680e3003c038807500f60db449e407b801e01ec038807506360ae4792881d079e0f9c0c9407b80e201d418d924a80eb0ae40078075034a023463c4075857200b40078075246e0cbc1a088b7127a202c5d78b57190632149f0807a80e30ae4007808300e200140078acb127a0ae40418c85175e26e41f882ab011e4c64643408fa46e22d48a288bd0f121c644ab931d187e46ec1ee83db061d0236002905081070014828819280e30014565893d019a32143b8932500e101d615c800f019a48dc3b888b7116a2dec4479145127a320c8f48c8480e340d4643400f800a003c64a868500c74ea40c9400f800a003c64480631e6e08fc038843f0d12274472b80cd290a2ffc649869315fe4aa4450889f111e45148f4850c80e3018c0078c891e6e08fc038870b0bde17c405a4071800a01c40078c890d121864110806319261a4c11f8aff019a521427b8bff00ea0c1449f92a880e300140078c890d121864110806319261a4c11f8aff019a52140508bff060a4aa4450889f0fee451415e82b725ba027c1498bb70972) (ReplayFast.packedGroup 6 0xca008c3310e4a468a007c00f0eae019433f804e801f02ac008809d0196035406b80d9004e003c0478f2e8023004410a80a7005604bc05d402b81de03da008c06500221c24385870301010046015802f0022003c07b870d016e0f1a008c02b005e019400880332416508402b83cb01b6395a02bd19101b636ec708401180ca1c341e59183219e0cf47e68010805f0314060402b80b601940668057005603ac00780f709ca00ba02bd2ed07960f2438594fc8057019406680a7042a072c0e494211d56395c01d83cb005604bc08f892704be419c0f880f700ae03fc33880830a9a0de49d640a7814e037407b40a3814602f401940c181ea003a05ec0bd01823cba007c0ab001d02466fa8fb502123ec2030c3b5005a08049cb80610121046e03c900b1ba63ec2076c0ed2331039e05180e682333bf485a82b32091045e7d9817b201d044649789450a0900f6003833114fa297c8cf880b0079006e241801a8217113400d410988ee006a03ec07d0035041623e801a820715f400d410188de006a07ec577003503ee227801a801f168400740f78b46003a07ac491001d03be24c800e81d7126c00740dd893a003a06dc495001d03162d7800e818316dc00740bd8b72003a057c5ad001d02ae0df800e814f146400740a38a26003a04ac41f2a0900f61ea803c80cb3abc0074011802202aa02bc0110129013e008811d271e02aa019c59f001d00ae7ae800e805304fc0a14019868200aa008c0a700ae01940148019009e004438c88fb00ca48dc07588bd116a2a643c49145151e0d440198a9a8023003c2bf80570032019401691d707fa06fc00894b5079e40ac2d280c080af064c41180648033019411f8193246e22dc405805700320d4c09893cb00c9006600c80af00ca03741d09237116e202c1b080650556015c027873b06a2194c30d82730006083413287e10fb208c402182811d09009607c82d900490196053801900ca48dc45b880b00ae0d3c19780a3001d02be2bd801a80af064c00b8057005a03140a98693263a207417d83cf07ce02bc008407b81f202f2031d549001d013e07a9237116e202c43e8063009e018c0c9835101ea036c7fa8221251a03bc00d82cd2b1a018c14d868d058212ec03d84f709fe01d436081850af610dc82940f5805a48dc45b887d01de08bc110888f02a6018c2ee853e81df036c031928d01d74a1c11b40e78b3a003a031c05702390186121801b23ae06c4031939704020ea406f806105d60e6206ec03f0b9a1782068c56f003502ae64480ab1baa064a055cc6f0156303c3918c9d01a20f3c1ea860d179103464ff80d10b4a1fb44c1848912e20a4c0df802d196256ac7328cb281a327fc0df802d16de1d8c466880b111e0724098919f069e2f2437a832f0c1a0f2c14980d107da5144a1589c7196103460df9190818306fc1a240ab993a1dc404c80aa8177508401d40ab805a1dc405589ff05be208cafc8c88816f0f2c8c8825e80c31da42ea80610c964f6205ac203144d02ce11481f88163064c0588769005a2ca40598beb016e0e943258b7f0192405c05a40b794b202c43b4801b005a2ca40598beb1e7a08a405ac03f159902ce32780b197e602c40538bea81632fcc38c801b290e015c5f740af8c1a003a053c0c1001d001600293528143001406e409f800a56da04dc0051c01026600292c2812300145ad408f800a5212046c0052b8102160029302810700145824081800a507a03dc005125101d6002915e80b700143ad402b800a1c3a00cc01900ae0042014c011047a003a012c4d10691006600d802900320094015893d0af6016c5268e6b00cb04c4a68800e80b715ec0078193000a1c643b88137262e087c02d4063800a024ca42405b927a1cec73591b51d962b041c58bc50dea04f202bc9a1001d00ae8eb83b303261dc49cb85810176175427b86f0804b208c0c94019832600140148017127a2db43b893250651005e0c980050ebd003e007864f000a006400b8bf7001e2fd43b4899a8033064c002800f048606c42c1856d00521dac00c801b13364e3c5ab8baf18ae2a1ca1683311e9e04dc012402186ba006a00cc00f073e003c00d801700c62fe43288bfd00322f9c327824717ed006600b800f074627945fa4017805a005c00c802116ad006602b805b0239005e007802b0032005c032819307aa0cc40bc8589140a01242d28f9d28b2535c8cc81f501f2515c8f194ce802f003c00b802b07aa1c9419880190bb601940c98589140a01242d2919f0a424e92015c00f003200ac02ec3a5032500ae00c8193001e25dc50286510c9613a42d28bb529de2ec200bc193002e0f541988019001e1da42c48a05009216948cf91990262052caac40178042005a00cc00f00ea01ec00c8643002d006600781930ed2017403a801907aa04dca3280ad1016012403688290b06014c1fa8305005501ee0c98075001e1da403d938f002d01ee007876900ba04dc03a9465015a2024405804900da4514414858300a63c540888699005501d600c805d04523cf400d4017802e2eba039c33107aa203200cc1930042006457b800f0ed201c6002899a80c7192c007405d80ae017432a811d00ba015c5118017150e292432685b315150176544805b801e19fc0ff4057801e1a340ff404781f20c62010c64f001d005e007864f0326)))) (q (q (ReplayFast.packedGroup 6 0x3203cc0791751019e01c8005005e005c033819301965174053807981f60344876403989d203340c940318196064a011c0d90325006601c80310046006201ac0e901d600d403c80e481df00ac75940eb8202041473740e99cda42ec08490be816b03040c9408d81824cfc05a4055811a01540e640b59fa2173a046d5c506aa023202dc05b0221003e05a800e807b016c01e40e784b6003a01ac035001d0396304800e81c7080c00740df80b64fe206ec05b1329036e02d95b881b3240400740d780b6251206ac937001d0336a07800e8197279400740c7a862003a062c589001d030e2c1800e81831da400740bb8e8e003a05bc731001d02c6397800e8153016c60840a780b602c204fc05b12e9027602d8c0c812f016c52f408b80b62992044c05b165d021e02d8b32810b016c596408380b6305a03fc05b14c101a602d8c0880cf016c609405f80b62e1a02ec05b1489016602d8b8480971d4400740438ea6003a01dc05b15a100de02d8ad480570ee400740198c2a09d2006c05b128a1712004c67f00550016007800900ba0012004c0190512003c01b800d003200140048587005a1d2c325864f08d20084a94803f276900de1428018801b016c25e90b5001a251486c400d814e00dc00182d500da0024002800d0106088c109879109be3ecc0cd81991d063d4ca00900e806f09e400cc00f0ca2003c02d80050012161c00c825900960a44325864f006e55f4234850321fa036407280d300b100de00780190096192c8248e83008600dc102803b201d012e146804a80b3038c870832d00521a04089404b801e0024002819b1f66067c7a9810f2092013480781d5006e43cc00c820500da161c85a82d501f2192ca2f90eb28264f6423390fd225e102c189403b9d0643cc8758413098e0034079807f0f2247ac4188067091a02a487e4037801e0014004858722de43ac8248019040a09640178037216a0a440cd8fb3201e075407c835721fa0e3ca7d88e70caa43647bf90a4806f003c02d80050012161c8b790eb001a0a347418021094e3bf4334932105561e4417691eb00ce43f200cc00304fe003c8248009001a3a0c034874504f6192c32790b511ba526c3c8879310621e7c01b90eb00424a7ca9492451dfa025c02f84a7096200ec0fb90f308161084263848d00320bdc89d84ec806f003c00280090b0e504c8b7824f013e43f4879827104320dfc16c93691f66078486c4009801e192c87c804b277a0024741810521c216fc28184e101cd002602d804b04fe000c1449049010a0d84004846908ce038c4a2803702ee22fa004c00f00964ef400285c300121d5c04480870c9e016494e809d21c243f401486730116139c0b181ea810b003c02580050ca202240438059013a43f405b850321c2193c0428028816f003c02c809d21fa0b8c7a587e522ee02dc07180d9040a01b49de90f3000a193ca1b929d0eae438420780510052031c33c810d09cd02de002800d08d255e4297816703a205747d9409d89c61b0a042c005277a02142e58466810b003c5b8943680b3003c9de800501ae0384072846908ca16fc3279437084e43843ab8679071e43f4014c0450051012e00790f921d604240808e8321c20a3485a804b0c9e09fc14484a70006412487980b700b2277c04e90d905f20bc487e90a509da188c44c4059801e43ac87c81091d06193c13f82892092040487084a721e602dc07280e10006081494f828d216a01641b0900f281e02ec0bb872f010a1c342b080bd8156472a05dc0f900063ecc45f81d505f20d5c87e40b780b602dc1b084c721f20424741828d216a000c16a800d201e03e405d8fb3117e14d48a583ef03d23f7205dc05b098e01bc006848100f6436205bc05b001e43e40848e830202438414690b5000601644ef87e522ee027486c900f22fa3ecc24087310682021204ec2d5013a029e07c900e813b489c4f5808383ae403a025c00f21f204247418651051a3bdc77e90b500de0a24824811904fe000c16a8205087651bc7a58067021643f41c7865500960bcc17c90a521b225741e987ea8097016c1b0800305aa1b0c9df894521f643640f287af07e6403a002c00f000a43e4017804b21d604240808e8321c252ac0a6828d1dfa194413f82890cc642d40019049067243f2025c02d0096037c741404b801e00bc9de800521f2003408290e10b7e140c20d940701a6038c4f2800921fa111c1f48392800b003c0c987690baa012c80780051ea60034016864f253e54a492c93cb1f66511c0ea90490186401477e94ab1d05012e0078193005e1da42ea93d9000a48c40104005801e00b404187450096193c32593bd096a12cc33f800526c5012e01690eb00de020c8708021295602748988289051a3bf413f900f1f6603a48248119216a012c00181d505aa10ec08591f681070734ae2800f0e8a01563078082801b403c016800d1d0605e40c68187189643e47a9815b0042154c1c180e31e4e118a006c02d014e045c7a9805502f2502c090800c814f003c0538123005a05e404e902d2956071a053c02d201e05e487c818303123ecc7a9809d823e502a047c3a3001d0206823904500f238da030c64f001d016e0c98061001d015e50d82291499013e73d90db0212041486b850321a900ce1418101168d00be325800e805703bcada40278156) (q (ReplayFast.packedGroup 6 0x30400a8017010e003c0178089270222143a0401580c2011404240038046003c7a88029000500461ea8001058a394c0368205119a233c40588191112467c7e2804d021e08c410487d7002a4d3a002ca9b0116004409893cb1536022c5168229000900461ea919f015a20244059145102a20a478a8dbd1f8a0fd41fb800109a20b640f180f90676007c7e986ae800f467c4058829101220548a28fc5015a36f478a83d502a2134417183f5008e0fda000c00900021a8434c800d002e01840788a5317a22f1c09b8045016604ec5634001805a001c0008699002e021a003c0010d4200b40a980070022064a003c001005a003400383d50d32005c5a8819302aa03f407685a5001e0242008c0af00c5002e030801716d9000635586990d5a1c8419880010bb6002c007802300360f54008806d003a3f140a580390056169441488ad0a0e14dc2b280308037002c1b086a10d321a3c00b8083006e006400d40278a42147c12a834e8017405c000c6990016018419886990e421a3c019861f007a225c00094d70b4a141c013400180021a3c39086ad0d321aac019803d06563e74113806d0c3e097401a8fc50662225c283919f008251642d28026808307549218317064d00f639086ad0d560004036861f04ba00d47e283d51056233c1fb83f51b7a0c0c0ec8331007a467c40487830a6e0c6201ec17b069100d61ea8331102e1e3440c880b115a23544158f9d233e04546de83f707ea089c0ec830305fa0c4c439850f0b5500ce1ea8331230a205c40c880b10560fd417d800d0066519454d4033828a01da00dcdd123b6476415080df0e1654c2000c6990002002e03080170139000619886990d5a1c841ea801b00d6000400580b928063e6440c823110561f6c18683f480371a6401a803301620f5419886ab0d5a1c8400e91851f8a187c12e8623029600e42d281e3005620a4415880b115a210c1a78f9d0a0e045402682310aca1f5c2b691f1044609dc7c5807d0822006a015c3f700560fd201ac3310d561a643568721002e00d201cd4590056535a01ac061001a0f544fa8a9b003a4672019c01700c231b2018c0a707aa0cc434c803107ea20a4405834f002e003409b8a808063029c39086ad0d321aac1ea9017002201b400e8fc50d420bec01580730442005c63b8dd115e100ae0ea8040803b1e3440c88d510561d8c1fb801d07e900462ed833107aa1c84008836b03ea076440d8819111620ac31583f500de0102001c035000500a602a8002804b0a3c00140238176000a010c28b000500661438002801f012c001400d8056000a004c08f0005001603994291f32468483281d900d60092001c00500ca000c0c980c5019602dc11c80c10682026405590ce800b000c0308005001202942a7802f001a05bc094809b00c64652006c003000a00240528f330186038406780a28013000c00480c50325002692680058326000c002802d018a024c0734005805e032c00180050182517447f4005818200fc00180c5000a00346ed8061002e008427480091536025c06d9359144d00260018005005e018400b80210b8e13a40228008801b000c017800500c2005c01085c709d2524c06580c5018200b49e98009001a3a1c00780a10daa0204028811b1cfe37d429d80c9008a029c5758c6d028e2e8a007c38f00523ee2006c003018a00b49e9813101960304003803f001e1b540408229007a015a004c0cb00060314a9b8faf21be439429d80c914fa4e04540400580060314a55802d12bd000e01180310326000c05380670072030402187030e2e0014070809103e207bc01985a50006019c01c802f002e017c2c780a906b644ec0688f70800b030402187170006029c01c8005005e517403380610012052c47580d502ea0a3494f817901a214240068069013e00644698045230e42fc8109119099e01ea006c003014e034401c8005005e517403c4009809e003413f8039000a030402187170e06000c033802f002e017c00c858f0152002406b84d70d2d013e01c8067006753bc00cc5a50121003600180a700ce00e4030802f1d664eb403f809701f6176c34c85b10d95000e00b80030072001402d80c10086032c04887070019000e01c800500c200bc00b80030162032c97a80190942457494f804f02de00cc2b084d7017900ce0308515012a0bbc0d640198006031c3ab801700720014065802f00ea00cc06984d309ae0d7c77790cb00323fb2019c039000a005c9e38033019901d626a93bd2481013e05889b722ca158a001c039000a013c0838017017e4594017945d000600cc06684ab00e9033686a90b107e6402205fc0910325013e01c8005002e013c30280ef01224bd2027c003168e019c027942314f6024606085d2809f2d1c01c8005005e51741418109006601849d6804f0a6a3e8c6f6404f81924e0453e4003851a09ec0018039000a005c97a8eb311d64eb401780dd009d000e01c8005005e517403380c10ba616943028269275a013c048800306ca53bc527406780ce064a03cc0fb21d9019e00b802f00f22f340168b7300ce280c0308cab0196032401c800501a2014c02280bf21c501e60608039000a00bc065945d00c2005c016807901b203ec06640d9802e032c01c8005005e517403c80c100c200b487680d1019b31b45a8804504ae00fc578400d83e2) (ReplayFast.packedGroup 3 0x25c06d91a1028e00447ac4005801200340229017113a038c06e4003800a002c00180450025000e00080b5001e0184004800b0326000c02c9465101e20243c491450d96221476a4003800a186c00c8021004a0184004800d001604dc00a8003060a563456040038326003c7a880031e4e023200ac193016a003c0249464802704dc29686f7004d001600b800b0206001408180610012003439080010026025c06d8a4d17563d6400891a08027000439080450bb6543c9c0887b002607f2002c06100120034005800514a5002e0178061001202d400a801b163e002c5b48147007e2ac200dc0b500e1005603080850326))) (q (ReplayFast.packedGroup 2 0x2c05a8017000600140008bc7026e0114059803f158d00060028003002e02d4030800b000202740228257007e00da000c0010871001600180190042005c0308009001a002c5298a9b008a3e9cac68a2c80070184004800d00160004001800500ba293428580e303250016001800100c20024006800b000a) (q (ReplayFast.packedGroup 1 0xbc004800d0016000c000801b13da2a5c5e1813700a6001a001c0b500060004005802f0012017c0228257007e00ea001c001005e01a2000c0610012) (ReplayFast.packedGroup 0 0x2d00c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41041 : (runProg 6 (evenMask 217) (s41041,get4 s41041 0) p41041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h63 h64 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R Z7437 u80 80),(R u1 Z3 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z4695,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5632 u48 48),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2570,Z6761,Z2570,Z2570⟩⟩,⟨⟨Z163,Z3780,(R Z7596 u28 28),Z163⟩,⟨(R u84 Z1007 84),Z4873,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1839 u52 52),(R (R Z5821 u45 45) u48 48),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2807 126),(R Z6842 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4035,(R Z7765 u28 28),(R u71 Z363 71)⟩,⟨Z1191,(R Z5292 u48 48),Z1191,Z1191⟩,⟨(R u102 Z2072 102),Z6138,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2953 121),(R Z6998 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z551,Z4459,Z551,Z551⟩,⟨Z1379,(R Z5435 u45 45),Z1379,Z1379⟩,⟨Z2262,(R Z6542 u28 28),Z2262,Z2262⟩,⟨Z3326,(R (R Z7192 u28 28) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3610,(R Z7464 u80 80),(R u65 Z21 65)⟩,⟨Z864,Z4775,Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5674 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R Z6784 u80 80),Z2629,Z2629⟩⟩,⟨⟨(R Z268 u14 14),Z3827,(R Z7644 u28 28),(R Z268 u14 14)⟩,⟨(R u93 Z1058 93),Z4895,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1951 102),(R Z5844 u48 48),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2836 63),Z6860,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4246,Z7809,(R u65 Z418 65)⟩,⟨Z1222,Z5323,Z1222,Z1222⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6250,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7048,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z588,(R Z4506 u100 100),Z588,Z588⟩,⟨(R u84 Z1428 84),(R Z5474 u48 48),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6638,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3375,Z7233,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,Z7521,(R u1 Z37 1)⟩,⟨Z899,Z4796,Z899,Z899⟩,⟨(R u102 Z1757 102),(R Z5693 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2693 116),Z6802,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3864,Z7709,(R u7 Z312 7)⟩,⟨Z1105,Z5216,Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5970 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2875 u127 127),Z6884,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u78 Z477 78),Z4306,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5359 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7099,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4631 u45 45),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1487 93),(R Z5492 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2451 u127 127),(R Z6721 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3433,Z7269,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,Z7553,(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z4833,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1808,(R Z5796 u48 48),Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),Z6822,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z3951,(R Z7743 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5253 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6050,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2916 116),(R Z6938 u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z522,Z4363,Z522,Z522⟩,⟨Z1341,(R Z5397 u48 48),Z1341,Z1341⟩,⟨Z2236,(R Z6454 u28 28),Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7149,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4659 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),(R Z5594 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2516 57),Z6741,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,Z7384,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R (R Z7445 u28 28) u80 80),(R u1 Z7 1)⟩,⟨(R u1 Z821 1),Z4703,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5638,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6766,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z184 84),Z3787,Z7609,(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4879 u45 45),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,(R Z5826 u45 45),Z1871,Z1871⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6847 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4190,Z7776,(R u71 Z370 71)⟩,⟨Z1202,Z5299,Z1202,Z1202⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6158,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2961 121),Z7013,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,(R Z4478 u100 100),Z559,Z559⟩,⟨Z1389,Z5439,Z1389,Z1389⟩,⟨Z2287,(R Z6558 u28 28),Z2287,Z2287⟩,⟨Z3335,(R Z7197 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7470 u80 80),(R u65 Z25 65)⟩,⟨Z882,Z4779,Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5678 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z6788 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),Z3832,Z7663,(R u102 Z286 102)⟩,⟨Z1072,Z4901,Z1072,Z1072⟩,⟨(R u102 Z1960 102),Z5853,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2840 63),Z6865,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4278,Z7823,(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5343,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u42 Z2151 42),(R Z6306 u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3033 57),(R Z7071 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z596,Z4598,Z596,Z596⟩,⟨Z1432,Z5478,Z1432,Z1432⟩,⟨(R u63 Z2420 63),Z6658,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R Z7526 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R Z4805 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1768,(R Z5698 u100 100),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6807,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,Z7714,(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5220,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z5986,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6894,Z2888,Z2888⟩⟩,⟨⟨(R Z490 u106 106),(R Z4322 u100 100),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5383 u48 48),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2219,Z6390,Z2219,Z2219⟩,⟨Z3107,Z7120,Z3107,Z3107⟩⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z4639 u45 45),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5497,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2486,Z6727,Z2486,Z2486⟩,⟨Z3445,Z7274,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,Z7563,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z4840 u100 100),Z943,Z943⟩,⟨(R Z1816 u100 100),Z5802,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2755,(R Z6829 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z334,Z3967,(R Z7748 u28 28),Z334⟩,⟨(R u71 Z1161 71),(R Z5277 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨Z2924,(R Z6942 u80 80),Z2924,Z2924⟩⟩,⟨⟨Z529,Z4434,Z529,Z529⟩,⟨(R Z1362 u28 28),Z5403,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2240,Z6482,Z2240,Z2240⟩,⟨(R u126 Z3302 126),Z7155,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4666 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R Z5618 u48 48),Z1585,Z1585⟩,⟨(R u57 Z2525 57),Z6745,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3506,(R (R Z7401 u28 28) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R (R Z7449 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4714,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1668 1),Z5643,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2590 116),Z6771,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,Z7614,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4885 u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1899 102),(R Z5832 u45 45),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2826,Z6851,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4218,Z7783,(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5307,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2099 57),Z6190,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7031,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4485 u48 48) u100 100),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1393,(R (R Z5446 u45 45) u100 100),Z1393,Z1393⟩,⟨(R (R Z2292 u100 100) u106 106),Z6582,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3351,Z7208,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7479 u80 80),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z4786,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u42 Z1714 42),(R (R Z5683 u45 45) u100 100),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 Z2644 116),Z6793,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3840,(R Z7689 u28 28),(R u78 Z290 78)⟩,⟨Z1082,Z5202,Z1082,Z1082⟩,⟨(R u102 Z1969 102),Z5858,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2852,Z6870,Z2852,Z2852⟩⟩,⟨⟨Z440,Z4290,Z7837,Z440⟩,⟨(R u57 Z1239 57),Z5348,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R Z6330 u80 80),Z2194,Z2194⟩,⟨(R u121 Z3048 121),(R Z7077 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4603,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1436,(R Z5483 u45 45),Z1436,Z1436⟩,⟨Z2431,Z6690,Z2431,Z2431⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7539,(R u1 Z45 1)⟩,⟨Z908,Z4809,Z908,Z908⟩,⟨Z1779,(R Z5703 u100 100),Z1779,Z1779⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6811,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3884,Z7727,(R u71 Z321 71)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6002,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6910,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z499,(R Z4342 u48 48),Z499,Z499⟩,⟨(R (R Z1312 u28 28) u58 58),Z5387,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2223,Z6414,Z2223,Z2223⟩,⟨(R u116 Z3117 116),Z7124,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z705,(R Z4644 u45 45),Z705,Z705⟩,⟨Z1558,Z5503,Z1558,Z1558⟩,⟨(R (R Z2502 u80 80) u110 110),Z6732,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3471,Z7284,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,Z7585,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R Z4844 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨Z2764,Z6833,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),(R Z4002 u100 100),(R Z7753 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5282,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u38 38),Z6090,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2941 57),Z6965,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z541,(R Z4442 u48 48),Z541,Z541⟩,⟨(R Z1366 u28 28),Z5408,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u42 Z2245 42),Z6506,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u126 Z3306 126),Z7163,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4678,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5622,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R Z7412 u80 80),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R Z7456 u80 80),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4768,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),Z5648,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,(R Z6779 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,Z7623,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u29 29),Z4890,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1905 102),(R Z5839 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2830 63),Z6856,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4230,Z7799,(R u1 Z401 1)⟩,⟨Z1217,Z5318,Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z6214,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7042,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z576,(R Z4495 u100 100),Z576,Z576⟩,⟨Z1424,(R Z5450 u100 100),Z1424,Z1424⟩,⟨Z2334,Z6618,Z2334,Z2334⟩,⟨Z3357,Z7219,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z4792 u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1728,(R (R Z5688 u48 48) u100 100),Z1728,Z1728⟩,⟨(R u116 Z2648 116),Z6797,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3860,(R Z7696 u28 28),(R u7 Z303 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5210 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5869,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2864,Z6875,Z2864,Z2864⟩⟩,⟨⟨(R u42 Z460 42),Z4299,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 Z1265 121),(R (R Z5355 u45 45) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,⟨(R Z3069 u127 127),Z7088,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4625 u45 45),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1440 84),(R Z5488 u48 48),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2440,Z6714,Z2440,Z2440⟩,⟨Z3425,(R Z7256 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,Z7546,(R u65 Z65 65)⟩,⟨Z917,Z4829,Z917,Z917⟩,⟨Z1790,(R Z5791 u45 45),Z1790,Z1790⟩,⟨Z2735,Z6815,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z3923,(R Z7736 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5249 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6018,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2911 116),(R Z6932 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z514,Z4353,Z514,Z514⟩,⟨(R Z1336 u94 94),(R Z5392 u45 45),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2228,Z6430,Z2228,Z2228⟩,⟨(R u126 Z3204 126),Z7140,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4654 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1563 63),(R (R Z5590 u45 45) u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,⟨Z3489,(R Z7322 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7591 u28 28),Z141⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4868 u45 45),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1829,(R (R Z5817 u45 45) u48 48),Z1829,Z1829⟩,⟨(R Z2770 u125 125),Z6838,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4026,(R Z7759 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5287 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2059 102),Z6118,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6989,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z546,Z4451,Z546,Z546⟩,⟨Z1374,Z5413,Z1374,Z1374⟩,⟨Z2252,Z6522,Z2252,Z2252⟩,⟨Z3319,Z7175,Z3319,Z3319⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4683,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5627 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6756,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3530,(R Z7418 u80 80),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7439 u80 80),(R u1 Z4 1)⟩,⟨Z811,Z4697,Z811,Z811⟩,⟨(R Z1654 u94 94),(R Z5633 u48 48),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6763,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z164 u20 20),Z3782,Z7605,(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),Z4874,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1842 u52 52),(R Z5823 u45 45),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2809 126),(R Z6843 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4038,Z7769,(R u71 Z364 71)⟩,⟨Z1196,(R Z5293 u48 48),Z1196,Z1196⟩,⟨Z2076,Z6142,Z2076,Z2076⟩,⟨(R u121 Z2955 121),(R Z7000 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z553,Z4462,Z553,Z553⟩,⟨Z1381,(R Z5436 u48 48),Z1381,Z1381⟩,⟨Z2274,(R Z6546 u28 28),Z2274,Z2274⟩,⟨Z3327,(R Z7194 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3611,(R Z7465 u80 80),(R u65 Z22 65)⟩,⟨Z869,(R Z4776 u45 45),Z869,Z869⟩,⟨(R u65 Z1698 65),(R Z5675 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6785 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3828,(R Z7645 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R u93 Z1060 93),Z4896,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1953 102),(R Z5845 u48 48),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2837,Z6862,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),Z4247,Z7812,(R u65 Z421 65)⟩,⟨Z1223,Z5324,Z1223,Z1223⟩,⟨(R u42 Z2145 42),Z6262,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7049,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4507 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1429 84),Z5475,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6642,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R Z7522 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4797,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5694 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2694 116),Z6803,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3866,Z7711,(R u7 Z314 7)⟩,⟨Z1108,Z5217,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5974,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u127 127),(R Z6886 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u78 Z478 78),Z4307,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),(R Z5360 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z6378,Z2213,Z2213⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7100,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4635 u45 45),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2452 u127 127),Z6723,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3437,Z7271,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,Z7557,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z4834,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5797 u48 48),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2746,Z6823,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z331 71),Z3955,(R Z7744 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5254 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6058,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2920,(R Z6939 u80 80),Z2920,Z2920⟩⟩,⟨⟨Z523,(R Z4421 u100 100),Z523,Z523⟩,⟨Z1355,(R Z5399 u48 48),Z1355,Z1355⟩,⟨Z2237,Z6466,Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7152,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4661 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),(R Z5595 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2518 57),Z6742,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z7388,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R (R Z7446 u28 28) u80 80),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z4704,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6768,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z189 u100 100),Z3789,Z7611,(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4880 u45 45),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5828 u45 45),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u126 Z2816 126),Z6848,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4194,Z7777,(R Z386 u80 80)⟩,⟨(R Z1203 u20 20),Z5301,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6174 u80 80),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2962 121),Z7016,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z561,(R Z4479 u100 100),Z561,Z561⟩,⟨Z1390,Z5440,Z1390,Z1390⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6566 u28 28),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3337,(R Z7198 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7471 u80 80),(R u65 Z26 65)⟩,⟨Z884,Z4780,Z884,Z884⟩,⟨(R u65 Z1704 65),(R (R (R Z5680 u45 45) u48 48) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),(R Z6789 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u78 Z287 78),Z3833,Z7667,(R u78 Z287 78)⟩,⟨Z1076,(R Z5196 u100 100),Z1076,Z1076⟩,⟨(R u102 Z1962 102),Z5854,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2842 63),Z6866,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4283 u45 45),Z7827,(R u65 Z428 65)⟩,⟨Z1228,(R Z5344 u45 45),Z1228,Z1228⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6310 u28 28) u80 80),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u57 Z3034 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z597 u80 80),Z4599,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1433,Z5479,Z1433,Z1433⟩,⟨(R (R Z2423 u45 45) u48 48),Z6662,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3384,Z7244,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R Z7527 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R Z4806 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,(R Z5699 u100 100),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6808 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,Z7715,(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),(R Z5235 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6895,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z493,(R Z4324 u100 100),Z493,Z493⟩,⟨Z1288,Z5384,Z1288,Z1288⟩,⟨Z2220,Z6398,Z2220,Z2220⟩,⟨(R u116 Z3114 116),Z7121,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R Z4640 u45 45),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5499,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2488,Z6728,Z2488,Z2488⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z4841 u45 45) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1817,Z5803,Z1817,Z1817⟩,⟨Z2757,Z6830,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),Z3982,(R Z7749 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5279,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z6074,Z2036,Z2036⟩,⟨Z2928,Z6958,Z2928,Z2928⟩⟩,⟨⟨Z535,(R Z4437 u45 45),Z535,Z535⟩,⟨(R Z1363 u28 28),Z5404,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,(R Z6494 u28 28),Z2241,Z2241⟩,⟨(R u126 Z3303 126),Z7157,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4668 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1590 93),Z5619,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2535 121),Z6747,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7403 u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R (R Z7450 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4715,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5644,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6772,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,Z7615,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4886 u48 48),Z1023,Z1023⟩,⟨(R u102 Z1900 102),(R Z5833 u45 45),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2827 63),Z6852,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4221 u45 45),Z7787,(R u1 Z395 1)⟩,⟨Z1210,Z5308,Z1210,Z1210⟩,⟨(R u121 Z2121 121),(R Z6194 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7038 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4486 u48 48) u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1421,(R (R Z5447 u48 48) u100 100),Z1421,Z1421⟩,⟨(R Z2293 u100 100),Z6602,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3352,Z7210,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7480 u80 80),(R u65 Z30 65)⟩,⟨(R Z888 u20 20),(R Z4787 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1715,(R (R Z5684 u45 45) u100 100),Z1715,Z1715⟩,⟨(R u116 Z2645 116),Z6794,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3854,(R Z7690 u28 28),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1088,Z5204,Z1088,Z1088⟩,⟨(R (R u102 Z1971 102) u110 110),Z5860,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2854,Z6871,Z2854,Z2854⟩⟩,⟨⟨Z443,Z4295,Z7843,Z443⟩,⟨(R u57 Z1244 57),Z5349,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,(R Z6334 u80 80),Z2196,Z2196⟩,⟨(R u121 Z3058 121),(R Z7078 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),Z4610,(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨(R u84 Z1437 84),(R Z5484 u45 45),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2432,Z6698,Z2432,Z2432⟩,⟨Z3390,(R Z7252 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7541,(R u65 Z62 65)⟩,⟨Z909,Z4810,Z909,Z909⟩,⟨Z1782,(R Z5705 u100 100),Z1782,Z1782⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6812,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3885,Z7729,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5243,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6006,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6912,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,(R Z4343 u48 48),Z500,Z500⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5388,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,⟨Z3120,(R Z7132 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z707 7),(R Z4649 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,Z5504,Z1559,Z1559⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6733 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3472,Z7287,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R Z4845 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,Z5808,Z1823,Z1823⟩,⟨(R Z2766 u125 125),Z6834,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4014,(R Z7754 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5283,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6098,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z2945 57),Z6968,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z543,Z4447,Z543,Z543⟩,⟨Z1370,Z5409,Z1370,Z1370⟩,⟨(R u42 Z2246 42),Z6510,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3315 u127 127),Z7164,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z764,Z4679,Z764,Z764⟩,⟨Z1614,Z5623,Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6753,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R (R Z7413 u28 28) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7461 u80 80),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4769,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5650,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6780 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,Z7627,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1051 93),Z4891,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1911,(R Z5840 u48 48),Z1911,Z1911⟩,⟨Z2832,Z6857,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z402 1),Z4231,Z7802,(R u1 Z402 1)⟩,⟨(R u84 Z1219 84),(R Z5319 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z6218,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7043 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,(R Z4498 u100 100),Z581,Z581⟩,⟨(R u84 Z1425 84),(R Z5451 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,Z6626,Z2336,Z2336⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7494,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z4793,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u42 Z1732 42),(R (R Z5689 u48 48) u100 100),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u116 Z2649 116),Z6798,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,Z7705,(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5213,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5954,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R Z2872 u127 127),Z6877,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u78 Z467 78),Z4300,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5356 u48 48) u100 100),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2207,(R Z6362 u28 28),Z2207,Z2207⟩,⟨Z3071,Z7090,Z3071,Z3071⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4627 u45 45),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1443,(R Z5489 u48 48),Z1443,Z1443⟩,⟨(R Z2448 u127 127),(R Z6716 u80 80),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3427,Z7265,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,Z7547,(R u65 Z66 65)⟩,⟨Z928,(R Z4830 u45 45),Z928,Z928⟩,⟨Z1791,(R Z5792 u45 45),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z6817,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z3939,(R Z7737 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z5250 u45 45) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2912,(R Z6933 u80 80),Z2912,Z2912⟩⟩,⟨⟨Z515,Z4355,Z515,Z515⟩,⟨(R Z1337 u94 94),(R Z5393 u45 45),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7145,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4655 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1571 63),(R (R Z5591 u48 48) u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R Z7355 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z156,Z3775,(R Z7592 u28 28),Z156⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4869 u48 48),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,(R (R Z5818 u45 45) u48 48),Z1831,Z1831⟩,⟨(R u126 Z2800 126),(R Z6839 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4028,(R Z7760 u28 28),(R u7 Z343 7)⟩,⟨Z1182,(R Z5288 u45 45),Z1182,Z1182⟩,⟨Z2064,Z6126,Z2064,Z2064⟩,⟨(R u121 Z2949 121),(R Z6994 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z547,Z4453,Z547,Z547⟩,⟨Z1375,Z5415,Z1375,Z1375⟩,⟨(R u42 Z2256 42),Z6530,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3321,Z7182,Z3321,Z3321⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4686,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1637,(R Z5628 u45 45),Z1637,Z1637⟩,⟨(R u121 Z2551 121),Z6757,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R Z7419 u80 80),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R Z7440 u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4699,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5634 u48 48),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6764 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z166 u20 20),Z3783,Z7607,(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4876 u45 45) u48 48),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1843 u52 52),(R Z5824 u45 45),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6844 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4042,Z7771,(R u71 Z366 71)⟩,⟨Z1197,(R Z5294 u48 48),Z1197,Z1197⟩,⟨(R Z2081 u100 100),Z6150,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),Z7009,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,Z4463,Z555,Z555⟩,⟨Z1386,Z5437,Z1386,Z1386⟩,⟨Z2275,(R Z6550 u28 28),Z2275,Z2275⟩,⟨Z3328,(R Z7195 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7468 u80 80),(R u65 Z23 65)⟩,⟨Z873,(R Z4777 u48 48),Z873,Z873⟩,⟨(R u65 Z1700 65),(R Z5676 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,(R Z6786 u80 80),Z2633,Z2633⟩⟩,⟨⟨(R Z270 u38 38),Z3829,(R Z7647 u28 28),(R Z270 u38 38)⟩,⟨(R u93 Z1064 93),Z4898,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1954 102),(R Z5847 u48 48),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2838,Z6863,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),Z4263,Z7814,(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5325,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6294 u80 80),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7068 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4508 u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1430,Z5476,Z1430,Z1430⟩,⟨Z2401,Z6650,Z2401,Z2401⟩,⟨Z3378,Z7240,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R Z7523 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z4800,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R Z5695 u100 100),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6805,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3868,Z7712,(R u7 Z315 7)⟩,⟨Z1112,Z5218,Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z5978,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u127 127),Z6888,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z480,Z4317,Z480,Z480⟩,⟨(R u121 Z1277 121),(R Z5361 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6382,Z2216,Z2216⟩,⟨(R u116 Z3105 116),Z7102,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4637 u45 45),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5495,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z6724,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3441,Z7272,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,Z7558,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z4835,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1814 u100 100),(R Z5798 u48 48),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2748,Z6824,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),Z3959,(R Z7745 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5255 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2921 116),(R Z6940 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z525,(R Z4422 u100 100),Z525,Z525⟩,⟨Z1358,(R Z5400 u48 48),Z1358,Z1358⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7153,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4662 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),(R Z5596 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2521 57),Z6743,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R Z7398 u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R (R Z7447 u28 28) u80 80),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),Z4709,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),Z5640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2587 116),(R Z6769 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z194,Z3801,Z7612,Z194⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4881 u45 45),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1894 u38 38),(R Z5829 u45 45),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6849,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z387,Z4203,Z7778,Z387⟩,⟨(R Z1205 u20 20),Z5304,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6178,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2963 121),Z7018,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,(R (R Z4482 u45 45) u100 100),Z564,Z564⟩,⟨Z1391,Z5441,Z1391,Z1391⟩,⟨(R (R Z2290 u100 100) u106 106),Z6570,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3339,(R Z7201 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R Z7474 u80 80),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),Z4781,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,(R (R Z5681 u45 45) u100 100),Z1706,Z1706⟩,⟨(R u116 Z2640 116),(R Z6790 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3835,Z7669,(R u102 (R u78 Z288 78) 102)⟩,⟨Z1077,Z5199,Z1077,Z1077⟩,⟨(R u102 Z1963 102),Z5855,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2843 63),Z6868,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4284 u45 45),Z7829,(R u65 Z430 65)⟩,⟨Z1232,Z5346,Z1232,Z1232⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6318 u80 80),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7074 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z598 u80 80),Z4601,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1434 84),(R (R Z5481 u45 45) u48 48),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2428,Z6670,Z2428,Z2428⟩,⟨Z3385,(R Z7248 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R Z7530 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z4807,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1771,(R Z5700 u100 100),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6809,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3882,Z7719,(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z5238,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),Z5994,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6896,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z496,(R Z4338 u45 45),Z496,Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5385,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2221,Z6406,Z2221,Z2221⟩,⟨(R u116 Z3115 116),Z7122,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4642 u45 45),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5500,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2497,Z6730,Z2497,Z2497⟩,⟨Z3469,Z7278,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z4842 u48 48) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z5804,Z1819,Z1819⟩,⟨Z2758,Z6831,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z3988,(R Z7750 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5280,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2049,Z6082,Z2049,Z2049⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z538,(R Z4439 u45 45),Z538,Z538⟩,⟨(R Z1364 u28 28),Z5405,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨(R u126 Z3304 126),Z7158,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4673,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1591 93),Z5620,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2538 121),(R Z6749 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z7404 u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R (R Z7452 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4722,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),Z5645,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2598 116),Z6773,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,Z7617,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),(R Z4887 u48 48),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1902 102),(R Z5835 u45 45),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2828,Z6853,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z396 1),(R Z4223 u45 45),Z7797,(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),Z5310,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7039,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z574,(R Z4490 u100 100),Z574,Z574⟩,⟨(R u84 Z1422 84),(R Z5448 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6610,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3353,Z7211,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7483 u80 80),(R u65 Z31 65)⟩,⟨(R Z890 u20 20),Z4790,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u42 Z1720 42),(R (R Z5685 u45 45) u100 100),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 Z2646 116),Z6795,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3858,(R Z7692 u28 28),(R u102 Z292 102)⟩,⟨(R Z1097 u30 30),Z5205,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5864,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2855,Z6873,Z2855,Z2855⟩⟩,⟨⟨(R u42 Z450 42),Z4297,Z7845,(R u42 Z450 42)⟩,⟨(R u57 Z1250 57),Z5350,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,(R Z6338 u80 80),Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z7082,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4614,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1438 84),(R Z5485 u45 45),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2434,Z6706,Z2434,Z2434⟩,⟨Z3422,(R Z7253 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7543,(R u65 Z63 65)⟩,⟨Z910,Z4811,Z910,Z910⟩,⟨Z1787,(R (R Z5789 u45 45) u48 48),Z1787,Z1787⟩,⟨Z2719,Z6813,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R Z7733 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5244,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6010,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2909 116),Z6913,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z503,Z4350,Z503,Z503⟩,⟨Z1317,(R (R Z5390 u45 45) u48 48),Z1317,Z1317⟩,⟨Z2225,Z6422,Z2225,Z2225⟩,⟨(R u126 Z3200 126),(R Z7133 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4650 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1560 63),Z5506,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6734,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3475,(R Z7294 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4846 u100 100),Z958,Z958⟩,⟨Z1825,Z5809,Z1825,Z1825⟩,⟨(R Z2767 u125 125),Z6835,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4018 u45 45),(R Z7755 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z5285 u45 45) u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u48 48),Z6102,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2946 57),(R Z6972 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z544,Z4449,Z544,Z544⟩,⟨Z1372,Z5410,Z1372,Z1372⟩,⟨Z2250,Z6514,Z2250,Z2250⟩,⟨Z3317,Z7166,Z3317,Z3317⟩⟩,⟨⟨Z775,Z4681,Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5625 u45 45) u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6754 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R Z7415 u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7462 u80 80),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4771,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R (R Z5672 u45 45) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,(R Z6782 u80 80),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1054 93),Z4892,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1914,(R Z5841 u48 48),Z1914,Z1914⟩,⟨(R u63 Z2833 63),Z6858,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z404 1),Z4235,Z7804,(R u1 Z404 1)⟩,⟨(R u84 Z1220 84),(R Z5320 u48 48),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2131 u106 106),Z6222,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3021 57),Z7045,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z582,(R Z4502 u100 100),Z582,Z582⟩,⟨Z1426,(R Z5452 u100 100),Z1426,Z1426⟩,⟨(R (R Z2342 u110 110) u125 125),Z6630,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3372,Z7222,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7500,Z35⟩,⟨Z895,Z4794,Z895,Z895⟩,⟨(R Z1735 u38 38),(R (R Z5690 u48 48) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2651,Z6799,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z3862,Z7707,(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5214 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R Z2873 u127 127),Z6878,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z469,Z4301,Z469,Z469⟩,⟨(R u121 Z1270 121),(R Z5357 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,Z6366,Z2209,Z2209⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7096,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4628 u45 45),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1484 93),(R Z5490 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2449,Z6718,Z2449,Z2449⟩,⟨Z3428,Z7267,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7548,(R u65 Z67 65)⟩,⟨Z932,(R Z4831 u48 48),Z932,Z932⟩,⟨Z1802,(R Z5793 u45 45),Z1802,Z1802⟩,⟨(R (R Z2741 u54 54) u61 61),Z6818,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3943 u45 45),(R Z7738 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5251 u48 48) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z6042 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2913,(R Z6935 u80 80),Z2913,Z2913⟩⟩,⟨⟨Z518,Z4359,Z518,Z518⟩,⟨(R Z1339 u94 94),(R Z5394 u45 45),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2233,Z6438,Z2233,Z2233⟩,⟨(R u63 Z3231 63),Z7147,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4657 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1572 63),(R Z5592 u100 100),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2512 57),Z6739,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,(R Z7357 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z159,Z3776,(R Z7593 u28 28),Z159⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4870,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1833,(R (R Z5819 u45 45) u48 48),Z1833,Z1833⟩,⟨(R u126 Z2803 126),(R Z6840 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4030,(R Z7762 u28 28),(R u7 Z344 7)⟩,⟨Z1184,(R Z5289 u45 45),Z1184,Z1184⟩,⟨(R u102 Z2070 102),(R Z6130 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z548,Z4455,Z548,Z548⟩,⟨Z1377,(R Z5431 u100 100),Z1377,Z1377⟩,⟨(R u42 Z2257 42),(R Z6534 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3323,Z7183,Z3323,Z3323⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4687,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1639,(R Z5629 u45 45),Z1639,Z1639⟩,⟨Z2556,Z6759,Z2556,Z2556⟩,⟨Z3534,(R Z7427 u80 80),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R (R Z7444 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5636 u48 48),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6765,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u84 Z181 84),Z3784,Z7608,(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4877 u45 45),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1844 u52 52),(R Z5825 u45 45),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2813 126),(R Z6845 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4043,Z7772,(R u71 Z367 71)⟩,⟨Z1198,(R Z5296 u48 48),Z1198,Z1198⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z7012,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R Z4477 u100 100),Z557,Z557⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨Z2278,(R Z6554 u28 28),Z2278,Z2278⟩,⟨Z3333,(R Z7196 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7469 u80 80),(R u65 Z24 65)⟩,⟨Z881,Z4778,Z881,Z881⟩,⟨(R u65 Z1701 65),(R Z5677 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),(R Z6787 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3830,Z7660,(R (R Z271 u14 14) u38 38)⟩,⟨(R u93 Z1067 93),Z4899,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1957 102),(R Z5848 u48 48),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2839 63),Z6864,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u100 100),Z7819,(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R Z5340 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6298 u80 80),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z3032 57),(R Z7069 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4594 u48 48),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u84 Z1431 84),Z5477,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 Z2418 63),Z6654,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3380,Z7241,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R Z7524 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z4801 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1767,(R Z5696 u100 100),Z1767,Z1767⟩,⟨(R u116 Z2697 116),Z6806,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3875,Z7713,(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z5219,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5982,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6890,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z483 78),Z4319,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5382 u45 45),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2217,Z6386,Z2217,Z2217⟩,⟨(R u116 Z3106 116),Z7106,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4638 u45 45),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5496,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2485,Z6725,Z2485,Z2485⟩,⟨Z3443,Z7273,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7561,Z88⟩,⟨(R Z942 u20 20),Z4836,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1815 u100 100),(R Z5800 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2749,Z6826,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z333 71),Z3963,(R Z7747 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5256 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z6066,Z2024,Z2024⟩,⟨(R u116 Z2923 116),(R Z6941 u80 80),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z526,(R Z4423 u100 100),Z526,Z526⟩,⟨Z1361,(R Z5401 u48 48),Z1361,Z1361⟩,⟨Z2239,Z6478,Z2239,Z2239⟩,⟨(R u126 Z3301 126),Z7154,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4665 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,(R Z5617 u45 45),Z1584,Z1584⟩,⟨(R u57 Z2524 57),Z6744,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3505,(R Z7400 u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R (R Z7448 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z4711,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),Z5641,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),Z6770,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,Z7613,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4883 u48 48),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z1898 102),(R Z5830 u45 45),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2825,Z6850,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4206 u100 100),Z7779,(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5305,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2097 57),Z6182,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7023,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4483 u45 45) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1392,(R Z5445 u100 100),Z1392,Z1392⟩,⟨(R Z2291 u106 106),Z6574,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3341,Z7207,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7475 u80 80),(R u65 Z28 65)⟩,⟨(R Z886 u20 20),Z4782,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1712,(R (R Z5682 u45 45) u100 100),Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z6792 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3837,Z7674,(R u102 Z289 102)⟩,⟨Z1079,(R Z5200 u45 45),Z1079,Z1079⟩,⟨(R u102 Z1966 102),Z5857,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2848,Z6869,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),(R Z4286 u48 48),Z7834,(R u65 Z431 65)⟩,⟨Z1235,Z5347,Z1235,Z1235⟩,⟨Z2189,(R Z6322 u80 80),Z2189,Z2189⟩,⟨(R u121 Z3047 121),(R Z7075 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,Z4602,Z599,Z599⟩,⟨(R u84 Z1435 84),(R Z5482 u45 45),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,Z6674,Z2429,Z2429⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7534,(R u1 Z44 1)⟩,⟨Z907,Z4808,Z907,Z907⟩,⟨Z1773,(R Z5702 u100 100),Z1773,Z1773⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6810,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3883,Z7723,(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),(R Z5239 u45 45),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),Z5998,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6909,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z497,(R Z4341 u48 48),Z497,Z497⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5386,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2222,(R Z6410 u28 28),Z2222,Z2222⟩,⟨Z3116,Z7123,Z3116,Z3116⟩⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R Z4643 u45 45),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R Z2501 u110 110),Z6731,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3470,Z7283,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z4843 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,Z5805,Z1820,Z1820⟩,⟨Z2761,Z6832,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z3998,(R Z7751 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5281,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6086,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z2940 57),Z6964,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z540,(R Z4440 u45 45),Z540,Z540⟩,⟨(R Z1365 u28 28),Z5406,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u42 Z2244 42),Z6502,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u126 Z3305 126),Z7159,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4675,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),Z5621,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z7406 u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R Z7454 u80 80),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),Z5647,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2602 116),Z6774,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,Z7622,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z4889,Z1046,Z1046⟩,⟨(R u102 Z1903 102),(R Z5838 u48 48),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2829,Z6855,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),(R Z4226 u48 48),Z7798,(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5315 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7040,Z3018,Z3018⟩⟩,⟨⟨Z575,(R Z4494 u100 100),Z575,Z575⟩,⟨Z1423,(R Z5449 u100 100),Z1423,Z1423⟩,⟨Z2332,Z6614,Z2332,Z2332⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7485 u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R Z4791 u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u42 Z1726 42),(R (R Z5687 u48 48) u100 100),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 Z2647 116),(R Z6796 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3859,(R Z7693 u28 28),(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5209,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5866,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2863,Z6874,Z2863,Z2863⟩⟩,⟨⟨(R u42 Z456 42),Z4298,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1251 57),(R Z5354 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,⟨(R u121 Z3060 121),Z7084,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z4622 u45 45) u48 48),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1439,(R Z5486 u45 45),Z1439,Z1439⟩,⟨Z2438,Z6713,Z2438,Z2438⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,Z7545,(R u65 Z64 65)⟩,⟨Z915,(R Z4826 u100 100),Z915,Z915⟩,⟨Z1788,(R Z5790 u45 45),Z1788,Z1788⟩,⟨Z2732,Z6814,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z325 71),Z3895,(R Z7734 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5245,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z6014,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2910 116),Z6920,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨Z1328,(R Z5391 u45 45),Z1328,Z1328⟩,⟨Z2226,Z6426,Z2226,Z2226⟩,⟨(R u126 Z3201 126),(R Z7136 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4652 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1562 63),(R Z5589 u100 100),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6735,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3488,(R (R Z7297 u28 28) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z4847 u100 100),Z969,Z969⟩,⟨Z1827,Z5811,Z1827,Z1827⟩,⟨(R Z2769 u125 125),Z6836,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4022 u48 48),(R Z7758 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5286 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2058 102),Z6114,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2947 57),(R Z6982 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨Z1373,Z5412,Z1373,Z1373⟩,⟨Z2251,Z6518,Z2251,Z2251⟩,⟨Z3318,Z7167,Z3318,Z3318⟩⟩,⟨⟨(R Z779 u14 14),Z4682,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5626 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6755,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R Z7416 u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R Z7463 u80 80),(R u65 Z20 65)⟩,⟨Z859,(R Z4772 u100 100),Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R Z5673 u48 48) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,(R (R Z6783 u28 28) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3826,Z7640,Z247⟩,⟨Z1056,Z4894,Z1056,Z1056⟩,⟨Z1923,(R Z5843 u48 48),Z1923,Z1923⟩,⟨(R u63 Z2834 63),Z6859,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4239,Z7808,(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z5321,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6242,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z3022 57),Z7046,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,(R Z4504 u100 100),Z587,Z587⟩,⟨Z1427,(R Z5473 u45 45),Z1427,Z1427⟩,⟨(R (R Z2344 u110 110) u125 125),Z6634,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7505,(R u1 Z36 1)⟩,⟨Z897,Z4795,Z897,Z897⟩,⟨(R u102 Z1744 102),(R (R Z5691 u48 48) u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2665,Z6801,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z3863,Z7708,(R u7 Z306 7)⟩,⟨Z1103,(R Z5215 u48 48),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5962,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2874,Z6880,Z2874,Z2874⟩⟩,⟨⟨(R u78 Z472 78),Z4303,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),(R Z5358 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6370,Z2210,Z2210⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4630 u45 45),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1485 93),(R Z5491 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2450 u127 127),Z6720,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3430,Z7268,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,Z7549,(R u65 Z68 65)⟩,⟨Z935,Z4832,Z935,Z935⟩,⟨Z1805,(R Z5794 u45 45),Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z6821,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3947 u48 48),(R Z7741 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5252 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2914,(R (R Z6936 u28 28) u80 80),Z2914,Z2914⟩⟩,⟨⟨Z519,Z4360,Z519,Z519⟩,⟨(R Z1340 u94 94),(R Z5395 u45 45),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2234,Z6446,Z2234,Z2234⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7148,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4658 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),(R Z5593 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2515 57),Z6740,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,Z7377,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3778,(R Z7594 u28 28),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4872,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1836,(R (R Z5820 u45 45) u48 48),Z1836,Z1836⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6841 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4033,(R Z7763 u28 28),(R u71 Z361 71)⟩,⟨Z1186,(R Z5290 u45 45),Z1186,Z1186⟩,⟨(R u102 Z2071 102),Z6134,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z550,Z4458,Z550,Z550⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨(R u42 Z2258 42),(R Z6538 u28 28),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3325,(R Z7189 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z783 u48 48),Z4688,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1641,(R Z5630 u45 45),Z1641,Z1641⟩,⟨Z2560,Z6760,Z2560,Z2560⟩,⟨Z3545,(R Z7436 u80 80),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41041 ok41041)
