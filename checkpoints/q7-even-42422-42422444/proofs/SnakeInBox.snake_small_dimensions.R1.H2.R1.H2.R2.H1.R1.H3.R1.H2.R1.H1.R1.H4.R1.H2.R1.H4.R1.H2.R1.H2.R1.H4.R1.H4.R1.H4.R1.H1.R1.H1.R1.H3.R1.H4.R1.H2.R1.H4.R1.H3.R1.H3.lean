import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s21799 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035953265466703896) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 134702523793446) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061472918) (lf 8191327237512327004198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260711)) (node (node (lf 1155211) (lf 1035947773143072820) (lf 1155211) (lf 1155211)) (node (lf 101717107859607) (lf 6051207670890045292552) (lf 101717107859607) (lf 101717107859607)) (lf 61029808136231) (lf 3457381)) (node (node (lf 100065692762246) (lf 1026940574290968634) (lf 100065692762246) (lf 100065692762246)) (node (lf 6778593349) (lf 7305577262904345001996) (lf 6778593349) (lf 6778593349)) (lf 13503521126143398363182) (lf 136348502523928)) (node (node (lf 56628540137507) (lf 1080989269525135460) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449747535) (lf 7969732112650693017622) (lf 7449747535) (lf 7449747535)) (lf 206716307161176) (lf 125358956437604))) (node (node (node (lf 1597575) (lf 8633895976193365557292) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 134704134553680) (lf 1450033) (lf 1450033)) (node (lf 122060489244874) (lf 8781623053369664536624) (lf 122060489244874) (lf 122060489244874)) (lf 3424565)) (node (node (lf 81605370723245044590002182) (lf 8412553067204515938358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414164371814629402) (lf 7969732104954111623176) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 135805726941383) (lf 3441009)) (node (node (lf 14698373275) (lf 119861129429056) (lf 14698373275) (lf 14698373275)) (node (lf 127008023044291) (lf 891813890684928012) (lf 127008023044291) (lf 127008023044291)) (lf 202317723713616) (lf 119858847449099)) (node (node (lf 1368201) (lf 1103463281693196296) (lf 1368201) (lf 1368201)) (node (lf 16040845519) (lf 7305793441184017317910) (lf 16040845519) (lf 16040845519)) (lf 15973728446) (lf 1080992560946429963))) (node (node (node (lf 2483200005) (lf 8634040091381441675308) (lf 2483200005) (lf 2483200005)) (node (lf 3959840787) (lf 1103500669920936016) (lf 3959840787) (lf 3959840787)) (node (lf 14967070927) (lf 7969885260326791331908) (lf 14967070927) (lf 14967070927)) (lf 3195205)) (node (node (lf 1812127763) (lf 981902378725457974) (lf 1812127763) (lf 1812127763)) (node (lf 12685058221) (lf 891813890416492552) (lf 12685058221) (lf 12685058221)) (lf 1630363545428901930) (lf 3187075)) (node (node (lf 6375858207) (lf 1080990361923141696) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 8781325800401094754324) (lf 48933703852041) (lf 48933703852041)) (lf 1666396739890462770) (lf 102263910105146)) (node (node (lf 129205167038635) (lf 1103464381473275916) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569923) (lf 828753601907441700) (lf 14698569923) (lf 14698569923)) (lf 3326217) (lf 119858981683224))) (node (node (node (lf 1237127) (lf 8412553066105004310580) (lf 1237127) (lf 1237127)) (node (lf 101716973625493) (lf 8190984947447971807240) (lf 101716973625493) (lf 101716973625493)) (lf 15772475619) (lf 3375445)) (node (node (lf 3556974613) (lf 9150620988537844842550) (lf 3556974613) (lf 3556974613)) (node (lf 1597507) (lf 8191246156226359771144) (lf 1597507) (lf 1597507)) (lf 15906726061) (lf 100064618266648)) (node (node (lf 29140078338083) (lf 1053968763756265544) (lf 29140078338083) (lf 29140078338083)) (node (lf 15906463941) (lf 7674728321559367811092) (lf 15906463941) (lf 15906463941)) (lf 8121147495) (lf 14630838344)) (node (node (lf 97318390292645) (lf 1103478675795738646) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 882806693175001126) (lf 52232641372183) (lf 52232641372183)) (lf 3277079) (lf 136347495432216)))) (node (node (node (node (lf 286731) (lf 1080992560946429976) (lf 286731) (lf 286731)) (node (lf 7449468967) (lf 1103500667102363686) (lf 7449468967) (lf 7449468967)) (node (lf 8120901719) (lf 891813893100847152) (lf 8120901719) (lf 8120901719)) (lf 3195179)) (node (node (lf 1155085) (lf 8486529193584326639668) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 7231799291609604079624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13208400238163494748198) (lf 3408231)) (node (node (lf 13745439023113) (lf 8855464078357723643962) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543813) (lf 8191020978444014092300) (lf 15369543813) (lf 15369543813)) (lf 16175194343) (lf 963864887317676076)) (node (node (lf 10847144912192639614982) (lf 1117019166055792742) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989319) (lf 7969741119849947774998) (lf 6375989319) (lf 6375989319)) (lf 16711884985) (lf 131956026171504))) (node (node (node (lf 1335443) (lf 8633913990591875072044) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795126800) (lf 1103496270666399806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 972885284000301124) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1695879) (lf 119858981765174) (lf 1695879) (lf 1695879)) (node (lf 105016045559963) (lf 7674593206973476683784) (lf 105016045559963) (lf 105016045559963)) (lf 9076870067985174806694) (lf 3359091)) (node (node (lf 1269901) (lf 1080981565829988416) (lf 1269901) (lf 1269901)) (node (lf 1035945575395639430) (lf 7969876222341210996748) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194321) (lf 1053941277911760948)) (node (node (lf 1515685) (lf 1103475376321282056) (lf 1515685) (lf 1515685)) (node (lf 12396716465226540187664) (lf 7674737329858134196246) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227907) (lf 1026915279751708696))) (node (node (node (lf 11074084997) (lf 1053962171115716652) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 5534653800828964536328) (lf 12148170899) (lf 12148170899)) (node (lf 1827025) (lf 8191327254005001420868) (lf 1827025) (lf 1827025)) (lf 3260743)) (node (node (lf 10403094675) (lf 8855401025763917086774) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 999900281473581064) (lf 35738356244535) (lf 35738356244535)) (lf 130307900137643) (lf 9059893259)) (node (node (lf 3422855203) (lf 119861129429064) (lf 3422855203) (lf 3422855203)) (node (lf 1486230763019452426) (lf 828753600833699860) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007219) (lf 1035930175722176523)) (node (node (lf 8633859947400709554314) (lf 134702523580428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680005) (lf 972878685588357156) (lf 680005) (lf 680005)) (lf 3260685) (lf 102259413696536))) (node (node (node (lf 40133852274697) (lf 119858847547444) (lf 40133852274697) (lf 40133852274697)) (node (lf 9002857884217955877012) (lf 6124985639985762959368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15772442787) (lf 3539285)) (node (node (lf 98966046916740) (lf 119859250200634) (lf 98966046916740) (lf 98966046916740)) (node (lf 13356277955) (lf 8191291192222633558024) (lf 13356277955) (lf 13356277955)) (lf 1941733) (lf 4295163915)) (node (node (lf 10773348927599370608674) (lf 1117024657037197384) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14027366541) (lf 7969885233938512265236) (lf 14027366541) (lf 14027366541)) (lf 7986798647) (lf 126452897726536)) (node (node (lf 130303739125901) (lf 1103496267982045206) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511405016791359471638) (lf 972878685722574886) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162395) (lf 128649974579224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486313016404165951532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243183) (lf 1103489672657010736) (lf 12819243183) (lf 12819243183)) (node (lf 8120901705) (lf 7305793455477668479024) (lf 8120901705) (lf 8120901705)) (lf 3440941)) (node (node (lf 1206988890263601156) (lf 8855473082258443518004) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416639157) (lf 8191029983444245594120) (lf 12416639157) (lf 12416639157)) (lf 16577847527) (lf 3441003)) (node (node (lf 10330573011789929414664) (lf 9150620990736868098106) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 56630151028807) (lf 7969669056758351577100) (lf 56630151028807) (lf 56630151028807)) (lf 131407411994799) (lf 1026915282100977708)) (node (node (lf 15503581351) (lf 8634112179761805312100) (lf 15503581351) (lf 15503581351)) (node (lf 14027448519) (lf 7674638250666331865110) (lf 14027448519) (lf 14027448519)) (lf 1941693) (lf 136354072559627))) (node (node (node (lf 1089541) (lf 1053936877918748716) (lf 1089541) (lf 1089541)) (node (lf 16174686381) (lf 1103503967650562116) (lf 16174686381) (lf 16174686381)) (node (lf 14967070935) (lf 936859785516154954) (lf 14967070935) (lf 14967070935)) (lf 3522875)) (node (node (lf 3288473613) (lf 1080963973643763766) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844221098) (lf 7305676339897124077576) (lf 855787295844221098) (lf 855787295844221098)) (lf 1974501) (lf 3252619)) (node (node (lf 1548437) (lf 128657491050560) (lf 1548437) (lf 1548437)) (node (lf 48933166964805) (lf 8191246158425383026700) (lf 48933166964805) (lf 48933166964805)) (lf 16175177905) (lf 1080962875944468532)) (node (node (lf 1515657) (lf 1103489669972656136) (lf 1515657) (lf 1515657)) (node (lf 1974481) (lf 8191327228716233981974) (lf 1974481) (lf 1974481)) (lf 3482023) (lf 98960341893144))) (node (node (node (lf 13221666949) (lf 9150611975841031946284) (lf 13221666949) (lf 13221666949)) (node (lf 12550824099) (lf 6272523563778688778248) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 7969930297422576746566) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 14161207443) (lf 1080983769551077430) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 7305793433487435923464) (lf 12819325111) (lf 12819325111)) (lf 1071986469458690250) (lf 117656804573195)) (node (node (lf 11476967587) (lf 125358956118088) (lf 11476967587) (lf 11476967587)) (node (lf 15772278987) (lf 7969759133148945661972) (lf 15772278987) (lf 15772278987)) (lf 1859795) (lf 117656804573248)) (node (node (lf 1417261) (lf 1103472078591655956) (lf 1417261) (lf 1417261)) (node (lf 5973254165) (lf 7969876235535350530084) (lf 5973254165) (lf 5973254165)) (lf 3211535) (lf 1035930175722176536))) (node (node (node (lf 9740205143286557491204) (lf 1035926877187407924) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239992635415) (lf 7231790284410349322248) (lf 30239992635415) (lf 30239992635415)) (lf 195719848542244) (lf 3211615)) (node (node (lf 30238650343447) (lf 1026922976333332538) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624729795) (lf 5682263784414951669772) (lf 13624729795) (lf 13624729795)) (lf 62129856929895) (lf 125353386082328)) (node (node (lf 15369281699) (lf 1080983771698561110) (lf 15369281699) (lf 15369281699)) (node (lf 114362766885004) (lf 7969930269934786052116) (lf 114362766885004) (lf 114362766885004)) (lf 16712130743) (lf 136348770959432)) (node (node (lf 8707709976289488486540) (lf 134702523777060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441649815) (lf 7305793449980110340134) (lf 119311441649815) (lf 119311441649815)) (lf 3293467) (lf 1053959967663112216)))) (node (node (node (node (lf 1335429) (lf 7896026213243641315372) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 1103512762401538096) (lf 16040452267) (lf 16040452267)) (node (lf 16711885015) (lf 7969885249331675054128) (lf 16711885015) (lf 16711885015)) (lf 3211569)) (node (node (lf 647185) (lf 9150666023434607001652) (lf 647185) (lf 647185)) (node (lf 136351858475188) (lf 6272631650169745866760) (lf 136351858475188) (lf 136351858475188)) (lf 15503777959) (lf 3260783)) (node (node (lf 1270031589404983306) (lf 126450682888256) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 98530627489893313900199942) (lf 7674611223571009454092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911023) (lf 1116987274648551468)) (node (node (lf 1368229) (lf 9150639029324633423974) (lf 1368229) (lf 1368229)) (node (lf 14966972619) (lf 909828289865531414) (lf 14966972619) (lf 14966972619)) (lf 16040845503) (lf 1080989262411497483))) (node (node (node (lf 4630585349) (lf 1080958476085690412) (lf 4630585349) (lf 4630585349)) (node (lf 3959857203) (lf 1103500669249847366) (lf 3959857203) (lf 3959857203)) (node (lf 1827031) (lf 7305793463174249873470) (lf 1827031) (lf 1827031)) (lf 3440961)) (node (node (lf 5436219409) (lf 1035927976699035702) (lf 5436219409) (lf 5436219409)) (node (lf 855786745484361882) (lf 7305703361494888349704) (lf 855786745484361882) (lf 855786745484361882)) (lf 1925227) (lf 3449251)) (node (node (lf 4228112411) (lf 1053967664244621376) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 7305586274501646270484) (lf 48933166964745) (lf 48933166964745)) (lf 974899) (lf 1035927976698888203)) (node (node (lf 90068884478223274941366282) (lf 1103500665089097736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 7305793443383040573466) (lf 5839151171) (lf 5839151171)) (lf 3211529) (lf 1080962874132037656))) (node (node (node (lf 188423) (lf 981884786404933684) (lf 188423) (lf 188423)) (node (lf 169328347856916) (lf 7305541231908302716936) (lf 169328347856916) (lf 169328347856916)) (node (lf 7181459523) (lf 8191327257303536304202) (lf 7181459523) (lf 7181459523)) (lf 3342667)) (node (node (lf 1220629) (lf 8855464076158700388406) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 8191237149027105013768) (lf 175926223028272) (lf 175926223028272)) (lf 1071985919098699946) (lf 136348502523915)) (node (node (lf 12013887651) (lf 136354072559688) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 891813891221798932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2040053) (lf 126450682822667)) (node (node (lf 26941055082509) (lf 1103490770289606676) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 828755801064947750) (lf 52232775721031) (lf 52232775721031)) (lf 3326223) (lf 14630256664))) (node (node (node (lf 106507) (lf 8412679166894570913844) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 7969660047360073564168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369543845) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 1116994970222919738) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 6493920523659648335884) (lf 15235375299) (lf 15235375299)) (lf 61030076833839) (lf 126453166161944)) (node (node (lf 12148056197) (lf 8855464093750886432854) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 7305604289999667413014) (lf 1695823) (lf 1695823)) (lf 16577781975) (lf 1035945568885194763)) (node (node (lf 3288719403) (lf 1103500666968145956) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061571270) (lf 7674737338654227218470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227941) (lf 126458467762200))))) (node (node (node (node (node (lf 286725) (lf 1053967664244621336) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 1103489671985922086) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 891813892698193962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309863)) (node (node (lf 1269899) (lf 1053962171652587572) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 6124994647185017716744) (lf 135802102669463) (lf 135802102669463)) (lf 65427854647335) (lf 3506533)) (node (node (lf 117657878806662) (lf 1080983769819512890) (lf 117657878806662) (lf 117657878806662)) (node (lf 6778560517) (lf 7453151215494289850380) (lf 6778560517) (lf 6778560517)) (lf 13503516619794991923246) (lf 810742494416699403)) (node (node (lf 56628540203047) (lf 1117018066544164964) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 828753600967917590) (lf 5302214727) (lf 5302214727)) (lf 25233924214) (lf 126458468032614))) (node (node (node (lf 1204363) (lf 8855256905078282829868) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 134704671424600) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489244826) (lf 891817192172601406) (lf 122060489244826) (lf 122060489244826)) (lf 3473717)) (node (node (lf 1433739) (lf 8633913996089433210934) (lf 1433739) (lf 1433739)) (node (lf 1414164371814563866) (lf 828753600028393480) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 135805726941351) (lf 3457393)) (node (node (lf 120409073868947) (lf 1026938369496236096) (lf 120409073868947) (lf 120409073868947)) (node (lf 127008023109831) (lf 936849886958714892) (lf 127008023109831) (lf 127008023109831)) (lf 202317723713584) (lf 1026919677798285323)) (node (node (lf 12416589989) (lf 1103464381204840456) (lf 12416589989) (lf 12416589989)) (node (lf 1712209) (lf 7674728322658879438870) (lf 1712209) (lf 1712209)) (lf 3162371) (lf 94562832187416))) (node (node (node (lf 4630683653) (lf 9150548925446248644652) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 1103503968455868496) (lf 12282405043) (lf 12282405043)) (node (lf 14967038159) (lf 8191246189211708604484) (lf 14967038159) (lf 14967038159)) (lf 3162439)) (node (node (lf 3422740499) (lf 8412679167994082541622) (lf 3422740499) (lf 3422740499)) (node (lf 1548469) (lf 909828288926007304) (lf 1548469) (lf 1548469)) (lf 1630361895557480490) (lf 3219847)) (node (node (lf 1335331) (lf 1117019159478976576) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095364) (lf 7305649324896429572116) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2023669) (lf 119859250151435)) (node (node (lf 102816082649251) (lf 1103472078054785036) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569875) (lf 7305658340891777351716) (lf 14698569875) (lf 14698569875)) (lf 3178765) (lf 1026920777309929496))) (node (node (node (lf 1368199) (lf 8855274923874838855732) (lf 1368199) (lf 1368199)) (node (lf 103915996881045) (lf 5534689829625983565832) (lf 103915996881045) (lf 103915996881045)) (lf 15504007363) (lf 3391829)) (node (node (lf 3556941829) (lf 8855491097756464660534) (lf 3556941829) (lf 3556941829)) (node (lf 4765294659) (lf 8781541966586139164680) (lf 4765294659) (lf 4765294659)) (lf 16175177957) (lf 102263641554968)) (node (node (lf 29140078338053) (lf 1080990361923141704) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713357) (lf 7969876226739257507860) (lf 13624713357) (lf 13624713357)) (lf 8121147479) (lf 14630871112)) (node (node (lf 130304007577771) (lf 134702523662358) (lf 130304007577771) (lf 130304007577771)) (node (lf 65427317907479) (lf 891813892429758502) (lf 65427317907479) (lf 65427317907479)) (lf 3293463) (lf 117653516124184)))) (node (node (node (node (lf 548875) (lf 810742495758942252) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 1103512761730449446) (lf 7449600047) (lf 7449600047)) (node (lf 5973401625) (lf 936849889374634032) (lf 5973401625) (lf 5973401625)) (lf 3244331)) (node (node (lf 9887652990688889487364) (lf 8634103146174271488052) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076626847213796245654) (lf 7305586267904576503816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040911075) (lf 3424615)) (node (node (lf 48929945346069) (lf 9150611983537613340730) (lf 48929945346069) (lf 48929945346069)) (node (lf 125357547602052) (lf 8781316788803793485836) (lf 125357547602052) (lf 125357547602052)) (lf 16175194319) (lf 119858310512647)) (node (node (lf 10847144912193109417990) (lf 1080992568060018794) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731143) (lf 7305676347593705472022) (lf 7449731143) (lf 7449731143)) (lf 1121531563521802424) (lf 131956025982987))) (node (node (node (lf 1597587) (lf 94562832351276) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333678096) (lf 1103490773510832196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1576312102153994270) (lf 936857586492899398) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3391803)) (node (node (lf 1695919) (lf 1026920777310011446) (lf 1695919) (lf 1695919)) (node (lf 105015911276715) (lf 7969741112153366380552) (lf 105015911276715) (lf 105015911276715)) (lf 1892581) (lf 3391859)) (node (node (lf 1548443) (lf 1117010363385823296) (lf 1548443) (lf 1548443)) (node (lf 1035945575865442438) (lf 7453376395475658784780) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175194289) (lf 1053941278180196404)) (node (node (lf 1351817) (lf 1103478674856214536) (lf 1351817) (lf 1351817)) (node (lf 1513271052884099088) (lf 7969885235038023893014) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3318163) (lf 1035922479140667416))) (node (node (node (lf 13221568645) (lf 1080983768879988780) (lf 13221568645) (lf 13221568645)) (node (lf 12550856883) (lf 5682227753418909384712) (lf 12550856883) (lf 12550856883)) (node (lf 1777873) (lf 7674755370644922777670) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 12013707411) (lf 1026940574022533174) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211743) (lf 1071957875511640072) (lf 35738356211743) (lf 35738356211743)) (lf 131407411962059) (lf 94567060045835)) (node (node (lf 2886000675) (lf 1035945568885194824) (lf 2886000675) (lf 2886000675)) (node (lf 1486246156383641610) (lf 7305658332095684329492) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 2023651) (lf 1080966174210916410)) (node (node (lf 8633913991695816810634) (lf 1103490769752735756) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 679957) (lf 7305766427282834440228) (lf 679957) (lf 679957)) (lf 3293453) (lf 963872580610506776))) (node (node (node (lf 9739988966106397196292) (lf 1026919677798383668) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9002857885867424645268) (lf 6272559592575707807752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8634112179769926238370) (lf 3359063)) (node (node (lf 1237015) (lf 1035930175722225722) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 8191327221019652587528) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 9060286488)) (node (node (lf 10773348923200854310916) (lf 1026940576170016854) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906513037) (lf 8191246162823429537812) (lf 15906513037) (lf 15906513037)) (lf 7986667575) (lf 128651921014856)) (node (node (lf 6936768500368374268044) (lf 1103500666028621846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311441748119) (lf 999900283486847014) (lf 119311441748119) (lf 119311441748119)) (lf 3195163) (lf 131948912115736)))) (node (node (node (node (lf 1106053) (lf 8855247897879028072492) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 1103490772168654896) (lf 16040468655) (lf 16040468655)) (node (lf 5973286937) (lf 7674728336952530599984) (lf 5973286937) (lf 5973286937)) (lf 3457325)) (node (node (lf 11610988677) (lf 9150620987438333214772) (lf 11610988677) (lf 11610988677)) (node (lf 136901614297269) (lf 7305604282303086018568) (lf 136901614297269) (lf 136901614297269)) (lf 16040911047) (lf 3457387)) (node (node (lf 1261056275853246472) (lf 117653516124224) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 56630687899719) (lf 828753600296828940) (lf 56630687899719) (lf 56630687899719)) (lf 16040943823) (lf 1026915279751708683)) (node (node (lf 15503646887) (lf 9150621013826612281444) (lf 15503646887) (lf 15503646887)) (node (lf 14966989007) (lf 7969786155846221561878) (lf 14966989007) (lf 14966989007)) (lf 16376496316) (lf 136354072715384))) (node (node (node (lf 872488965) (lf 963864884029227052) (lf 872488965) (lf 872488965)) (node (lf 131953275027628) (lf 1103512763743715396) (lf 131953275027628) (lf 131953275027628)) (node (lf 14967070927) (lf 972891881070067792) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 5435957261) (lf 963870381587365942) (lf 5435957261) (lf 5435957261)) (node (lf 855787295844221082) (lf 7969759126551875895304) (lf 855787295844221082) (lf 855787295844221082)) (lf 2040037) (lf 3375481)) (node (node (lf 1548429) (lf 131956025983040) (lf 1548429) (lf 1548429)) (node (lf 40136939708425) (lf 8191327223218675843084) (lf 40136939708425) (lf 40136939708425)) (lf 16174948529) (lf 1116991672695062580)) (node (node (lf 828759099600830600) (lf 1103490769484300296) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728595) (lf 8781623039076013375510) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 98960878764056))) (node (node (node (lf 13221798021) (lf 9150620983040286703660) (lf 13221798021) (lf 13221798021)) (node (lf 12550824083) (lf 6493884492663606050824) (lf 12550824083) (lf 12550824083)) (node (lf 7181475939) (lf 8191291226307494019142) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 12013756563) (lf 1117012566570106934) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 7453367386077380771848) (lf 12819325103) (lf 12819325103)) (lf 1071986469458690218) (lf 125353386082315)) (node (node (lf 12013838499) (lf 126458467762248) (lf 12013838499) (lf 12013838499)) (node (lf 15772246211) (lf 7305703368091958116372) (lf 15772246211) (lf 15772246211)) (lf 1859763) (lf 14630838336)) (node (node (lf 26941055131685) (lf 1103473178103300116) (lf 26941055131685) (lf 26941055131685)) (node (lf 565269) (lf 7674737337554715590692) (lf 565269) (lf 565269)) (lf 3244303) (lf 1053944574500093976))) (node (node (node (lf 9740205143287027277830) (lf 1053941275965325364) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34638307581975) (lf 7305577260705321746440) (lf 34638307581975) (lf 34638307581975)) (lf 1603336999258325028) (lf 3277151)) (node (node (lf 47830836387863) (lf 1035930175722291258) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161600707) (lf 6051198665889813790732) (lf 14161600707) (lf 14161600707)) (lf 62129856929871) (lf 125351036649483)) (node (node (lf 12148121765) (lf 1117012568717590614) (lf 12148121765) (lf 12148121765)) (node (lf 129756332376204) (lf 8191291198819703324692) (lf 129756332376204) (lf 129756332376204)) (lf 2023655) (lf 119861129830486)) (node (node (lf 8707709974640019669132) (lf 1103489671851704356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976631495) (lf 7674728331454972461094) (lf 122609976631495) (lf 122609976631495)) (lf 3326235) (lf 1080981565829988376)))) (node (node (node (node (lf 1597573) (lf 981884785868062764) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 134702926594110) (lf 12819226791) (lf 12819226791)) (node (lf 16644776150) (lf 8191246178216592326704) (lf 16644776150) (lf 16644776150)) (lf 3309873)) (node (node (lf 385035) (lf 837769590544482358) (lf 385035) (lf 385035)) (node (lf 1531963) (lf 828752500516749320) (lf 1531963) (lf 1531963)) (lf 131407143526599) (lf 3285391)) (node (node (lf 10404224882845061103626) (lf 128649974579264) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 98531217785703672605851654) (lf 828759097855049740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8855513644349823500462) (lf 1116987274916986924)) (node (node (lf 12416589991) (lf 9150666050922397696102) (lf 12416589991) (lf 12416589991)) (node (lf 16040714443) (lf 936849887629803542) (lf 16040714443) (lf 16040714443)) (lf 16510730462) (lf 1053968763756265483))) (node (node (node (lf 1409392645) (lf 1116987273641525292) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 1103503967784779846) (lf 3959873587) (lf 3959873587)) (node (lf 1827023) (lf 7969885257028256448574) (lf 1827023) (lf 1827023)) (lf 3473729)) (node (node (lf 1204243) (lf 1053942375476953142) (lf 1204243) (lf 1204243)) (node (lf 12685107381) (lf 7674638242969750470664) (lf 12685107381) (lf 12685107381)) (lf 61030076604459) (lf 3473785)) (node (node (lf 6375596059) (lf 1080989262411497536) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 7453160227091591118868) (lf 48933703852101) (lf 48933703852101)) (lf 811091) (lf 1053942377423388726)) (node (node (lf 90068884532267569981440010) (lf 1103503963624030216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 7674728324857902694426) (lf 14698602707) (lf 14698602707)) (lf 3227913) (lf 100059853537304))) (node (node (node (lf 319495) (lf 8412535051706494795828) (lf 319495) (lf 319495)) (node (lf 1387137825643986964) (lf 7453115184498247565320) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15504023779) (lf 8191327260602071187536) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 29138736029715) (lf 9150611981338590085174) (lf 29138736029715) (lf 29138736029715)) (node (lf 21475369022) (lf 7453376393276635529224) (lf 21475369022) (lf 21475369022)) (lf 16175177963) (lf 94567060045848)) (node (node (lf 15235113123) (lf 1053967664244621384) (lf 15235113123) (lf 15235113123)) (node (lf 14027415749) (lf 936849887495585812) (lf 14027415749) (lf 14027415749)) (lf 2007269) (lf 131950455947328)) (node (node (lf 1351106279510458404) (lf 1103496267847827476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775720983) (lf 828759099599880230) (lf 52232775720983) (lf 52232775720983)) (lf 3162391) (lf 125351036977176))) (node (node (node (lf 221195) (lf 8634040095779488186420) (lf 221195) (lf 221195)) (node (lf 101717107957911) (lf 8191020976244990836744) (lf 101717107957911) (lf 101717107957911)) (lf 9003074083391570215076) (lf 3375461)) (node (node (lf 84023517546404981246148614) (lf 981902378993893434) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 828743704692031500) (lf 1613893) (lf 1613893)) (lf 13503521126143666995246) (lf 128651921014808)) (node (node (lf 15369412773) (lf 8634112172065223917654) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 6272631657866327261206) (lf 5436465227) (lf 5436465227)) (lf 16577781943) (lf 1080981567373705302)) (node (node (lf 3288719399) (lf 1103503965503078436) (lf 3288719399) (lf 3288719399)) (node (lf 8191327264458147414166) (lf 7969885243834116915238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407) (lf 128657491050520))))) (node (node (node (node (node (lf 548869) (lf 1080989262411497496) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 1103490771497566246) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 7969885246033140170794) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 1400971) (lf 1080983769416859700) (lf 1400971) (lf 1400971)) (node (lf 105015642742935) (lf 6493929528659879837704) (lf 105015642742935) (lf 105015642742935)) (lf 13208400242012121219142) (lf 3539301)) (node (node (lf 963870385950048390) (lf 1117012566838542394) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940559313576148996) (lf 7674512144379207122956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175194347) (lf 837764092583575563)) (node (node (lf 10846928735012479320070) (lf 1053968771272491110) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989323) (lf 7305658333195195957270) (lf 6375989323) (lf 6375989323)) (lf 206716307161176) (lf 126458467762187))) (node (node (node (lf 1335435) (lf 837764093523214380) (lf 1335435) (lf 1335435)) (node (lf 62126769446929) (lf 134706147819630) (lf 62126769446929) (lf 62126769446929)) (node (lf 122060489179290) (lf 891820490707484740) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 1695883) (lf 100060390490166) (lf 1695883) (lf 1695883)) (node (lf 1414162721943142426) (lf 7231871349203642138632) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407143297191) (lf 3482023)) (node (node (lf 981886983751221386) (lf 1035945568885194816) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 963883583311200390) (lf 972878683977744396) (lf 963883583311200390) (lf 963883583311200390)) (lf 202317723467824) (lf 1035926879402246196)) (node (node (lf 1450149) (lf 1103472077786349576) (lf 1450149) (lf 1450149)) (node (lf 62127843385361) (lf 7969876227838769135638) (lf 62127843385361) (lf 62127843385361)) (lf 3187075) (lf 963864884028997656))) (node (node (node (lf 9463472261) (lf 1026940573351444524) (lf 9463472261) (lf 9463472261)) (node (lf 12550840499) (lf 1103512765085892696) (lf 12550840499) (lf 12550840499)) (node (lf 14967054545) (lf 7969930296323065118788) (lf 14967054545) (lf 14967054545)) (lf 3211591)) (node (node (lf 5570224147) (lf 8486466144289054965814) (lf 5570224147) (lf 5570224147)) (node (lf 1548461) (lf 936849886690279432) (lf 1548461) (lf 1548461)) (lf 13355938164155175485482) (lf 3416479)) (node (node (lf 2617548835) (lf 1080992560946430016) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039078920) (lf 7674584206371291693076) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2007267) (lf 119859250815034)) (node (node (lf 129205167022243) (lf 1103473177566429196) (lf 129205167022243) (lf 129205167022243)) (node (lf 981902380672499858) (lf 7305676355290286866468) (lf 981902380672499858) (lf 981902380672499858)) (lf 3195149) (lf 1053942375476805656))) (node (node (node (lf 1630343) (lf 98960878862388) (lf 1630343) (lf 1630343)) (node (lf 9002857885867424759972) (lf 5682263782215928414216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15504007331) (lf 3473749)) (node (node (lf 12147925139) (lf 9150639002936354357302) (lf 12147925139) (lf 12147925139)) (node (lf 5033730115) (lf 7969903241739952013320) (lf 5033730115) (lf 5033730115)) (lf 1974509) (lf 102258473893899)) (node (node (lf 55528894341157) (lf 1080992560946430024) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906463885) (lf 7453376399873705295892) (lf 15906463885) (lf 15906463885)) (lf 8121147447) (lf 125353386082376)) (node (node (lf 103915460059301) (lf 1103489670912180246) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151174) (lf 909828290939273254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326231) (lf 14630322200)))) (node (node (node (node (lf 286739) (lf 7896017206044386557996) (lf 286739) (lf 286739)) (node (lf 11879702699) (lf 1103500667370799146) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 972878686393663536) (lf 66526426882121) (lf 66526426882121)) (lf 3309867)) (node (node (lf 1206973497100812292) (lf 8855464075059188760628) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651826838) (lf 7674521149379438624776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007367) (lf 3457383)) (node (node (lf 48929945346057) (lf 8634112156672061128762) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 7305586270103599759372) (lf 1630279) (lf 1630279)) (lf 16175194287) (lf 119858311258156)) (node (node (lf 88859811120685952352403462) (lf 1117021365079048298) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 7969759134248457289750) (lf 7449862223) (lf 7449862223)) (lf 2007277) (lf 131956026204272))) (node (node (node (lf 1597603) (lf 119858310676524) (lf 1597603) (lf 1597603)) (node (lf 11879702701) (lf 1103496271069052996) (lf 11879702701) (lf 11879702701)) (node (lf 192420910841886) (lf 972886383511928902) (lf 192420910841886) (lf 192420910841886)) (lf 3440955)) (node (node (lf 113261375733894) (lf 1035927976698970166) (lf 113261375733894) (lf 113261375733894)) (node (lf 105015911276699) (lf 828755799051681800) (lf 105015911276699) (lf 105015911276699)) (lf 1974503) (lf 3424627)) (node (node (lf 10403094669) (lf 125358956118080) (lf 10403094669) (lf 10403094669)) (node (lf 8486466157489704943750) (lf 7674737324360576057356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507191877809) (lf 1080962874132037639)) (node (node (lf 1515697) (lf 134702523547656) (lf 1515697) (lf 1515697)) (node (lf 1712335) (lf 7969903249436533407766) (lf 1712335) (lf 1712335)) (lf 3350935) (lf 1053936877918584856))) (node (node (node (lf 13221601413) (lf 1117012565899018284) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 6051162634893771505672) (lf 12282388643) (lf 12282388643)) (node (lf 14899937488) (lf 7969903275824812474438) (lf 14899937488) (lf 14899937488)) (lf 3342663)) (node (node (lf 10403111059) (lf 1035947773277290550) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148527) (lf 7305766411889671651336) (lf 34638576148527) (lf 34638576148527)) (lf 131407411962027) (lf 100064618266635)) (node (node (lf 3422871587) (lf 1053959967663112264) (lf 3422871587) (lf 3422871587)) (node (lf 12175328513094792527882) (lf 7674593213570546450452) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023635) (lf 1080966174479351866)) (node (node (lf 8633913990596238000266) (lf 1103496267310956556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 729157) (lf 7305793448880598712356) (lf 729157) (lf 729157)) (lf 3326221) (lf 119859250151448))) (node (node (node (lf 79791760533807327459983364) (lf 1053941275965259828) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499191) (lf 6493920521460625080328) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3408215)) (node (node (lf 30238247673875) (lf 1053944574500143162) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161584323) (lf 8781623031379431981064) (lf 14161584323) (lf 14161584323)) (lf 1941677) (lf 117656804573208)) (node (node (lf 10773348927598900822020) (lf 1035947775424774230) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906414733) (lf 7674755343157132083220) (lf 15906414733) (lf 15906414733)) (lf 2040055) (lf 131950455947336)) (node (node (lf 8707709976289488486564) (lf 1103473179177041956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610110881991) (lf 1071957877524906022) (lf 122610110881991) (lf 122610110881991)) (lf 3244315) (lf 136347495497752)))) (node (node (node (node (lf 1138821) (lf 819749694476828716) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 1103496269726875696) (lf 11745452199) (lf 11745452199)) (node (lf 8120901657) (lf 7969876242132420296752) (lf 8120901657) (lf 8120901657)) (lf 3522861)) (node (node (lf 1417357) (lf 8855491096656953032756) (lf 1417357) (lf 1417357)) (node (lf 16711622839) (lf 7969687068957837836296) (lf 16711622839) (lf 16711622839)) (lf 16040911015) (lf 3539307)) (node (node (lf 1269787) (lf 14630322240) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 7305658327697637818380) (lf 56630687883331) (lf 56630687883331)) (lf 16040943791) (lf 1035922479140667403)) (node (node (lf 8486322024707295297670) (lf 8855491123045232099428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 882806692101259286) (lf 16040730831) (lf 16040730831)) (lf 16577847519) (lf 1035953265466703883))) (node (node (node (lf 1409359877) (lf 119858310742060) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1103492972668338246) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 999913478834339920) (lf 1827035) (lf 1827035)) (lf 3375425)) (node (node (lf 3288473609) (lf 119858981830710) (lf 3288473609) (lf 3288473609)) (node (lf 855787295844155546) (lf 828759097586614280) (lf 855787295844155546) (lf 855787295844155546)) (lf 2040049) (lf 3408249)) (node (node (lf 103364428988556) (lf 136354072559680) (lf 103364428988556) (lf 103364428988556)) (node (lf 48933703852103) (lf 6272568606372032331796) (lf 48933703852103) (lf 48933703852103)) (lf 1085498367919390896) (lf 100064618414134)) (node (node (lf 1400875) (lf 1103492968507588616) (lf 1400875) (lf 1400875)) (node (lf 712787) (lf 828753601236353050) (lf 712787) (lf 712787)) (lf 3383707) (lf 963869282075574296))) (node (node (node (lf 1105927) (lf 9150638997438796218412) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 828739306377019400) (lf 1482805) (lf 1482805)) (node (lf 7181492323) (lf 8191327255104513048646) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 14161240211) (lf 8486529194683838267446) (lf 14161240211) (lf 14161240211)) (node (lf 12819292335) (lf 7674728314962298044424) (lf 12819292335) (lf 12819292335)) (lf 1071986469458493610) (lf 126452897726475)) (node (node (lf 15235063971) (lf 128657491050568) (lf 15235063971) (lf 15235063971)) (node (lf 15772377291) (lf 7674638249566820237332) (lf 15772377291) (lf 15772377291)) (lf 1728691) (lf 14630256651)) (node (node (lf 26941055131661) (lf 1103478675661520916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257321074708) (lf 7969930278730879074340) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3260687) (lf 4832362520))) (node (node (node (lf 9195012228) (lf 1080962874132201524) (lf 9195012228) (lf 9195012228)) (node (lf 11437512784544503578662) (lf 7453151213295266594824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 195719848296484) (lf 3318163)) (node (node (lf 47832447000599) (lf 1053944574500208698) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235342531) (lf 6124985642184786214924) (lf 15235342531) (lf 15235342531)) (lf 62129856897071) (lf 125353654517784)) (node (node (lf 11611185285) (lf 8486529212276024311894) (lf 11611185285) (lf 11611185285)) (node (lf 129755929673868) (lf 8191327227616722354196) (lf 129755929673868) (lf 129755929673868)) (lf 2023639) (lf 119861129863254)) (node (node (lf 8707709976289488437388) (lf 1103490771363348516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211661586583) (lf 7969876236634862157862) (lf 118211661586583) (lf 118211661586583)) (lf 3178789) (lf 1117010363385823256)))) (node (node (node (node (lf 1204359) (lf 8412535047308448284716) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 134703329247300) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 7969930285327948841008) (lf 122610245066955) (lf 122610245066955)) (lf 3375413)) (node (node (lf 385031) (lf 837769591081353270) (lf 385031) (lf 385031)) (node (lf 34638576050203) (lf 7231862342004387381256) (lf 34638576050203) (lf 34638576050203)) (lf 131407143526567) (lf 3309935)) (node (node (lf 12550627475) (lf 131948912115776) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 7305703363693911605260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1974385) (lf 98965106786356)) (node (node (lf 1450151) (lf 9150666053121420951658) (lf 1450151) (lf 1450151)) (node (lf 14966972615) (lf 972878684648833046) (lf 14966972615) (lf 14966972615)) (lf 16510730430) (lf 1080990361923141643))) (node (node (node (lf 2483134469) (lf 981902378054369324) (lf 2483134469) (lf 2483134469)) (node (lf 3691405347) (lf 1103496271471706186) (lf 3691405347) (lf 3691405347)) (node (lf 122610245099727) (lf 7969930293024530235454) (lf 122610245099727) (lf 122610245099727)) (lf 3522881)) (node (node (lf 1543675923) (lf 1080963973643829302) (lf 1543675923) (lf 1543675923)) (node (lf 12685107373) (lf 7969786148149640167432) (lf 12685107373) (lf 12685107373)) (lf 1630363545429098570) (lf 3506553)) (node (node (lf 4228112407) (lf 1117018059967332416) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 7674521155976508391444) (lf 44535120437257) (lf 44535120437257)) (lf 811059) (lf 1053942377691824182)) (node (node (lf 129204361732267) (lf 1103512759717183496) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134467) (lf 7969885237237047148570) (lf 14430134467) (lf 14430134467)) (lf 3260681) (lf 100060390408216))) (node (node (node (lf 581639) (lf 8855256909476329340980) (lf 581639) (lf 581639)) (node (lf 169328347742228) (lf 7674476113383164837896) (lf 169328347742228) (lf 169328347742228)) (node (lf 15772459235) (lf 8781623070961850581072) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 1677893651) (lf 8634112154473037873206) (lf 1677893651) (lf 1677893651)) (node (lf 175926223028272) (lf 7674737322161552801800) (lf 175926223028272) (lf 175926223028272)) (lf 15906726117) (lf 94560952975371)) (node (node (lf 8338730055520019054755) (lf 1080989262411497544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906513099) (lf 972878684514615316) (lf 15906513099) (lf 15906513099)) (lf 2007221) (lf 131950724382784)) (node (node (lf 1351106279510458380) (lf 1103500665894404116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48934106488855) (lf 7305703377987562766374) (lf 48934106488855) (lf 48934106488855)) (lf 3211543) (lf 126450682822680))) (node (node (node (lf 352267) (lf 8855401024664405458996) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 8781316786604770230280) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 3391845)) (node (node (lf 84023517546408279848181766) (lf 8412679170193105797178) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4899512387) (lf 7010429357724455305228) (lf 4899512387) (lf 4899512387)) (lf 110620845065368920025317422) (lf 131950455947288)) (node (node (lf 8412526040113556504708) (lf 8855473100950141190230) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 7305649325995941199894) (lf 5436465223) (lf 5436465223)) (lf 16577650871) (lf 1080981567642140758)) (node (node (lf 4228259887) (lf 1103512761596231716) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571222) (lf 8191246172719034187814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559) (lf 131956025983000))))) (node (node (node (node (node (lf 155659) (lf 1053968763756265496) (lf 155659) (lf 155659)) (node (lf 4228243495) (lf 1103496269055787046) (lf 4228243495) (lf 4228243495)) (node (lf 5973401673) (lf 882806693846089776) (lf 5973401673) (lf 5973401673)) (lf 3162411)) (node (node (lf 1663115) (lf 1117012566435889204) (lf 1663115) (lf 1663115)) (node (lf 7010591510958326464662) (lf 828744803935240200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13208400242012121219110) (lf 3359079)) (node (node (lf 117659959222406) (lf 8486529196882861523002) (lf 117659959222406) (lf 117659959222406)) (node (lf 15369543875) (lf 7969660049559096819724) (lf 15369543875) (lf 15369543875)) (lf 132507192090799) (lf 94567060275244)) (node (node (lf 10847144907794593103878) (lf 1080990369036763238) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 7674593214670058078230) (lf 7449731147) (lf 7449731147)) (lf 25233924184) (lf 128657491050507))) (node (node (node (lf 1597579) (lf 981886984891351084) (lf 1597579) (lf 1597579)) (node (lf 11215908654132681342992) (lf 1103490773108179006) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410617757850) (lf 936856486981271620) (lf 120410617757850) (lf 120410617757850)) (lf 3359031)) (node (node (lf 1433735) (lf 963870381587300406) (lf 1433735) (lf 1433735)) (node (lf 105016045559979) (lf 7305658325498614562824) (lf 105016045559979) (lf 105016045559979)) (lf 135805189808295) (lf 3539313)) (node (node (lf 1269909) (lf 1053959967663112256) (lf 1269909) (lf 1269909)) (node (lf 1035941177349128326) (lf 7305793435686459179020) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194349) (lf 1035926877187244043)) (node (node (lf 12416491657) (lf 1103473177297993736) (lf 12416491657) (lf 12416491657)) (node (lf 1513254010252492816) (lf 7453376400973216923670) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3195139) (lf 119858310512664))) (node (node (node (lf 10000343173) (lf 1035947772606201900) (lf 10000343173) (lf 10000343173)) (node (lf 12148170915) (lf 5460866824533992112136) (lf 12148170915) (lf 12148170915)) (node (lf 1827033) (lf 8191291225207982391364) (lf 1827033) (lf 1827033)) (lf 3227975)) (node (node (lf 10134659219) (lf 8634040096878999814198) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 972878683709308936) (lf 1564735) (lf 1564735)) (lf 131407546245291) (lf 3383707)) (node (node (lf 2885984291) (lf 1117021358502264896) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 7969732111551181389844) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 1026922976333217803)) (node (node (lf 6862972516324592599178) (lf 1103478675124649996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 729171) (lf 936849888569327652) (lf 729171) (lf 729171)) (lf 3244301) (lf 1080963973643681816))) (node (node (node (lf 40133852209157) (lf 963869282075672628) (lf 40133852209157) (lf 40133852209157)) (node (lf 9002857885867424759956) (lf 6051198663690790535176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15772442819) (lf 3490133)) (node (node (lf 12147925125) (lf 102259413745722) (lf 12147925125) (lf 12147925125)) (node (lf 5033746499) (lf 7969930263337716285448) (lf 5033746499) (lf 5033746499)) (lf 16175177901) (lf 9060220952)) (node (node (lf 10773132750418740527108) (lf 1117021358502264904) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906513093) (lf 7674737328758622568468) (lf 15906513093) (lf 15906513093)) (lf 7986798679) (lf 125353654517832)) (node (node (lf 95119232770189) (lf 1103490770423824406) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 936849888703545382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490073) (lf 126450682888216)))) (node (node (node (node (lf 548899) (lf 981883686356418604) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 134702523875376) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 7305766433879904206896) (lf 66526426882073) (lf 66526426882073)) (lf 3391789)) (node (node (lf 9887652990688889487364) (lf 8634112153373526245428) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653868811560468630) (lf 7969669054559328321544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15504007335) (lf 3391851)) (node (node (lf 48929945329673) (lf 8855473085556978401338) (lf 48929945329673) (lf 48929945329673)) (node (lf 56629748359235) (lf 7674521151578461880332) (lf 56629748359235) (lf 56629748359235)) (lf 16040943847) (lf 119858310512651)) (node (node (lf 15503515811) (lf 1117024663613931632) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 7305703369191469744150) (lf 14027448523) (lf 14027448523)) (lf 2007229) (lf 136354072682616))) (node (node (node (lf 7158066364012550996100) (lf 1035922479140831276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686383) (lf 1103500669115629636) (lf 16174686383) (lf 16174686383)) (node (lf 1576312102153994270) (lf 999907981276201030) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3473723)) (node (node (lf 1140957193) (lf 1053942375476887606) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 7231889363602151653384) (lf 105015911211163) (lf 105015911211163)) (lf 2040039) (lf 3539315)) (node (node (lf 1220749) (lf 126458467762240) (lf 1220749) (lf 1220749)) (node (lf 44535120453701) (lf 7969885229540465754124) (lf 44535120453701) (lf 44535120453701)) (lf 16175177937) (lf 1080962874132037643)) (node (node (lf 1450121) (lf 1103486371437723656) (lf 1450121) (lf 1450121)) (node (lf 16174948559) (lf 7969930271034297679894) (lf 16174948559) (lf 16174948559)) (lf 3449251) (lf 1116987273641295896))) (node (node (node (lf 11074183301) (lf 8855464070661142249516) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 6124949611188743929864) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 8191264204709729747014) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 12013723795) (lf 1053962171786805302) (lf 12013723795) (lf 12013723795)) (node (lf 105015911309487) (lf 7969849198544423469064) (lf 105015911309487) (lf 105015911309487)) (lf 131407411765419) (lf 9060286475)) (node (node (lf 6644097059) (lf 1117010363385823304) (lf 6644097059) (lf 6644097059)) (node (lf 14698537163) (lf 7969741118750436147220) (lf 14698537163) (lf 14698537163)) (lf 2023603) (lf 9060286528)) (node (node (lf 8633913991695749628042) (lf 1103500665357533196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 729109) (lf 7674728330355460833316) (lf 729109) (lf 729109)) (lf 3162383) (lf 1026922976333217816))) (node (node (node (lf 9740205138888510980100) (lf 119858847612980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307680295) (lf 828743704423596040) (lf 34638307680295) (lf 34638307680295)) (lf 195719848542276) (lf 3162463)) (node (node (lf 47830433718291) (lf 119859250266170) (lf 47830433718291) (lf 47830433718291)) (node (lf 15235326147) (lf 5534689831825006821388) (lf 15235326147) (lf 15235326147)) (lf 1957999) (lf 14630871064)) (node (node (lf 12148056227) (lf 1053962173934288982) (lf 12148056227) (lf 12148056227)) (node (lf 129756332376260) (lf 7969903248337021779988) (lf 129756332376260) (lf 129756332376260)) (lf 16712130775) (lf 136348502523976)) (node (node (lf 8707655931444491223180) (lf 1103478676735262756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 7305766428382346068006) (lf 122610110881943) (lf 122610110881943)) (lf 3277083) (lf 1026938369496236056)))) (node (node (node (node (lf 1204357) (lf 819749695013699628) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 1103500667773452336) (lf 12819226795) (lf 12819226795)) (node (lf 66526426767385) (lf 7674737344151785357360) (lf 66526426767385) (lf 66526426767385)) (lf 3178801)) (node (node (lf 253969) (lf 9150639001836842729524) (lf 253969) (lf 253969)) (node (lf 16711622837) (lf 8191047997842755108872) (lf 16711622837) (lf 16711622837)) (lf 16577781959) (lf 3162479)) (node (node (lf 10404224882845061103626) (lf 125351037042752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 56630687948871) (lf 828755799320117260) (lf 56630687948871) (lf 56630687948871)) (lf 16040911055) (lf 1053936877918584843)) (node (node (lf 12416508069) (lf 9150639028225121796196) (lf 12416508069) (lf 12416508069)) (node (lf 13893198023) (lf 891813891356016662) (lf 13893198023) (lf 13893198023)) (lf 16577716415) (lf 1053967664244621323))) (node (node (node (lf 2483101701) (lf 1026915279751938092) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1103496271203270726) (lf 3691421747) (lf 3691421747)) (node (lf 14967038159) (lf 999917876880851032) (lf 14967038159) (lf 14967038159)) (lf 3408193)) (node (node (lf 5435957257) (lf 1026920777310076982) (lf 5435957257) (lf 5435957257)) (node (lf 846779546229620890) (lf 7231916385199915925512) (lf 846779546229620890) (lf 846779546229620890)) (lf 136355549855972) (lf 3424633)) (node (node (lf 2080595991) (lf 1035953265466703936) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 7231799298206673846292) (lf 44535120453641) (lf 44535120453641)) (lf 974947) (lf 119858982346806)) (node (node (lf 58827831877675) (lf 1103496267042521096) (lf 58827831877675) (lf 58827831877675)) (node (lf 679955) (lf 891813891624452122) (lf 679955) (lf 679955)) (lf 3178761) (lf 1026919677798285336))) (node (node (node (lf 73735) (lf 819754092523339828) (lf 73735) (lf 73735)) (node (lf 169328347856932) (lf 7231754255613330292744) (lf 169328347856932) (lf 169328347856932)) (node (lf 6913024067) (lf 8191291228506517274698) (lf 6913024067) (lf 6913024067)) (lf 3260747)) (node (node (lf 7748434236364146507923) (lf 8634103147273783115830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015844192430) (lf 7969876220142187741192) (lf 105015844192430) (lf 105015844192430)) (lf 1062978719843958954) (lf 128651921014795)) (node (node (lf 11476983971) (lf 131956025983048) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 7969786154746709934100) (lf 129207314768067) (lf 129207314768067)) (lf 1108019663920054450) (lf 14630871104)) (node (node (lf 24741897609229) (lf 134702523645972) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 8191327236412815376420) (lf 1761367) (lf 1761367)) (lf 3293455) (lf 117653516058648))) (node (node (node (lf 1138699) (lf 981902378591240244) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 7674512142180183867400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15906676933) (lf 3342687)) (node (node (lf 84022336846697872777953286) (lf 1080966172667084858) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 6272559594774731063308) (lf 14161633475) (lf 14161633475)) (lf 61030076833871) (lf 126452897726488)) (node (node (lf 15369347237) (lf 8634103164865969160278) (lf 15369347237) (lf 15369347237)) (node (lf 129756332327052) (lf 8781623037976501747732) (lf 129756332327052) (lf 129756332327052)) (lf 2023607) (lf 1026938371845161046)) (node (node (lf 1433647) (lf 1103496268921569316) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 7453376409769309945894) (lf 122609976533143) (lf 122609976533143)) (lf 3195173) (lf 125358956118040)))) (node (node (node (node (lf 1335431) (lf 8486322023603420708908) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 134703463465030) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 8191327243009885143088) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 647199) (lf 981886985562439734) (lf 647199) (lf 647199)) (node (lf 1414164371814629418) (lf 7305649318299359805448) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 127008828350631) (lf 3408241)) (node (node (lf 14698111123) (lf 136347495497792) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 7674638245168773726220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856716849) (lf 963869285364187188)) (node (node (lf 1515687) (lf 1103458883646619656) (lf 1515687) (lf 1515687)) (node (lf 16040714439) (lf 7305766419586253045782) (lf 16040714439) (lf 16040714439)) (lf 16510599358) (lf 1117019159478976523))) (node (node (node (lf 4630618117) (lf 8412679162496524402732) (lf 4630618117) (lf 4630618117)) (node (lf 3691405331) (lf 1103500669518282826) (lf 3691405331) (lf 3691405331)) (node (lf 14967070935) (lf 7674737355146901635140) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 1812111379) (lf 1116992771199664182) (lf 1812111379) (lf 1812111379)) (node (lf 1548475) (lf 882806691161735176) (lf 1548475) (lf 1548475)) (lf 1630363545429098538) (lf 3539321)) (node (node (lf 6375596055) (lf 1053968763756265536) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 7969669061156398088212) (lf 48933166948361) (lf 48933166948361)) (lf 679987) (lf 1080963973643681803)) (node (node (lf 102815948431523) (lf 1103463281961631756) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134419) (lf 6272640672762163413028) (lf 14430134419) (lf 14430134419)) (lf 3293449) (lf 963870381587218456))) (node (node (node (lf 1122439) (lf 837768491569725492) (lf 1122439) (lf 1122439)) (node (lf 101716973740181) (lf 7969624018563054534664) (lf 101716973740181) (lf 101716973740181)) (lf 15369789603) (lf 3342673)) (node (node (lf 1677893637) (lf 8855473083357955145782) (lf 1677893637) (lf 1677893637)) (node (lf 21475369008) (lf 7969885227341442498568) (lf 21475369008) (lf 21475369008)) (lf 1941739) (lf 98965106622488)) (node (node (lf 1351717) (lf 1117018059967332424) (lf 1351717) (lf 1351717)) (node (lf 14027415693) (lf 7305793440084505690132) (lf 14027415693) (lf 14027415693)) (lf 2023543) (lf 117656804573256)) (node (node (lf 1351104630041640972) (lf 1103472078725873686) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232641470487) (lf 855785095410728998) (lf 52232641470487) (lf 52232641470487)) (lf 3227927) (lf 128649974513688))) (node (node (node (lf 614411) (lf 1026940573888315444) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 5682272789415183171592) (lf 105015777091735) (lf 105015777091735)) (lf 56631493189671) (lf 3424613)) (node (node (lf 84023517546408279781031942) (lf 8634040099078023069754) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6778560579) (lf 7231790286609372577804) (lf 6778560579) (lf 6778560579)) (lf 13503521126143666798638) (lf 131948911722507)) (node (node (lf 1368103) (lf 1035953273251348580) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 7674584207470803320854) (lf 6376005711) (lf 6376005711)) (lf 2039929) (lf 125358956118027)) (node (node (lf 7449485359) (lf 1103478676869480486) (lf 7449485359) (lf 7449485359)) (node (lf 9076770979996205891734) (lf 7969930279830390702118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943) (lf 136354072559640))))))
set_option maxRecDepth 524288 in
private def p21799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c035407180ae01c2036c05700d9061602d8184812301e404841b980fa06e208cc07b0231046e03d811a863b017418e431b80ba0c6a045c07901150c6602e8318863f017418f418980b606220c6c05b0319062e02d818a81ff016407f40f980b203e207dc05901f503f602c80fc81ef016407b434980fe0d221a5c07f0695023603c808c837701f40dd434d80fe0d32349c6b90d591a2e35c868a8cff1ae433f460f8d8a183a008c6b1002117e635885f88cf31b0468245a38d82168a328c6c10d2d18fe36086508c7b18fc31e46318c7e18c2312c63f0c49185631f86148ccf19e4333468d8d4a1a4a343c6a50d19193e352864e8d031a9434045a98d8e16a233bc6c70d0d18ce31986768cbf18cc32f46758cea1a72339c69b0ce5169e36185a68c831b0c32045f78d8617da2a0c6af0a8116a63548540802316a400845a78b4e00422d1c5a3002132d602d8cb49993030402c8cc8993b021464e4c99810a326264dc0851935079604281e498f3019463c42698aba09a20cac0630329073e04281ce838f02140e341c9810a07220e5c085039531ce0428c72839b02140e6432780ca0c9a083c061020d0416030810482070184081447b8ab611ea133c55d04cd09ae2ae826a84cb1574132458b8ab2162a194c06506510cae032832a864b019419241558aba0552641c2f1190531860318c609a6b087c6774d3389d2164a698c0c701d133060308cc09a5f119c01746138d4a184a66cc0b519b134b61b5859282030184080432d80ca0cb2695c5050b41196631986588bd31b042f44d2980f202c40ec803d0115349e0418d1e9a4b018c14081009a470ba418545d5809601d20c3c05b030d02862ea80a09a430e440564d1f872602b268ec22f0159346e09483729a2b01f46744cd18c8616da322c5eb0c891a2624286ab0d11174617380a119a21742684c2e71a11333e66780a0996b080465a46538d86194a2e7c0570142173c36085b700de000c65b4cd18d86194c1a446478142334407c45d38142173c2e986c10d6216dc3238d1506310d6604383589a33018c10780ac9a2704e403d8d129a2f147c1d44d15800a01ba301c2730c05344e060827319d1343668683589a1f0dec02b82e71a1d344602b8d0f866e0c6a2fdc5fb0115343601080ac8bb317640504d0b8142173c36085b700dd342625d834c9a0f16ec32e4d058b9e028265bccb7030d1aae36286ab0a81335602b8cd480e7015c0394cd5806e01aa65fc0330115180e02b8cd50cea180c0c2800d000632fa66ac0570b7e178c66a4ccf999e062a681c5df0bd9330e00880a11986169a306c6750c19340603083ef020533fe0638cec8c9b18cc32645fb8bf6028267ec5d10141331614e81178142331408b4cfb99f20b7a315c6c50c5533e635b86388b5716ac32f45b38b66199a35bc6b90d6d175e2eb80a08cc71b143314cf784720962314c1ad051116d616c85b50c5133d6655825699e708e412b4cf184720a8431486c70d66160a677c395015933b6030827f0201329e11c8ca68c0f1b043034ceb829612040c645ff8d6217fa2ddc6b10b75336602d8cd899d301640508cd101fd329e12b8ca70541339e363862899cb0bac1bb408f80f207640474ce39956160a670c04700e9336601a806a995b32b42c145c58d86171230bc617045132ee2a08cbb0cf5182603e805b029633640dc85fd0d861822667cccf0bfd332e02d8cd88bf7173c36085c28b5b011402381348b5702842d685d88b4b17ec30185a50b5616dc3258cca99bf174c0504ccb999601ba66ec6b10c8d336e30186750c9533660a5818699af0b9c1f0831e99ab01ac00080f699a717143618618999b333405045df8d62177a668c5df199f1ac42e94ccd8baa322407b461b8b56186a665c0050635176e36085da8d4701ac05086a30b6d17be34d85ee997b32f42fd4cc9826e03da663c6c10bf517ae36185ea8c871b043214cc58bd6330e36185d09983031c08045e18bc21a6c3004cbf81ee01ac2ed8cbd8d8216da65dc6c70d5132e62d586028d1f1b143474cb78c0602842d585d6996b052c0c246178142185c351c6c10b9d16c62d886a2824b020c0924ca7994e18a22d9c5b30d7932ce2b08580994332843144cb1847232be2c28cad84b232ae35a861f8d8a187a31ac55d0c6916be35b85af0c720b62654c2c30b250f962b3831307c918d612182668b6b16d431a46278d8e189a653c6c70c39329611b825884ef03d413b46ad8d5a1502651c56d0b39179e2d985e699431b1c359466b8d8e19aa310c6b90c41327e014802b08d532760ad82190391326e10b81c6993308540e44c9789be0d541b74c9585660adc0428151042e07220f2c15103ca071a649c3f707e6035a648c087072e0bc41ac4c8f8bf61b0430b4c8d80ca0c9c2bc832499171924644c69b0bc1321e1938c85891a125c2ab41558576091413240a5814a02a4017415382a605542ab4c8380ca0e5c1924c81874202b2337c6c10cdd31fe2ac856d0b1510062b68573096d0fee200854d07f531f61c88c7b80ca0ba4193407580be01d263cc391064931de276854718eb0b142c94c7382ae071a638c58308e231be35a867d8d8a19f2636c54718d713b42c94c698ac6103c2c24c678aca1612632c5850a72095a631c23b05920a7a630c157042a065262fc22303b5) (ReplayFast.packedGroup 6 0xc7a5c6c07f070a19e25bbc2070282337a0b3c14502cd03f608680fc96a30d842c9432b873e0caa5a0cc091b8e308a18ac0c1026e016467e8cdf19d2169c2ff8315031918e616d86370c72187c35b8c64967711d459acc6f0b0529f60308a7c95cb0eec36a4a7f88a611ca2f8cdc5015a020c15b4527855a0a642f882c30aba335c0d4826919fe049c15b82170aea10e42cd8593098e149c28b84931b8a100c00f8c770391149e293860c94d7367425f4a658a461f062d886ba8c1b13a425b45f18a9e091465f42ad8ade106465f858b057e29ac57285550aa6183412282ad04a633ac0d684af07fa0ffc699839d0b3210c426c8327003603a43e085f1166a233a2f8c2ad036217c454a8a7f02162992572ca6b0ade32fc15f8419056e020c08e810115c92cd659d8b350212043c5d984bb17192cd65a8810d166a12ec5a04b5196a212ec5bb4d77960e04345774d038212043c5c94ae585a610e42cd844d07f60e546bb4a6b883215bc04284390b3611346af8a6b14fb01941fd4a6b8ade371420c843907f60e7c2cd44a5894a0652306c26d0aaa153c65f82450532094c080841908720ff22f8c1b10aa6153c2aa829b05560914129829907ae10641fe83ff073a16642188449035212bc6e1832700360b8417480e91b9a17c45448a8f07a2298a2f8c0c11a06372c2f885f30c1a1964572810b14d629f453a8a7707022bb625d834c95cb2bb45508ab315ca12ec0dc4dcd950a2af453680c10216340a6e5c1370182046a6e4c0b30a3e334e01e8cd29b8f084416b4dc5810a085c0564dc39922370626f84d29b7f0d6c5814dbd8c6e0b6a6ddc06b0b72171434b464780b2191a681c1370236340c07c4db980a600ba65fc2d7043e32fa6dbc4631b6b15ec2ab41b983f2051c0e981b899a707640458cd3045108ae28f822a9b6703340824db187da36be1ce832a9a670e5c6994dad84860b0c1334dab855e085c16b4da9855e326a33dc45108e119de33b867a9b4f05cc1324d998776108a699c2f1064d1e7e12d853d08e51e7631282568f370c04237479586aa34ba3c2c245056d1de603c807d03b91d6612282688e9304841aa84268e7318b43108cf68e4f1174268471586aa108236ac121084518c62ad8d32898301fc03e84c085bb0af42c942a38daa01dc31882dd0546153434ac50b0b350a8e16e86310daa01dc3c282a30a161682151c2c705ba18c436a807700f601f421181210e92142c2cd85430d2a0a8a285c50d0a1602b235cccf905b51a562b6879f05ba18bc3468d990b260b0c39385770e7201ec16386b885bb18c436a807705ba1a543c241dd8446077234ac3551b4e1082318c4350f090b763bc82dd0a9a10843c242dd8f361e7403d807f00fa167c2cd82c709de087c260851b0d221a541ca86b70c7a18c422682a3080a1d643a482dd05a2088c39c871518ce13b415e8d430f3d1de63cd87790b3e166c1cd821f0a351de62a685430abe15d42b687790f3e10243c2858508461ad4315868f0f29369e2a6859f0b36087c6cdc51301591e5603f807d0982130c6cb84ef0a7a1e542d084e90b26366c15487489b4b0b1c16d4da38382134a6d0c2390549367e0a881c89b2f01fc03e8d969b3b1adc34845978b2e0aca6cdc07b00fa0a926ccc07f00fa138c26d87950f36365e22984c29b2b016c3258cdd1972337c00481869b2702040564d9185d20c92672cce506b12c7e05b80af016a2c7a6c7c31b19a201ba645c05907c21a9464580fe9b1b11842684d8b816200fc2fd4d89982a306419f8c10982b0ccc19c8c149b0f0334080443d887a0eec2104d5989da0dd26aac13d04e603da697c3bb0862108262bc2e907ee3552627c4dd1ab1312e01b806e88d311a46974b6f96de0dfc1c48c4a96df315c1be8c4e96772cec084810f17592cee59d810d16dd3616108823285eb10e422642f385ea0bcc2ab4d838c9a0c62101c07d040633126c0c2c304c935fe04a82329afb0e441934d7b87b603e26bcc50b0b3535de03280ac997b051466a8cbd030935d612182649ae70e741964d718aea10e42cf4d6f80660cf4363806c89af137c26b4d6d8bea059a6b5c4db1ad3141426a4d678b8602326b2c0610159358e14e81390235347e1088d1e8c17051c0dc860b02d5358617183189abf018469a4d5d85da0c2a6adc21f1901356622e84d69a0f341c1d34d5788f2348a6aac39d0649354e363806a9aa308e414f4d4f84da0b5a6a6c2570c3e18dc16c4d4b8a5e164a6a4c5e90231351e1a080729a8b162420d4d438ab2164a6a0c3e101fd34fe31885409a7b00a40be4d059a0a0b5a69dc3ef020d34e6174832c8377052c6638607030a06ec1368d3785360b5a690c15302f9344e2dd806e9a23030408c4d098b521872682c21f0b3533ae13f8cea808b011403a459185c60c6a0f7c39f015907ae0f7859103d533c626f859285df11e418542ed85de0bb42ab4ceb99da041c06782b719af0b5c10f8ccf8aea32fe21c859a8c1717e43054cb78bfa17140474c8784c2013c07446c78b720a362e2808c850f0a1c2a7828c8d8b336c18d45fb80f217ea361c05b196d1b0602d8cce8d73159467846b180ca321a2d2c05d0b491abe03f8d088d5b081c68946a980ba33aa352c38519ad1a760328d208d370df4688469780f232fa304c2010c1101be02b806e80d7)) (q (ReplayFast.packedGroup 6 0xf846a5877b14d3017c4dc859294cf11fc1128e4b0262299c71f8d4a94cf10a40988a7d00ca018402f8a6913662ae454583db14cd29a6214813100be0f64198875115322adc53e8a678b261dee2768e108ea32ba456942259c9611fc2148a7d00ca018c030805f00aa29b45398a6f14c629a453c8389027e0f840fd833114e21d441d8877b06d208941118a470bf606a401e8a669c97017c7258e4d035a29ba726ce4b1c9a0ce40d68b5c9c9b01940d68b589c9704c4032805f035a390c7258ac1158e26b41988ad3157d392e72180651c9230b450f833f15a63092724ce4306660ce47238ad31851390e0328e431867392419c83371865392661683411855314e51c833f1455311651b833d14552b662768232955f06b4614447f88fe2abc56c8c5302623112131c14b0d8505f6009801f04c605f2722cdd708e9311619983391c8e39146224e4795d228ba722c3390666164c1b384491891311619c8333066e29046228e170b25314e23f8aaf15b201940308c531c8a0cfc1a08c3f18562ea451b81a9021a2f4c0988593035a305c276836d0db607645964e4580ca314419e80c51881332e1008cca98a711fc5578ad90892314a5e1c2230db52c5605a806500c62f0c58a803703b236ea629c06518aa28ec19f834118862dd46294c1f986e06b460f4ad9955e11fc032805f15b2391456f8add067603145684e4580be3914573832f018a2b5a722c05f066a0cc40628ad49c87019402f8ac1158e0cd45624ad988fe2abc2248ad88c3317dc30c431183f605140ec85fb01160c442e385ff030d2a66032805f137226cc19889b094a3029c02f801f03a2071c54c8a4d03a62942720c56519c6329254cc1d503b22a62708c77b0ea2088c3844ae98042004c2ad830a95b3017c0328ae115d60cc456c833515d226ec5bac13115a70d9c2c94aaf88962dd423f805f1c22111c574832f15b2031670b80c4953b0df402f8ad3155e01f427484e515392b4e053805f003e39040e484db09ba132454e807f15a5390627584e703d22a7403c8a569c7f0074009855d01d138f6090824b056538262bb8e089c232dd402f8065088e2b825bacb7506660cf42258065088e314a5bac47f088e00840098e11066e2dd4623c44b188d384603280210026310c5bac30b16e713a40624b6b8d6a187c6524a7b80ca018c5fd8e1117f111fe23f806500be29cc53d8b6706822da42238b6a94f7019423f844916d511fe23f8339066e29ea5b8c4ab061529ee53d8b7508962dca53dc449088e2dc223fc05f14f6017c23f4a7580f201fc523836314e938ee02f806314d207ec0a7c1ad14d905360a7814d0b5138e62c08e378b521aca23fc447089229e419a8a7681db15cc25440c5803a004c67f80e8818707ec02a8cfd0bae380c2d38cb9090611fc06180c5030a16a407686b30b021c0271ac61f04b92d160d48b449c6700cc3514e31985638be1998c2685df008400982ee9c5b0d542684e2b89da02541bb4a9d896e06b40d4847d156e2a74714c1451c05389e17383489c4b11442374ddb9bb6161a711c16508e92b2e02f807900fe29541b18ac28a5708240fd8acb0a562ad2710ce19158119862b583b50cc20f526c7c00f0006363a70fc03900da0c1432085b89c3b0cf45d04e1b80ca386c19b833d16bd386e032805f14e60cbc53840ed81e203b46614e19866e0cf46124e178042004c23b830a9c2b0cdc6174e1389d6164a703c5710526381a6a6c2371a993846032806300be0cd41a08aa698bb1e7433d4c3d80ca01845d78c5104e6120461e859918b9383e0c685e101fd1c9665487249c1b04245cd4e0b8c3e0962371c6df19e61b8a704c06300c20b44125828e9c0f018c030824305153816259830a9c0707ec36145a58b4a061a700c2bd056537fe0a28dfd8412061a6fdc3a71a27344c32e40a5814a0c9a6fcc39f064d37de2bb859c92fb0afc2c94941826e030407f490f80b204fc2eb4789877a1df617c85568ebb08040c6475b827a03fa21ec34f08791d3635c85868e9715843ae8d71199e087c3ad877d121e1d343a58df48efb1d746b88ccf0ac210e4572877c8eb71d746678d71058e10e42b085630a721df46cc8115054218ac31b82db0eb51df610f89870f121e346fa475d8ac2158c2b2855f11921dec3be897d12e210d42cf859b05aa37d23adc9291ae2333c10f875b12821d746fac517015937ce35a867d08dd1e7e28486658ae6166a29dc57d0aad11ce180866507aa14ec29f84731bae0962332c6650cd21a04312879e9be314f412d4def860237b6229846e9bd70eec2108d33080537a66f4868108e214dc29e85831956096a6f4c6230d76096c29c85829bcf13c422a84bc83e30b14276809503e137965518be106662f8a6f1cbd917ca12ec5f6467f8cfe1a826f0c45308e21e763ce86848cc3198433583e69bbf0b1c2ce4ddd840219e22b7c4190add35a626d8d689bb71ad430f8cf69bb310540708cae9ba313946e84dd78d02188a6eac081010604d26e9c62119e53746043808107620dca5dfc087010610d42124b7b96f609cc5df42778ad609da245c48b0aad373e346862e9ad3021c0428d689b9b114c2384dc3810e020c1dd842699ff1574654456f8ade162a675c5050a6905660ac815b0aad335e03e81f90bad32fe02d81450b452ece1c382e70902) (q (ReplayFast.packedGroup 6 0x33a4566826d0a4d075e02f806500c62a9c0fd81ad1571075602f806515ba018c55380550252296403c803b016602340d685c3157207ec33c409180ca017c1e88ad11c2e0184545810b017a0364053801f03aa296401d825f152604d409b82bf058a03e40e385dd1562171404680910162075a12fc05f00ca26cc095859283ab018c032805f154e0184545836306d22b6c56e807f06f606b455c81fb0172191c09b8129152505b602f806502da101c56f417d9bba170a0b6c05f00ca0f5c6a28ac0829b0cbc5544067956e0cbc55d40018002019c0be847f014e0194030805f00aa007c0a683a502da097c5688a8b14e6112c3bd813f15ba04bc1bf8a5900f200fc05981ad157207ec2d585fb0a3e07440ea8ae31562131c0e4425f82da018402f825f14e22a2409f844b0ef62b54097858914ae02cc54e425f88960cbc1c4805f00aa097c188813f07c204bc52e81ad15762a6403c81fb016217621d2c00100ce05f41b2c06500be2b0455f832f08962b120ebc1d71572068c54f431180c2017c544832f1519097e02f8e1b14ed05b602f801d0026157407489a0829b0004033817d00ca018c02f8aa7154a0cbc2258aa8800305f403280630002053419e816d08962fe20b6c17d089605b40a6833d0002019c0328b67188a1dea0b6c00102da097c0a58145014e019400f81a909da137c0e48bc482db053419e806702fa01940b6430f8b6e01aa12fc17d0b1206a40d6814d067a00040be806508962f4c60b814d067a0184000806502fa112c5d48039080a11fc21480b503f61394306847d0956061c2fe8cb90b8a097c487838516de0d940478b2c84bf1b6436985870d6a137c3478d970dad0536000806702fa11fc032806300c230945af8a2b17422fc409f8a6f187e02dc1bf85890262164c0a6830f035a139460881fb04be06140c3826d04e611f461c84b709d6149c708430f80ca018c1878bf0829b11fc033800100ca30945af8a6f187e0dfc05b8061174204fc0318bf1029a03d40d68c1103f6097c0c2830f828a06a45e6425f80ca018c5f881fb00aa17fc66f8079025e2c9a0a6c067000201940308ba108fe0f7c1f1817d184a2d7c5378c3f145604c42c9858906fe04fc0318bf1080a1c042c086b3029a13943648065016e018c5f881ad1822380c274814f88fa12da061c6bb0b0d0006033817d00ca0cdc0b6814f00d20cdc199847f0712019c0be840500c601845378ba317e62d8409f83e10b12030c36881a9035a00020b6c44b1c61053e23f817d00ce0ccc19b814f07c20e24376813f080a106438085870d6a198c1ea83b70bca03e20a7c405085201845ca89e517462cdc2c487010762161c35a8663029e101400e801301d2106c12f8b290af20f541d98556829f2dcc25b40c584da1b02000cbcf1826051400040c3866e0ccc033806317e6309c1eb801d002603a41308bcf028a11fc19b833300ce01845d1813f02fa309c2c4806317e60e242028127025e06b45dd8b1f182601ec000c001061e380a033c0c502fa053c02f8067089629da033c17d14da162423f816d029e019c1f0813f0712101403181ad018606041b48363169a2d545b6807f05ce00020c0c44b1609030e033813f035a112c1888b5480cf01842258b3c800307ec05a80550002337c0338cdd01860c7c006818119d10c46057803300c62d3402a83111689053e23f816d071229b4030805f066e298c1f0805f14ea38ec0308a63027e01541d285ab0172053a2d5c5ab07550e961d2805f1c760184531813f00aa2ce654c85d882db29b40be847f00ca29bc0628b6700ca017c5398b4f0b12018459c813f06fe02dc0318b4b00aa2d1c66f85d90bf217fc32f816d0756147425b847d0352061c0a28b4282db11b423c8b43006e05140b68b57830a0954136829896a705140c24b4f80c601945a581fb035a2d4a5a3c06500f201fc580836316c92cfe0db8c628b6716cc2c34b2980ca01842a8854b08052b4e334862504b92af6212877294db29b4537c44b02f929b653680c516b529b6536805f066e031453745e58bca2a66319842e94db01940628b588ea31d44560833f18491d4619c8331157d08962b1858482fb11fc0be8429089905f6030822514da0ccc19c8e4702fa2cfc5ba8ba482fb11fc53683e11c9608940be833306722a64723842914fa1d445ab8b6306ce06a45a38593058a04cc38481d9160d1d4609f83390666391c2148a7d00aa04c43a88c15016a1a5c03381a917a234b41888b289533018c5a78a9917e929b6112806500c629b45fd8b4b067e04c43a88bf094db0894032806114da279c5d58b39067e04c45698ba094db392c112806514da2d4c6c48a9982621d42536c47f027e0894053806500aa007c0fd8a6d021a2da451c81310b260d9c6208d2d06ba35645978c4d09be0e140e48d8b14f307546024a6d88fe10a453e8a6700ca2da451c81310b261b9c29784ed17861bf234bc38900aa04fc1f086d1000302d40fd86790c8e16dc000806a82fb08940328e4b08fe10a453e806300c2017c02a8a6d16ba30b45ce8be9181a0e241998e49027e0f840fd80b518521b4433c81b30b8611e4099817d164a074434b4a6d80ca11fc2148a7d00c20ce45cb810d14cf0f6c376477b8262164a112c2251c9611fc2148a7d00ca018402f813114ce26e455e8adf151e) (ReplayFast.packedGroup 6 0x1a4197805515ad022e034808b00be112453e81d515d5022e02f89b900d200040458ad7065e2b9c2248a7d15d60f8407083010e3e1ddc2748ca8811701a402f800101162b9c02ac0551c2e29a202ac37d00c6017c55580bd014e015400f813302560b1415f8a5f152a071c03c803b016604dc55982010296080c18a8d4f159d022e02f89b906b60d9c224859314fa2bac1f0812b1579010e000805f0116010c048810902162b1a048c04300d2018402f8a8706722e72021c0010116017c034806100862a1c19b844b1c19010e000808b02120d94021805f0116000408489ad00d2018c2258ac506fa0bbc2238ac9027e2b2c048859303ae06ca048c06300be2a8c0538055003e04cc16282bf14aa071c059808d02fa2ab2021c05f0116000408489ad0076010c52a825f157d022e034800100c2017c0488a87017a079c562832f06fa2afc115813f07c20c3c55a81e907be017c048800100c22a1c05e81e7158a01a41be832f157e08ac09f83e1061e2ad416585dd0b8a018c55180a700aa0bbc54d81450b4e0b9c561836314aa02cc045864703a214ac11943df8122017c03481e7158a0cbc5658abe861f017c0308a8700c62a8c0fd80b91596191a115c09100be079c1158e428597024402f806903ce390c0008061150e02f407b822b888e2b220f4c041034a2a6a0f3c09100d2017c2258449158e29f456483d90dd9024604880b5015e01a419b833303ce302c60383691635079e04880af00d20ccc19c81e703d20da42258c2883d3112c59241e7812202bc034833714422c8c0f3853102d9079e0348337012202bc59180a71afd0246000803500d616e404881e703d2000403483370b8a00d41b1808d164507a60008069066e01845cd80bd00c62f9c2db8035186201fc1738cbf05de2f1a0f3c069067201840f3844b1739079e0348339089601a42248a7d186e07561f086ec81ef04fc1f080f8812301a419b8333067230a42258c2680d30194048806903aa03dc70c844b185503de000806100ca01a45cb8091021200d40f48c2b016e0c3c0348091000201840328b97021202f401a81d503d230ac05b8447185e04fc1bf822b058e287c2ed80f704da079c6048b4103ae25f20f3c06500c62f8c02f8055003e08840fd867900fa01e403d8c0316422edc0d981e71b5108ae0308065172e018c5f18055050e308c10382730d9a33320f4c06506d22c840578d5283ab0244000806100ca01a45cb8109186630b42248a7d14ce30ba034c0910002019403081ad03aa01a40f48d0318320d0460b806506d22c740578035045616e4035422b815e00d414641e980d2075457480010122097c0f48109016a00d4032822b14f633642dc85c5011a2cb41a08b2e84570d6c08480b5006a01ac2db85b90b8a06a458a81fb011a1124032805516622cac09f8b8c83d302d401a806500c22eac1a0810f175201ac2dc85c506d22c3404581d903522df2034c1d5000202440d6803500ca03640308589035208ac0848069171e2df41658b9f07be2c340f48129017e2de21efc06100ca018c0848b85006a059e0ec814503f6023c2e385f90bfe2d5c0b341e980c201940318b8503f62ba42258ba900aa04a40f48b790bde01ec09c80a106f60d8c5d341e980c20194053801f02522de409c8d6302362e2c14d81c703d205b2165c06100ca018c5c281a916fa05140fd858915d20edc13681850bfa17140478b0d04bf0db40b6422b812200040d6806503aa06a42c48405006a0364030825f016e01ac2db85db059608ac5c780bd1aaa303c1db844704da306c1a1c13f01ed0b2e03281a90b1206b401a80d900c601845c28bdd017a01840328063170a02dc364805500d616dc2ed82cb17de07f409e867906f62c541b18bf6859701840328063170a0edc136844701ee04fc5fe422b816e1c04364803501b2019403081fb19b216dc2dc85bf0bb6331c2fb861b03520d0c13685650b021aec35f86870c7a0edc1ef8145030e0b2c5cf80bd197e115c24282db04550b2e66381fb028a061c364806500c2015413982cb090a115c2288cbf02d602fc0ec8b7902522c32165c22b07020b2c33c43df80ca01845be8bcb017a35521dbc0a705ae0a641d2c2bf0eb10d0e03280610dc232f40c2829116fa003437386df1aaa18e212fc09100ca075422585890e02101417d81ad00c62fe460b834303f602d432786bb035216045e985651979075604880650002097c62281d506d705b41bb41d581220194000825f03aa16241b581090e02101437384e50dfa161c35a86bf0cfa18f41d286db0767088c16f43a589d613843788def0df50dae03280611c3a2ea212fc1ad00ca029c00f844b1b12112453e825f06d614bc27484ed09be072470883a50e220c042038c40874b01942038a79165d097e0d68065014e018c030844b1b12314c12f8bab17f6042405e8cd90b6e176c2f48d551876164c224812b18aa2ef409d8cc904da0b5c14d811a84bf01940318061021e0cfc5d08bf1017a33642db85db00ca01845d08593089204ac6218bb9027635ea0ebc0a709ca2b620eac1d506820cfc61f41d598820cf4628416d8266164a048c06500be0004560816d00be01940488adf0b12106c032805f01222b7c22580611516111c570813f15ba0dfc05e8063154e0754549807b03ae06b455c80b90d5a)))) (q (q (ReplayFast.packedGroup 6 0x298612582d1056129760b28a5d07a637a252fc4ef0a4519b630f866c8dc7088c0b28d4c84bb1b8c12e4a5d82ca2cec71185398a721e7252dc84d0e9e234a52cc57b08ca155a52bc1670561294e15b82b3042e0722528cc6f0b01292622a840c8da31e0c53f45af8b5e160a15cc24b05711a5e59a8dec876f0ed44b942bd94920af434b86d106b200b4528850d0392139415f897d076e15242f84a518da2021c52885a08d2f13946bc867f8a8625f215ec4e514921b4404382bd0cfe1a5c528c2d30159293e07086ae949b014c1854a4b846e38e2524c4e50e491036189840d0b0a1aec3438484934311442b08c70928308dc2b485a891431ad430f82570a7a31c23c4c1651b9a1a1434086250d7631923c1cdd704b91df62bd828a8ef7059437bc6f718cd1dde2c286b50cfa187c53f83d304b91c9615f81210e491dae1d8844c8ebb104463347598ada166a3a7c1650e6708dc12b472785ee1df2392c4230e3f151c2c9471185f211aa384c2c705b11c061c7839b0a691bf616885770b3d0ede1db859e8df70ed44b546f7846e33d2378c5750aad1bb667b8259046e2282373c5870d6a187c67b8259046e228a357c6af0b091b8e65585868dc300043b746df80021d3a36dc0010ed51b66015801b01d10c46715822107460c42368c0210da10b7e11082de8daf33ec2c046d3846207d2368c0a906b11b3617c8358808711542b0804286cb13bc1b243158ac20c546f343f98aa2152c1fc46cb99ea161a364c78906b11886310825c8d5f38d435a46ad805e094c354c3bf0aad19fe33f8d788d4b33e42c146978b3e19fe2a185928cbb115469f464f8626121231ccb6b18cd1836000871c82af055c10a81ce8bf315b42cf453f8a7e09622fbc0b71bf5080e09c82028bcb016c5bb442f86fe10ba2efc13f191508ae2b1822a8b8f04ec08d45ab816602322d2c211015914c60598d6e8a5f0e0c357452b840a1aa2266c05d0d49129610e84a486c309141b044c789ba1c9a0a6c2170299120e2668c9c88ff0854639447787c61d1a22bc481059510de090842487d3108c2aa82b687c701ec03e8da087bf0e8410c80ac87b30e741f68d90876f153c158436d82ca077a1b5c24b05110d961638df686c30aec1584345802e00ac185431d85e635f218acd9d0b090c4629287c10b0d0c3e171831c85df0e6c10c84cf0a350b2e6c785a4854f052c3ae422b88120ed41f441e9856e078464a4091806602420f3c47503cb19fc29141d788ca00ba0eac2e918f105f62498df882db02b421b810282cf055c64c4091815e36ea047c4df08ce0d4c26840898bee17f2034c65d074d019e2b084511be6160a02ac451008738dc2c14013890237f2000c0610026015403480010086019c19c8337175e02242248bb08113019c19c8061066e2ebc1998ba506ce27ac2148a7d00c62e240d68b9306d22c44057835b006a164c0d48b8103b20b1409581670e12109425783130f05019e030805f13462a3c19a8331151a2a241b38369035a2924542844914fa2a441ec859303522a040ec82c50e11004e225805500d2019c70b8055011201a40338ae900c2017c5468043000206b45428063150606a454081450b26010405c8021002604cc52481d90616023c23685c70bf205aa044c06900aa019c0218001006a0cdc2c4806100c62e1c57481a916fe05140d68b91016a07ec04484e508ee12dc1b6847d161e32dc0c34089816a01840318b8702da059c587406780c20c4419983371745015603480550112019c1998337088e311c09f800100ce042403480bd0121019e02a844b008601546a2806500c2111c033810b8a8e150c2014067800201a402180550112036405e8d45088e042c1eb858901520194030805f00420dac27281ad09d2137c03384b703f611f42bc81a908060eec6b88359076e0dc413681290316180464481d4811300840098b7103ae0154202808905f6000408483450c9e1aec031804315d2112c02f8aa90b1201a470b817d0b26120c2c082c301c21cca0ebc04300aa2ba4225858901121014053801f0e021bdc2b085810d6a1afc30f863d1c2e164c0b686e7058a0b0c15f86db038e1b8c16f81d303b22c620bec0e10e4902260448069066e01540218001088e0df4574806300be16240d4817d09ca0db41b08477035a12dc5278a61149a294c52d847d027e051405c81fb00fe1b0a0bec58906fa018c02f8593035a05b416282c3057e04ac5278a4d14a60a645288a4b0082051405c81fb04da1b2c18a408980d201540008043016600ec044833715d202f470b817d0b12106c1eb805f088e2d440958ca9011a0a642e3826d0bbe07564a080ff027e2a5a0bec3a31c2e0dca0a6c2a703c9042e031805f029a2a92045c3c50aad015600080bd008601a4031805506720cdc084808b17fe06b460e80b519b207ec2db85db198e06a45ea8cbd028a061c07b8c3d18b5022e045844914fa000402a810900d20ccc19c806317ea312455786971829022e000844900d2015408480bd06b60da4045813f01230e241f085e501ed022e0348001006a0ce4021806318022ccc62c8c1f00f20b9c66c85b7197e06a45eb405580d20154198833500be022c56a800102160244380802100263812048c41100a9022e0008055021601a41ee806500c21bb422483fa80ab000402f808b15ce) (ReplayFast.packedGroup 6 0x1554137868a80432ae4345401f8566294c00f82b6803305b415680190fea1fc420387e880330ab438680210032155411a826f0eed008630680010e6a19b43af40198ada156415f8ab900420064549483390661e9420387a29067104c20588328feb104c205894c8e1b0afc122845f02da101438687ed88720ac453e84bc8f131fb420387f48ef706a413447379086102c3d7470d82da1cdc1228ab90e191cde1228a8080432ae453882bf08be15340108a928e1b25cc20587fe8e17391412b411186660442384c0010e0d1b360da86cc884f0484213401f803e3712366c34709851a5642981651125168e0af81b283cb079425ec3ad08d72b2c226428f85d20ca2132c4530979079600f81c882db07940b6824504960994366828e84cb05b41258245046a0794132846b1532114c40d85650da20f2434b446b88a621642b28c670d2e1ad41e6c3c90d550996366816c847b03d45ce416d847a079455c846b02da0994147c77b110509960b6846b15720afc22f8453051e203c386826514fd0a3e14788590e6e05941328ab307990a3e63386b50cfa187c6f7874f10dd05b653882bf08be0a3c2bb8e090dfa296c0b6446b8aba295a132c43904a715d434a423d957208f40f282530e96212c4c58ab51109094e55c823d03ca094c132888314ba2122132c2650b0e1ad433e8def10690996229822308d6099421c86fd10de216418085650d2d099643b85630b021aec35f85b10c7a148c27784f104ca2202235c165018509962b987090b39094e0f28ab9047a21a44988789105908f60f28ab9047908fe54e8264847b094c11e898b119e21242358930847b094c15f845f107a08f44688c670d6a19f46f78956847b114c12a88cd0e161c3c40d856518ce2ac435a869706060bfc1e486ab047a08fc2d18d6c919b0afc235873710aa157c2b08ab3119a10e41588ac290ab160454f86be88d7088c235483d915215942c086b50cfa37bc48a4725876a2482235ccfb18cd100e17d806684a70b446b88a6283cb0794392846b03df092c12282530a9e155415f8439199e35c4169879d0202100c37081ee88d7092c122855504de2634443845312e60ed4235479d802a03a46ea472584961c94156c2ad1ae11c96392854914ae09142aa826f110624c4424898b12aa1e3e0b2822306022a2c23a47258496091411a855504de114c3bb883d10361c9441a47779532114c43b885910de1c961da856b197637ba327c4f10c9d1b362aa826f886a1b520f2c1e504dd11ce070847283cb10e45418d710dfa0ab44c684391ae21bf41568a8303ca1a2e426888711a625640b2823706021e720f2c4391ae21bf41568ccf09de2a0c2ae8855126a21344ac822303ca37ba330c223151e148a241c4e5057e0484241801f14a5120e15f81210e4a0acc15b84331b890b3e16782f9857e117c0908a53003e02b41a78433086d09be5408ab9126a2634426897308a60ed417c85430abe15dc2b9885511a6262411184f10a461a7c35086a70d561a2c31e848704de0b6217ccab912e60ed44c684530f1e29c415f845f14c611ac443855d0eee2a4c01084830aae2abc16982f9085210ec53986cd02a62af413482fb01b21982540cab914e20afc22f85590ada2a4c0108a8100330afc2ac856d09060b4c00c85568cc325cc46986610ffd2abe15f82b1075a106c2264a5b85a614342ce446b91a62abc52d40198ab22ae415f845f05f22b34235801906162b02158c2d3056208642d04acd95862b2e21d80ac958737d42cd42f985da0be455e448389061672560cabd14f20d62010c2bf0a9a0f1401082ed05ee2af4534c2d314d20ac255ec3ad157704a41b843ad875a02b255cc2bf156f117c09082b314a60b4c00f8a9701591dee467877b109114e629c847083af118c0eb4ab582ca0f32061c0c308e129fe40d883d076a1b423cec79d14fd0dae168857706d52ace2b1856511812a760b78179005d0ef61de8db694972a7462f499d8c7e170a061c6810185215652b898e8eef039c0bc82688da3159452543cd8eee0f341e786d0856b239442a899d046e05946a68257058e188c15a8613036a076a558c58118de373252bc4e512f919b60b2823708a60ed455843e784b219b41f3436b8496295c1b54a8b8d0a19f431e869f05b22a2c2914a71857e00a45384ab18ad634243994aaf8ad608dc6844aad810e3432330c0f50cc12aa611b80e104b12a9e00883870caa0d22552c04f1a792a7e31e83b28c23114c25f41df82ca18440ef4a9d9b9a18543424a9b846e2a660b28de0951f2a3c16c4a9788820d3c212436185a6328c10c8360952b03840b284729527294c15b8029005a0f140ac4a9188520f9a547c5b10c752a362b9859c951713bc1638ca28de30ef43784a8980021db2543c3bd0aad2a16111852288b7156c22d8db4950710fc5724a8180021d82535ca6b0b0529ee2b084551c6e32ca2d9c5b307a91bae00086ea88bf020c0128a5282e3117c0b8847a94f30e641cd875894ef115427884be94eb0acc15a808504a129ce15f8251005e29c608e8a5294c70afc531811d057e040c147425184a2094c0174a6f8aca158c453499d933a088c42a4a6d841a0722534c2190b390a3e12582d10aee295c14744838562120c2ab4a67873e0c92310c55b09d225f2308c6210c21298e12582d10565)) (q (ReplayFast.packedGroup 6 0x9b45778d8715e10a16328805d15f202e401b806f0b6e190c663828515ea07ec0a28b67030a2c2c13683a107362c245818b8d14c204fc09d83d715de36cc57842858ca22be405c803700de16dc321837905ee11f40cb8b0b07420e6c5848b0300fe29841eb83e115de2b8c54e828515e22bf409c8b4e85ef343c581839b05ee2c2a5bcc10515dd2dd653083d716ea0f741f08b0716ef111c5844b7595de2dce081801700e92dc605b806e8ca30cdc1978a470baa2bfa27dc1d304510a061408afa85ef0cdc328427d87320bda0f4c27d15f50536155814d042e07840f482330972144c28e84fb1615098e03e826296df36ac5784b6d96ce2d925b5c481071633742ff831b16d3003c0094b678172082419b84568c13074c304461786b62bfa27ec41f1921050e0fd805b0d86175c71486170286052c33a8af303a22bdc27e814d1b52326c25c82ab14a52d9652381a7834e2bea301caef1aee180a328c37d0ca207fc28f837d0a0129ce5af8afa8ca3194432d8a72832f2be40ff80b9066e115c57a8b65032e2bea5b2caf9066e0df405c8af3006e01bc2e0865f14e52d8e0cf8afa96c301d45234b5f820203340838af10272149c57e4b5b8b322c2a5abc01316012d560d88afa96a3082c1c08325064e0f5c1fb847d16120504280842f0ce61a62248c48105c60e2c18f448b8922122a5a7c1fd14e129fe05b8d1314fd2d3621d8d78965b2cb45204b4b809a2b925a3c2eb06152d160288d30968706dc11185b49683319c6508c628df3105437c46f5882a1bd216ec4ed05b91e160db85b48573021404182d105711916042808305761e12266c4cd0c8a171a59ecd331afa0dca59dca511bd910ce1a7843308412cde0428087189d2cd62ad85450a86156425b819d09512cce19b89f4966312a425b4b2f817a04fc07c4b2d866e28e2595c0b7016a2852594c0bd01f52c9e2b28ce30e652c9629e8256963f01c458eccd114c12c6665d846e962b0cfc1a08a2c943308240fd8a1896230514587c1fb030d2c360d489ac95d704f438d4877816e21da1bbcd9306ed2ba62a4858f0146117c16b46b98aca1ae2573c5430b352b962ad8d2295c7040401481948fdf10543f744d389c211842694a6b88aa13c45354ae184462a2a525c1b7149510761f68c8285ef0bdc20e835895bf0b0c6ba45238446148c16c84ef1bbd2b7605a8cd4897b12f40174adb8a1e1d6256cc355086d20be417893f036e23aa56bc55b04bd2b563ac8d1f19452b466f7841114a12b3e1c08a72959b17f42e28d2895970a446ba4ac3810a086467744578716115a560c0af00dd16d663182c90b6914963e08524957b00dc0364ab9818203e2559c2070cf12abe019806c955b11f454fc145030d2a76066810295370e5c178832c8017002c549c00f0d85252626e89488a070e342814a8f80b2016c13c4a87808a06ca211c43508452a060638104914303847054539914214dc29c48a19142160a53fc37b07511cde15d82688ce315542a783fc85630ac439b442b885604642f5867086af0d5c210492188a61a04346892108e129ce05c8d1694e3015c68547ed82321fb40364a63810a08540564a6187060b9c18c415b8396071c0ad84d094b704fc6a0494988ba134a150c2a10c6d251e28284d28b4708842d148e5816a01ba36ac46111c9165e2a7854d02421b5415f85968307060c24342b382420afc15946c58716051436242a18c560a82054c0a9014e1384273851a854308e415047c18f82160a495c5530a960a2a2fbc37d0bed09d611d82c904e92486308815f036a07b2472c4e11b45237604a8d588eef0aec3bb48cd818e040a0ddc201037522be2408bb319b6062a362c4810d8a004a43bc33d007201b242cc6010b7a01ac0018186908715b42cd821f0bf120f61608da68fe315cc28c859c8e7b0b042c9473b90861fc42cd859f043e1cf439d80ad10861fc42cf859b043e0b5c1cd8437119d20ce10f80ac8fe320cc47187f1107a1684421c435119d20f639e873b0a1520ce2b688e5115e157c2a185830d7e18f41d988210feb13b463a46b98d72160a3f8c2c70ada2394457857311ba15d43f886b919651fc620488c688ff134c23f84a88d5302040438374897b12f435447ed8bd616e2251c4a30aad1f8602880e88f3b15f454345078a0e1e7429a41db836e076a3dfc4311b311e960e982d888bf020c04282b6823f047c22f453b877614ea3cec20d0426134a3c4c03f0b551dde12282668e3702f407c471982060a2a386c28b01a2155a354c57d0d511a2e072802e8cdb091c124802e897b0934127802e83cb007c0f24483812a0dca22fc3c30845007e20484150fad00660b68405003e0062205c409082a1fc20f7c7890826102c4a741e59256102c3f0401f857e092c22f8a6105a237dc10c81e4803305b420280190762113452b85490906150c1d884e5057e296c21d8aad1a36007a00cc01903de05b21aec411082a1e8a156c411082a1fa20f7c1ef080a0afc15684391ae229f416984bd056b008c3ce42ad855a0ac620484150f490ab620484150fe21ed454d87be83df0afc202824508be1fb455c841108122522010c35d0b2500660b6801900421c6c38c8405057e1cdc0f78439199e0bd41588cee804300640b682ad1065006638682bf0032008444b8947056a04844c640218042) (q (ReplayFast.packedGroup 6 0xa9a066c5ed0bfe052c1398184814302840688b0b043a2bd4066821915ee087c65a826d1ae2041a066c0a101a22c2c0668af1043e2bf410c8af7053a066c05d8191832217f2068c0a101a22be4106820f15ee2bd415785fd071a11f4665438d855e17f405080d115f2083c57a820d15ee052c5ab80a1015600ac19342af819a2bc405080d115f2084457e820d15ee0a740cd80bb032317ac08d40d181a22bd45aa8a4700ae033457880a104362bf410a8af7153e02ec0c884a30405034654f82af16120e3406841a7953e120471481a681a3066c02d80cd15e201ec04d8cdf19ba175c65c80d11602120400986c1001e09b418f83d7020d034605080ab01a2033c01589bf0d610cb62e78a7108fa00e45c242af80560abc1c0838b160a2c041fb8c78855f2a7c304819b00b60334578807b0136337c05080ab00560abc580848116d61b0419c826d1a762c1a157c3f70649066e05080ab019a2bc406880cf013600ac00e8023012e04ec09c8b0915fa356c5aa821b1616291c57a819b16022d3c22b419b937e0fdc0cd42818ca2115c523419b990a0cb2062c29b0b8d0286011801d015a066c57a828101422bdc1bc805b019a2bc403d809b018a2c041ce8397073e2c245818b0b027612ec2ec8659055d03160628b0503362bd414080a115ee0de402d80cd15e201ec04d850116160e841cd8b09160604ec2e8450182960de40668af10136005c00984810c0a098c326813b0a5e2c2417383991605031614080a115ee0de40628afd03362bd40668af10136008c1c88d5f07262c045858b09090204ec131428196aa291c05a84fc8143031457e80a115f609fc5af40a186f2066c57a805b019a2bc403d809b002e02842eb8cdf0bb217bc65c8cdd0cb20a045858501072e0e3c5808b0509022da4297c69b16c114060668af100f6026c1bc819b15ea016c05085ef0bb219641408b0b19be337405d801700522c0c28081cf0536171c584839d07262c0458284811a1e2d82280cb0306f201ec04d805b0bb2196425c82af86f20d2a140c379017600a41cf83a107362c045848b030b8e0b9c15740c583362bd402d80cd15e201ec067809b017600a41638139018a127428085ef03d20de41cf83a1073617645808b09160619642e382e7053a0a041a64501818a12740668af10272066c57a805b00f6026c00e80230142129e1bc80ac893f132c2ca8556893b00740118b87015a0e5458240c5819a2bc409c82c703362bd4067809b017600740118029161603145c380ad160a0e441c9838f16022c245818481093a1a6432b85030a5e0a0625c828115ed12762f78118818b2c2c0668af10272066c57a805b00f6026c24f84a30142337c3398cdd018a0f5c24e8b0109022a4c18f449d87ae0334578813900560fdc584842f1afa2c12062c0cd15e201ec04d813903362bd402d84a30bae19d401580c51612127424083291601127604d850309721272062c4a3005635cc580810703362bd424080cd15e201ec04d81390189128e06780cd071a0e2c1c38b0916022c0c6498a9a893f15cc24f449d819a2bc409c82c703362bd4067809b0052127224fc47d161603345788139058e066c57a80d1019e026c01489bf0aae118424ec28115ee098c06780cd00560e341c0838b16122c145808c9318f10a060e78e010391066e140819a891f127c2538556833703440678029033606520cbc19d032d0abe1a6829b16e907a6011801d0159066e4df81070af2123c2ab409b83ee0abc58580290136066c24a81948337026c0cd8af903fa07a2157c5010135082626f8d8c83c31274251409b803a008c57a820703f62bf457c809b0b4902762cc8b0881372bd41048b0b07362c0c1cf8b0105ce0e84584820115ee07ec57c820715fa027404d81f7017600a428981c9039e078414d82af15e62bc40a285c70bda004401b8608971f05045af827f15f9082e1c0820b19bd2e362498db09717084c6774b8999720a9a5c3c0b70c112e1663d8afe96a30cbc6b04abd87122c041c6838516162c0c178817c953f02d430441e983d22bf2187c30f15fd18265aa8a468c030fc420d451187160e341c38b0116121074581450183fe14020cdc19b15f514060ce8af889fb2be4190c1ad15f50636585851f070202e423e81f701560f5c1908aef00b204f40068af5042a2bdc66b86750a01003609e805904e6001c66f8ce90bfe00340c64007800e0024707443f8a3e02e40fb821b042e2bd457b8b6d15e6332c64784fa86430c845a843ff80fa052c701415396160e2c1c6838716022c24581815308c237020a9c43f192103f6577813f161204dc578847d07ae052c58380fd15fa084457c821f161615e405580a7014626fc1ff83210a2213f458184bb0c122bcc0a9802f01a61ac207ec1f7027a09cc0c68601191203f45b0451188fa06d405380a3137e12e4288846109a618244a4855715e619b4690404b88fa2c1c0fb804b00a6291c5798d77016e0d0455e85b7198e2e1457b8215153e2bd25c2caf308fa2e140c88af4970b051c100818696ff04045774b7987ae0f845bc4b7d87ee2c22114c51f04512dd625c81ce834f069c57944919766124430b8b02969f0cdc19c8b05088a2c1a571c2ed1b710bde0a281fb01720e841cd8b09160601fc1be805d0ca22dd43258cdd1972337c0c2813f0276) (ReplayFast.packedGroup 6 0x146c57b8af3097206e200bc2e902f9004e003800f87ae040a005c007004a0054013808716060e0c58084930149001e4df802b000e2c040078af101a60354005837907160e241c18b0b16122c0c20f849f06b1002e00e802300162c2400b801319022c2a009c01700162c2400e800f15e2349c58280071602004c57a80d101362d54140401781f6004c57a800716020284577809b0132005c5858481001a2bf4108821715f22bdc21f8ccb160a18143268490813302ac07d801315ea002c58480071602028457780bb012e2e1c54f8b0515f20ff4109820d01fe2c2c57b85e309022e2200bc0fb00262bd40508aef013602ec10f821915fa2bdc09e82731a29004e0508aef00162c240038b0100260f742238b0680272d545238013041e2be454f80a115de086c57e813d042a2bdc03e800b1612026c05d8647088e35da009c00b1612003c57880d501a60284577809b017600a44df80d101f6004c58581e1002e06541368ce9027a0262009c0130342291c0038197160103ee0038b0101422bbc1ee8b0700162dda06bcd0700d9004e0058b09003a008c00940d1803a008c5c38013815a0e4c582400b80162d8c57a400b80262be40038b0101f62c2c24080d101422bbc08b800b01ae09b413982d715f903460038b0101422bbc05d820d04222bdc57e827301a2296a08bc00f023a2bc2005c007160203ec585848101422bbc09f83e10136002a07dc01315f20284577813f000e2c041f0800f15e2026c05d8213093a005c674826d04e62bf408e82d6802f003c578802b005201f403f8af7002e2c0a009c0130c110336240800a80272a7c0508aef027e001c58083e1001e2bc404d802b0052002c2408b0b002601f403f8af71606086400bc39b099e073c091835880270284577809b027e2bec0038b0107c2003c57880d30176191c6748d7704da09cc2c48afd0532087c16b81a90e6d002e6ca800b063d003e009800f161600740118213093a005c05640998b322bf200bc00f16160284577813700f6001c580805901360de41cd83a1072a17645818b09160a193417383e10ca20c62009c00716020284577800f16162be40098b6315ea09cc57e859916120f8454f8137013601ec02c8b3901422bbc5b18af5002609cc57e800f1616001c58083890139004e009801d0046129c57c801715fa2a7c0078b0b01422bbc09b807b000e2c0404d80bb19d20f8404e401780262a7c0078b0b01422bbc09b807b000e2c0402c809b0052033467e80170132194c57b829b039e12e42678b0305ce0d32066c01d0046129a009c00f16162d8c57a80a115de04dc04d80bb043e086457e8af7053a033408d400f96c62bd40508aef026e001c580809b09020e2c007801315f22a7c08b8273071a2bf2009c00f000e2c045b18af501422bbc09b80bb041a084457b8afd053a09cc0c8852a801f001c5808b6315ea12040508aef0176007401180fb001e2e1c06b80ad160a09cc1c9838f15fa2c245818d370999003e0038b0107162d8c57a848101422bbc09b807b00b2026c2eb85d91972193408b814d15f2069c0098a47001e000c18f80f50d4505360508aef16c62bd457d800716020e2c09b809b00f601642eb8cb90902068c6ff8af2822f001c580838b01422bbc09b809b00f62d8c57a84810d8103ee0038b0107162d8c57a848101422bbc09b807b013609b436080d7800e2c040508aef017600740118b87015a2c141c9838f1612177c581409981422bbc03d81370176026c02c8116802f0284577807b026e02ec04d80591989001e07d82af01422bbc01589bf000e04fc09b8b0915e20e7406980d50d61001e0158023003a005c0508aef000e09cc57e809b01f611f404c838d04da123457c82d704a21a745828b8700b2098c57b8dab15e2035c03d83bf0d86175c0a2867515e60534192448d81f6123424d84a1073e026c04c847d01422bbc003827315fa0e34136802b002e00740118029137e0b5c3568324891b026c54f809901f611f41318af701422bbc003827315fa0e341368b0b091a050c03d8b6e891b03ec24b848d1616001c136802b002e00740118029137e147c5828c790d5a0b5a1c6c211042e2be457b8a9f04c502663048379000e09b40508aef003a008c01480991aee144458584a515ea09cc4198afc8133026404f837901f611f40508aef013602ec015832507ae0e3407c448f95fa371457b43fd81422bbc00e80231a3e2bf468c827315e903ee01580fb064d066e28f8b5a81f7001c13680a115de00ac01480ab032a2bd41398afd15f6149c194400781422bbc04d80bb0056001c1bc839d072e0e445848b03160a04fc03f8b8719d20f5c1948007073a2c240508aef06f204fc1c88b05170e026c1cb8b0300fe01642eb8cb908fa12640c58af4800f18240038b050896066c57c8a9f00560c9c23e8325077e3234050809b07fa35dc07d838d99122164157c49915e9001e5aa8a47000e066c57c400780560c940038b0907da2c1c05080fb191235dc1a085bd055d001e5c3802b064e11f419283bf07ae0284577809b017626fc09f837f19d201ec0038af115ea034c24742af953e01ca0f4c1e900dd0a9e47281e98006061207dc0a115de02ec1eb83ed1aee03ea0cdc0a115de02ec01581e9041e08441068af515fa2bdc192832707ae11f43ad80d18bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc6638cb5030a062c57b800308fa021454d8d39015a2c0c57f821901f62c2a025c03900262c140078b0116aa291c00e8d9115fd00e60098b05001e2c040328b55148e13f45b18af5153e00e457e8dc515ee01a423e8ccb198e16dc02583f1160e034c6a3404b96aa291c5b18af500262c140078b0100ca00e457e8dc515ee01a423e8ccb198e16dc00e8aff004a2bbc09b813f15e22c2404183f307da02b402580fc80d300e457e802500262c140078b0116aa291c27e806915de04fc58483ed160e31ec050406980262c14005800f16022d8c57a84fd153e2d5452383f1160e0d040688068807300940078b01027a050406a402580262c14005800f1602019427e8b6315ea07ec5aa8a47153e001c0128af701322bfc01c833d003a29c42db807f0012331c5818185072e09b46e2809b15f902660078b0105d2009457b808500262c140078b0100ca13f404c83271b8a02b41928afd0432063204cc013160a002c0078b0109fa2d8c57a8a9f073e0e5c5858b030a3e01fc04c832908fa02740a18afc81330f5c27e8b6315ea07ec54f8b55148e015c005800f16020e5c581807f0bb218cc0098b05073a10bc584402580262c14005800f160213f45b18af503f62d545238a9f00ae01f41318cd719be11f433a85bb003a2bfc1748d331bf22c0c58584bb0a3e13fa00ec039067a2dc2009c01d001e2c041c8806516aa291c27e8b6315ea2a7c01280991b8a2bdc04f847d18fa2bfc01c80130caa16ec2ff806b01e232d2009c00f16020e4404f847d064e0b840098b031616019401280991b8a2bdc25d800b0699027e0098b031616003c580839100ca009404c8dc515ee12ec5b18af50016332c2fe8653069500960098b0300fe003c58083910016019427e8b6315ea07ec54f802504c60274247402589fa2d8c57a81fb153e004c581807f16aa291c005800f16020e44196847d004a112c583409d801613f45b18af503f62a7c00386c104da026e1398b7e81332bf40a080cc8027003c5808d3308fa004c57e800f1602320c00584fd153e2d8c57a81fb07ae003457783f505e20e444df86b1000e040413d8afa8027003c58082f10722002c0328b55148e13f45b18af5153e371457b8c791a6611f41ad8ccb07fe2bfc66380390b6e239419f8b0707e21074577813f1611002e0078b010016004c58583870135004e0078b0100ca002c585838716060de427e8b6315ea07ec54f8b55148e004c04e809915fa37140a98c8280172af458484fd16c62bd40fd8a9f16aa291c009809d01322bf40078b0100ca002c6ad409d813a2c241bf8180813b1444585800f171a2c02039c4930655004e0078b01000e040c1fb8abd1611003e0038013013e003a009c007023609b45bf807316aa291c27e8b6315ea07ec0098b05013a2a7c165813f169e2c22078c26d000e03c45bf411b80e6004c5828b55148e13f454f8b6315ea07ec04e801d16160b2c1998aff023604744578dbe823b001c1eb80f30239046e5b18af500262c1404e8b55148e13f40fd818b198e16dc302864d00e62a7c003806b000a0c7c1eb810315de04fc066c449161101ce003800f80e6003c066409d89020272066c0cd0706046c58140cd80262c1427e8b6315ea07ec54f80cd0139046e0098b0516aa291c08d83330c2d046e0098b0509fa2d8c57a81fb16aa291c54f8457013901ce0098b0500e6027600e8b0a80e72d5452384fd16c62bd45778013160a07ec54f84570716033419c83e1160e11145844013861a13f45b18af503f62d545238a9f16ce004c19b837d1616027457b8085043202b40308aef02361b3c02b867919be29c42e985b70bfe000c03980f50309046e09e814b15f902765b18af516aa291c27e8b6716160c34009811b15fa087c091814b15de35940418af1027602720a5c13f0139048e5b18af5029601f41be8b55148e0cdc27e81fb153e015c003867919be174c2db85ff07ae01cc0c280f50239046e5b18af5029601f41be8b55148e0cdc27e81fb153e015c003811b19be174c2ff83d7030a09cc08ec10315dd046e1be8b55148e0cdc27e8b6315ea07ec003813d15de046c0c28605198e16dc472800502060f5c6c1411b827a2bbc1368a7281ff03fc57d411783f213ea07fcb8f027e2bba07dc33d14fe0b945b884f10b6e18fc1a640d596fa2bba052c37d065e1642009cb0115ea004c57980d516162d9c304401383f601745c38379000e2db4585839b07422c0c584807f05ce194400985d70cf2337c65c85b719ba0c645bc826d03d22d92009c007027e2bbc5aa8013148e2984325864d1972170405281e881ab088405582f7050a291a069c405000e35dc6768afa81a307ec54f80070b7617fc03982a71aee0296136810081432bfc01c8341033629fc04dcd3316050266577813d0c05009619c833f160231f457f402388ba11ea00ec32115f22bec2258b07153e14a41ca802301322bdc2db8607004a2bd410e801c81332d545238395000e26fc202809900e601bc6bb8031007200dc0808aff15e60a0c13d84791ab9026619f833915fe2c042498c7a804b001c6638ccb196a11f4136810115de09cc57e821f0a3612e40dd402396aa291c2948395010a08645618d6500ca00045778b0108962c1c6bb83dd00e633445308b0305de11f41ad830e803b018c24a8a630332) (ReplayFast.packedGroup 6 0x333c2c984ef01522a143844069814e0a5c20d40658aea106a030c063014e000402f80650532018420d857d0ec210c46f540658b12029a031c00100ca11f402f8405014e000436f84ad035a018c3b685870d7616c41fe806909de2a1400086db0eca1c1c16284ed124101a60008069199e1d7a034c27b00bf029c00086df029e123c0d6876d0ed206a4032805f07460ffc3af85630a4a088c2464065895e1dba02fc001029e018c02f83ff0ebd018e255876880bf15fc247805f096e0ff436d405f814e158c2c186b50cfa06b40a7800100ca018c02f86eb0eca103c6e6869700d213cc1f982e306361b143268aab17fe170400e40698b061afc31e84030b061ad434780010eca1c1c34b806904c9123e0a78001095a1da222bc1ad087d053e22b814f014e00043708765052e0a540d681a90c1a1cd411b8c5d02ca123621f870688af053c25986e0829f053c54480a7000215842c186bf0c7a06b420184570e0d100e1d986de829f053c00084b10ec9053e000814f080611e43b6448385921e94631447989ca33fa201c40300021db43068a5d0e0e0ec4715414f8a3a11b42bf814e88eb158427880f288af06a421fc2c5012a0a1e27681f4812f025c03640a7814e1b8436f86eb00021054143873518ce10fc35f860d0c7a157416180d50e120ecc078876c850f018c03082a7050d10fe2b285850d6a187c031805f046e095c2d186d6814f029c703857100c2018c14582350002156425984af0eca1c743b48c5d02ca1fd438340a7895e12cc25a85590dbe029c031805f00022a2439a87690eca10fc0d9823305ba11062b68c7f088e053221fc15f0cf61a1431287330c1a05cc5708708885f0e8c292440d89ce026a1ffc43914f90ff6032806308c2143c07641c58aaa0f040e282b6822715ac4a740b58dae02d408943f787ee2c8c05c8b1a87ef02c40598c0a83b718540ed43f398a2147c60c43df8f3a12f21e1c55707830f0c1e0802e87b7167c69a844c83a7160c35a868f01e6074c25f43bf8ac229aa12dc10904b50ea604283de873f0f6c09e43978ac22cea1caccb31b3a29da1c7c2911b590e364508dbc871715dc21a859e8543045415043858a1e3632150c2a105b50d662ba843902990d2e16486b88693014c6ab432d80f60e1459c4157833a055c0f543278a1e370200cc46d003105b6236816c86430e0c713431986fa2d42187c0af155d0c360198ac085ef136c4a3424f849e1c32178c563081901562b0805485df02c466942ab89b6141a0f7c21d03dd09361268a5882a3320c0ea8372827b04dc55c409d80b204f42eb404f80c202140a880c7009e00bc10b8c9b1b3e0aac660809d02050b867108c2a85970b2414242af858e09da14ec4411af10a1611d827683730a140dc40f394ca160a077c0f301de330a140c55b1c2506e6394872b053a225c42183ad03720a7444b841910f61d64277887305020a7444b88430e521cac0564281832229e4447856706260abc445845106020a0433b846e855f13a41b78ad706e50a7614e887b1ae20b1c0dc84050e9a21b2153c2c70e990a760dc827b87ae15fc20d41b990da11341d1827b03721134394872b1a6a0a743ac8896853b1cac394844d1a6a166c2af86a51b4908f6207823c837322542fc859f0b42225c2af84ef037109ee13d83b109ca1ca4395850b0b36168429a85430aee084452b82d6850704543df427b896a225c13d840910f610c4441427b896a225c13d86b50cfa12c4256888b10e60a0c4474285886a220a141c4510f350a06228848484f710e4112887a84e710d43ac4263861601341b9421388e2375c109425b80f2015c0578e3284a315dc38c421d8822105420487e2843701441854215838a0572109c23904b507a63c1867a83c30a4c6ba41d78b62297a0e3c4df12f9008e26e8022837708ec35541b98f8214820d3c37d075103ee0b280fa8347059433e861f164a11c20cdc6111ba61a420cbc4510ace15020cac2390e1506462b9843b031b145c2cd4007870e001a0c5c0510db20c2a0c2c21b05ad060607380e503ad05d60288d5c82a715cc2cf414d9a0a167a0a5c3850691050e0db8a76824712fc6e7829e823b0a5c41e411b89b61384119411989be38b207fca5108e9023e01681c7039a086404740fd86aa35aa07dc67d0c3e37c423840f189ca164a068c4e702ea1b4a066c5050b3902860508ccf0ac61594460855f0b3a166c21d82d501a102860508509019a1d2a06ac4ed0135034e16081731595033628b8519019a1d5c3a980ac819b14642778563019a0e8c29086a70c7a36946b887730eea0eb2066c5170a32158c066843901a31dcc3ba80ac819b157c2cf844d058e10143a640a18ac615844b68d71058e24bc4a984110e99027e043839901590276233879c8137157439e409989e21482034c2fb068e2372025c23711421ad4634403986aa135a012c4ed0905004e1bf81410cf1003e2748d42800b0dfc05981190be617bc32c85c906920014046400b842614b4119400785ca2bb2001c00f16020094001839d01fe2c22001c00f160213f45b18af5004a000c577813d15fa04dc578808300ca04fc5848d5b1616004c582851f1b8a2bdc0fd8a9f009616fc30d84fb15f606a457940038072004c582800b001e2c0403284fd16c62bd40fd8b55148e001c082826d0096)) (q (ReplayFast.packedGroup 6 0x21e44308455014d024e162809301a1132e2b084ca84d709ac0bc816f09a90a760dc81650dee33cc451426b8586360413580e7053913561618265053a099a266c4b1003d132e2b18565118912fe4ca88d9109e2424253893a824b049425ec435029912ee2b9857f1302106c1f944a7836e2d02252c85b0f86038437643db98ce0f6c37b44a395060d62250c565046e3762140c2c50501127e16a850d1bed12760bd8aca893709941c743af875e02b224bc4090fdd12562778df682b7056c26a449185aa02b2247c24304fe040c0638266891b102420a87b4887b10e421e447f849e1c62029c3b1087e00947158053168d11ae0b9843e81531054054445f8f2a06e20e6c4150f7905660ac81cc888706dc308443d8782166a219c22d01590ffe22180ac831b15d4221818c87d31ccc1efc15f05bd0f6e35f815f0c7a0b7a1e4c16503290f1e16a87f080d315ac03442df85be10fa0e2c2c50791000600081c4875300041d443c380020f0a1e0c00107b50eb600083de872f000468e409f8002027a0c0c00103010e360008ae286ef00045c5434f800220ca16ec00115a90a76000866c84e700041d64253800229d2109c0011b8907a600085f083cf00046c941238002142a08ac0011ab502b600080ac805f0004017411382262eb202ac0010ada10e420c83c0803f015400f855901f6007c2ac8951086a09bc56c82dd1086155417c41138b122e6202ac055003e2a0c21c8d710dfa0b1c48a89590d7222d202ac00100aa007c15f80fb0a92150c22f8a69075a03f620d800108d503ee16e81c70031015600f82bf12a210d42cb812104de2b641f4859b0aaa31dc10c82f8803f007c25a805501f6007a066c4e50a0a0d5407e811902b6152c10b80cc81f710d407d841b0ed503ee0008bbf086a094a00fc01f00aa0a741bb80fb003e01542b683f3086a167c1638419108609cc2ac81e90fea0d3c41c88750472059454c8ca712ca04541aa842481f701540f4801f053a0ddc2b6843507e6106413988430ab20d3c2ac843504e613bc2b6859f058e1fd407d87d51056048c4328451042503ee08987b30f4605941118a8503ce1a7c1e980fa82270b1c089434f886a047c161814d00022efc31a8243075a05d41288495069d0dde00f856d00aa16241f941239056219448c823915b6246c22981b70245044e330811310150a762b684350b3e0b1c13984ef0ab2257448b87f50cc220da089c2390719007e0f48055053a007c00084350ee20ddc48f88bf04760b241cb883b078e259c22981b70226048c1da84ef199e253a1e3c43506aa0ffc38a8425007215346d5859e8227114c0db8112872f10d43fa854302990d2e16c81b5044207c2171c4530375007e02a81e905c6101420483f30aee15d400f834b11650b8e02a829d072e0b8c20083f2872f00045df84350abe15842b1831b0b3e087c1cb819101590e5e000894b087a02b2171c2e3177e10d42078001177e15dc18d84350b3e087c1d685810d6a19f41a782fb167638946cd8960869f325c28d834f15762a5a171cbbf086a103c171429d800207a402a8767086a0a741bbc57707e6167c16a80ad087a106a14ec95f122e0d2c45b41e986ee07a402a80010ada0a743a08435108602b21bbc8f703d201544738559086a09cc2fc84ef058e1fd41e341e991e201540f488f9086600042bb829d09ca0ec41cb831b05f614341bb4433886a1e7c171876a872f10d418d83f30f3e141420288f3072e23d20f4c00111e223e43a0805503d2217c52e8539104a057c2768095058a07d463b822d086602b20f4c8e711ee23e402a81e9113a15dc21a831b0b3e035427782c7078f198441241e98aca160c35f863d01aa0ecc412405583d212d402a41e980aa07a41e3847912a22564437883501422ad44aa43c7800237441d884e50a0a14d41e3843b1a3911a6230847e878f1414695859b0aee371a0f4c0550762139404a802504621c046758ce483b70664128405580aa23bc0ed829f12a2255c48a886f106a08e40b2822303d222d41c2c2c91a9907a60b287e501c22a640f4895512a606441e3429f8ab21fd20edc0d512a2255c48a88350446076c45a878512aa0a4e26f8cfe83b7088c121829319fe360426f815f12aa076c6e6411384760a7c091862d09de1a4c667811280ab0154477895112ae256448a895508d222d4050848d10de0b0c3f28415070a2ac2246c2390d2e0f4c65643c989da02540f9438582be2b2a02ac4df12a223bc4ab8959122a11a445a805512a60e141a883c78002143c3b18df705aa02b202ac05507920f1c7128c6f1965015667f886f04720152234c2c90aca160c35a86bf0c5618f463182d9036a088411181f11069076e0ed8684886310e4207c0010ae619940c888330b3d084e0b280e10425100e230850f09b10f061ed8cce84c7098c64b435780020f041ab802e87ff10d42a8854b0842132c18d43fd800211a21f9c001086a2efc1ed831a87cf143c36a431b886a166a11fc001047d0b8e20d85751b32361c6f5427b8ae6054c2cd82c709de0a7c29e84be84cb0004073868a829f115432740a981c232c2053c3b5037501a607a823707cd018e2788a8480c30afc71e405f83520e92000c0610aba0b0c078805f014e0004031806105860a5c3b784050dbe0a4439a8c670d7616c42ae876d00d2) (q (ReplayFast.packedGroup 6 0x12e45c881700c622f201bc4ab099612c423685870d761a1c0bb84eb006e23240bf88c4806f161c35d86870996012c2bf841b1792074401b80dd858a10f201bc1af033a2b1c5f48037028a05ac2fa8cc703122d4c22a84f905e1012e22c88b8804b02642c386bf0c7a1ad433e8009004a037400f8def020a012a06ec0090b0e1ad430f867d0afe106c14c8a23003e37bc52b84a4804b161c35a868f0cfa15fc20d82990012007c6f7885b0f86230c07088a10ac61abc5ae853d02be062c0e2400980120094068c2c30c61029e0aa8174804b002407f8025012715fc25b40098afe106c04c80090956009404980a701a215fc14c8c6703d6319c35d8687085608f411040d198ce1ad4315861f046e329455483cb14f61eac3fc83f3167e165c3e840a798ce1aec2d886b50c3e159413c845508ae1b441e58ca4812702640048c670d7e18f40bb82de801315fc20d8099004a319c35a861f0aca12dc00f8ad10126029c39980091949029e068887e812700942bf8311096d00962588093004a03fc2ae809918ce1acc33586270d761a1c35a862b0aca1394266897d15a20b2c06f846e81271034012c09918ce1ad42b2857f08360a6451184b1095a0094272897d003e2b4405384a101b900962bf841b053212c45118093058a352c7158b470049056646488c500c62062088c8d9103a018c46a41058766207202fc05f0eed037663386b50c561ea459f8a570f9d026653785810d6a19f404c88a51bde22ac25588a5114e29bc2c086bb0d0e22b40a784b1116102662bf8a6f0b021ad420d867d013203fc14c84ab003e037411e8def124503766f787da813315fc53785810d6a106c35d85b10d0e19f406e8913124a37bc22a8923030609540bd84b1125202642788169090a2f2419b81b11541037653785810d6619ac35d868701ba1f743ea80df876a11540218313091209c411540dd94de160435986b503a615742bf841b0d7a179c33586270cc603d411e81ad033e06a411384b708da0ed4115805d08c60a8c48c82c3087e044406c80dd01be0e9413488eb105e155411a854f04920a1413b8159020a2dea088c11107a9118e12a8a6f0b021aec2d886870d6a115418981bb123a239c0b483a515022e02113c4b101ea1604359866b0d6a19f41158227123237bc49b42278626007a0e9c57f08360a6411e87dd0f620ed423141838fae1284433416988aa060c1df84f108ea02640a381d30172089c30c816888df20fc59f88fc88c711544a0431788aa13dc18b84848307115427c818288b305fc45e44579016018c43a42218b621a1c43e8063044107ae35f863d03d509e615188710fce252c35a861f0d661ccc13c8ca4859720044ba82cb120d10f60f681f518c22a1a217c97b100e0b2c486442b8f72053c3da4221901a053c40941eb91220ecc408417f88aa0efc2788475036a121c11081eb02fe2a1a1f5c8d911aa235c0a788c287b72efc26c43b98aea10f2077c05901dd081e09d842a801b081c0064005827600120a7c567029d0c4607f857f083612ac18882370b0e1ad41f583b907b622843ed43eb846e161c35a83db078322843ef43118b0e1ad4347867d0afe0a640dc83110f6e21e411ec107047909762c386b30c4e297412e88308773161c35a868f0cfa0c462298ded01b7373417d815f0389022646b8a5d1041002623e80090d7e18f435986b50c1e022406d8279100a15cc27d42798082189c11b8a8f0771036e3bc879881130ecc4bc40098f5220fc02086b30c4e08dc54786b50d1e036c07a827704f200242608dff011205aa0e2c1c50d9a237212ec7ad02da208442082cb105109660dc85870d6a187c33e83c104ba18e412c815f11ae238c29e816d08de0bec188843e87831b9c0dc42e3837218e439d428b882a10443ea41cf881210543e540ff81fe05cc0e7845702a9079e110842e82bb063c0ae41cf81fe05e60b9845702eb05cc41e8247038a10fc11681ce81ff12ac25680ff048615ec148819305120a2c1718459048615ec14881930516333c21c83eb07820fcc3c640ff85c603fc26a817909aa15cc25e817482f305b425d4175931624cc4688903094e212a07fc17505c6007c208874b02be05e412280fe82f305e40af801f082215cc2ae8d5d08c505d621c8573058605d4122814c82eb10e42b9855d04d205d40f3814c88c70b8c3a581e701ff12fc18080fe85eb118c37842e385ea0b8c1488193048615cc245c28905161166161848e85eb0b8c12185730522064c1458ccf09de103c1f583f305ea0e8c29086a10d6e02842c043eb8aba0fac245440f8822007a171c2e3032209142b982bb14d2191405642e389e615cc00f857f043a106c1f982e3119e232c27e8a6f15a10b8e2b285810d6a1acc313866b081e116456882e3108913f6050881b0b0213ee35f863d0d7616c429144f38ae60d6427981e783220aec12286450ae629a4667855d04e6079c1b886c90776122a279c2450aba35740ba8179074911664b787fb059624c2207c8fb0f9a1d141da840e85c718ac59f872505c624b2207c0f51522103a0f4c2d303d1012e025888c837f063c0df43b981b609de31380f504ee09e40a28207030e17f42d38459077216a226cc435081d06fe0df815c89ab102420a87f28097012c46c40d18ae60fca025c805009625e2053c88910b6) (ReplayFast.packedGroup 6 0x3754017810d01a6099a017c17b09d200bc134410d85861dec1618631009e0a4c069c23501a6043449a814f11a60b24482414f876e0b6c31e8989032e25ca025c4e50a0a35a41d7804a821b24f4485899311b604344cb83b70ad208ec32e412583321c62086c8db132e242c59f885081ff10d409380ff0299034e21a811f0aaa153c06940ff8a9a108a069c1250845013e2ae804f01a60b0400484e10b25013e027817b01fe0a4456f40ff809e0024161855d09ba164a045c2ed0115013e23c804e818715dc1288c9f08fd013e0868243029e1574027857b03261df407f84610aae11fc1fa850f0951013e149810d029e013c15d836a809f053c0278015003609aa027c293009e0434121814f1b02057c06181690df2268437a4169821a013c121814f1b0205bc2bb84050aba09ac1d682f308720fe2061c57f039e102c24b81e50562292c26a404f821a090c0a7855d071e3604061857b03261df407f828908c2013c19340c382d20434121814f1b02057c1498577018624b4422858709f62602061c16b0a6e030a0b5c58115621ad433e867b130905a60868243029e36040b7838f01ca15740b481db0a761c446974169886a2efc08f826b005a006c1ab41618ae6143c2308a8d02c2333c25482d71906085c20141618a1e15cc0c2859c82b3137c2b9850f0412320c234414f85220436149800881db191407380e507fa0984122855d0ae6143c08682f3033e03b2090c4670ae6143c179819901d900062cb81210002155a088c465037d0436322826508c2063c10a408f88ce023c1a984d6820b0d7420987ae81eb37fc0c381fb184103be641832b098d037606e8aa281bf2fa40868b8281331d4404c40dd97c60cdc5f340db806a00cc00140a385c2028c7178ac481a305145668b0e816b36bc19587588133026461440a78966007a051ce19065e2afa04dce151869026656383331859024e2bb83f2811315dc18d40858ac62922040ccf3113d019e042808103e5018e22980db0d2d00be2a98249048e11ec1838309005d014e05b806c80970e5c29a4037814608ca012c4ab125d002601282ad0011009601b8025001210443de40378012105c0e68025809600dc2b28009004a160c35a862b00a610441ae8b3f0f922a0c3f24053843a002201bc0d5058a002420282b5006e0ee42464037806e0092025c415001100de2b285830d7e18f435a861f07d100961458009806e1cec0048053012600dc03180250012014c07f804b0b02128c050404b8096019c35a86bb0cfa16c40888dcd02be0222033c815116222b404c889a804b014c0b9802480c711e4029c0370012026c029404b82da012a029c8570f7603846ed88a91506226a025ca83119500de05380530fbe002401b804b1272024c25081b8809720c42b285810d6a187c33e816d11da0a7411d80ff127e389422883cc806f00dc02989450aca019c02580631271012e07f893f02e6160435a867d1c4a0bec21f81e71c5500de23c80370aca014c2c086bf0c7a1ad4315861f037208dc12b80b501a21d3c241804b0ab6138c4be8aa90fa5034655487ac816b06e455487de806f08c423582c50aca014c2c086b50c3e15fc0dc873302be12b401b405380a6029e2b285810d7e18f40048da51ae1026e1538d7080a7014c0048067012705ec044c5751ae210e40a6852702a9019e2b285810d6a187c00484a310d22aa43ec405380a6019c0048093011215942c086bf0c7a35c416384a305b226041118844811324ec04480ff126e0c541a38d2f125902660db839480cf11e42b285810d6a187c00480931ae20b1c3a68066812715942c086b50cfa37bc00f40538132014c07f809281331034029c00900a60b1404982b50861014e1188052811315942c086b50c3e019e3ed8aa910d500de14c823109ce10f2012c43f035a029a004c02500121cea012c02501a200da031c4eb013500de01280ff0996002401b806300ce132c2c086b50d7e18f404486b30cd6189c07a822b013205b44c8831312b5026600f8313085d0226315897b108225dc22880c3090605b447f40638b021ad449f8927127211441da81bb02da23b201bc02501fe002401b897b129a018c4bb40378012009407f803700cf1fa4403880300c70c040334037804a15fc20d80f502e610fc08381ad1739009600481b9004a00dc03187c5118e03842b183b5119e32bc65885b309d208d445182fb057e04840b88a5280c700240dc8037004a159411b85810d6a1afc30f83c10c7a12c4554880907661eb201bc009037200dc3e280e105c5009600481b9004a02240dc85650b021ad430f825d00972aa44014025801206e401280370f8a038412c40378012161c35f863d0d6a06e411b83c107be1b2a012c009037212b426585810d6a198c01288bb0f8a231c46b80e1076a0c041ea40258afe0a6425684e7046200240dc82370d96057c06e4009804a034401280ff09961604359866b0d761a1c35a867d001215fc20d8037003e37bc46188d5076a0f94214876a806f132c00f8ad107d50096004857f01320a642c386bb0b62009425584b1099600dc0ac804b016a21743e38063149d02d62c386bb0d0e053c42a881e80c70ed42c386bd0bce1acc33586bb0d0e1ad4331885d0f8e1cfc46f882301c2115418b82f1062605840b180b507aa13e411582fd01dd)))) (q (q (ReplayFast.packedGroup 6 0x1645c188cd07ae1efc010804717ce2a8c1a080dd07e22fa2010c0af00ae0014224844b06b62fac5f48be5004203245f181f70dde1a7202cc005026e0164224844b17d62fa41cf85dd0bd6344202cc0c1026e2a8c057805700f200145f380c70bb6016407c837d06f60f5c5f18c8317c9031e5518033015e359a02cc137000a176c2f486791992372c0fb82cd04da0a6c16b8bde807f00a42ea8be0805300a40578ce1154500a60148be919c200145518531019500a602c8b83007e00a4551403f807e001419f804680b3049c01f8bb5026e03040468d490b85011e18780af0d8d00a6063804701d1008619c8b1d061d0016000800517ce046c02c8aa301be2fa40878b49018e04c4500844917d600a45898033015e1f845f0814b00422f9208dc0050197112c5f34059800a2f9c024c44b0baa2f846708b4907a22fa2014c133000a2f9c5008d2c800b00140978b4900922a8c01a8029074603742fb8be280930114002402b87a22f82014c005008a0014014812f169100a6551802917c204240878b8317d20fc406781030056280408380c3067a0ca422d801e80530014500812f169204240878b8317d20fc4067810701863214147400582ba01245f0816900922f840ac815d026a2e0c02c8b13016628042ea8aa302122d24028802917be049c0988447176a164c5f580c106fe00141018be517b20bac264820d03c6094c0e540298422371c0008127057e1f842c980290196046c0b082b6826b2e0c500892b000215dc12785d50fc204d4551416981be1754551416183c629b20aec04917c21754551815d074603740b0415d82ba2c4c54e8bb5020602ec0248be118ae320c5f5800517c90576589804917c205a45a483a30baa2a8c0878be907e203740ae416980922f840008b4482b301245f085d500922f84551815902c32c4c0aec03316e216e42e285aa82b30e8c2ea80dd069206ca024cb1301660124197833d17c62a8c0d58075035e2f0400d8bdb03b234a40be85cb17da186c0ff822880932c4c0248aa3003a16e42e2878880932c4c03a801b009205645e0415b82062e0a0acc0b3035e2f6c69485cd0cbe2b3c5f6817d17c60df41d340e9800203a209ac1091691033e06783f1020503660aa8304812304240484019826a03644888159003104d606c8911057e31b4137898881b3056c4a1813511c20b2400080d9112504d60b582c702b60004449894301b304d406c8cf70c3a187c67386370696354209ac095058a0a8409a415b8002224c4a1885302c2264c34a8cf30c3e18dc0ad899b04460e1416c88e1058e05aa0adc001112605844c9869519e61874673885302d2056c4cc81b702ba0d946a8415b82d2127c2bb829b0a0a136c0ad859b0732012a0b4c001112605844c9869519e6187467386230d02214c4a188e118c62cfc0da899905ee113c238416182c2250c0b4885282df250c0b4c22302d20b1c16488e102d70e2c4c441698002224c4a182d90c6e18ac6a881b5036e266422e803913110586258899a82bb214c0db88930d2a066a0acc10d1311006631080191325052e172814b133a023205fc0bf040d055e0538969003e000443a815711ee12ac4b1856101521faa0abc621003d0556236801e82a306441e380ac829f02f41a140db81b601aa096c1fb16a5049619781a6824315c42c5411d9642295419b8b22823336bc195859a8137026c56440c38a9a030a088c69d095103fe0d5847a81fb115434440e788ba0462061c5510aaa11fa047c08f0221009e641815106e9005600a80270185034e06983b10afe00240698dd101ce03fc11780fc81a7034c236840e81a715fc000829901a6288c004811d09be25f40b040d3801215fc08e80d30835047623684b682230d5426f8262821b137c15f871f0e9103fe2828cce81db15dc027859b1bee10ec24840e789b633aa072c3e70219035627d880e81a7143c66740c982760cb2045c19902ad017e100860a809f1454017c513015900062ae802f009e091400082f50c8a017c1d2818104ca05740e181910159017e0278645035209aa000c02f0ae6013c12282bb0c8a157402f818101ce022c159800107860b4c0b7811105f1022e2ae804f005e15cc122805f0c8a06042ab80e501160f1439388dd0aba013c122802f0ae61c9c01682bb0c8a29a406981210191034e0278245057600bc2b98a690c8a055407680c9824a294a02fc05f009f00bc257802f01921574069804f077609346e1802f048615741de849a809f00bc06982430aba032414883bd009e1e4c13540d386b2032601784af005e03242bd824301fe064c24540c9805e032401780d502b212b402780d2821b143c2698a8d037a0b5a07fc29108f200bc161804f0aba164c67884ed01a603262b984bc805f00bc14b856f005e0a5c086877702aa05bc122811d057619142ae83610ada03fc64a80c9047e0e34393812584e604b41b840ff81fe04360178297058604341218571071e07840728124821b00bc14b844081870c2c354402f805e0aec2ae8c6b005e0914061804f021a0aec00c8ab71305043601780ff8aba0aec67840c3805e0aec318402f88f20b0c017849d096d00be1ac829302f21574017824305862b2c149849d05220664061402f809e0a4c23c802f01fe034e49a898f120a234c4268b43131900be02782930586) (ReplayFast.packedGroup 6 0x3c02d807900fa01dc0ee83bf05021c5a03bc4b100fe01f43d084550985019603882a300da1ad4347862b0002003c004807f00fa1e5c032845505a21254262407180da1ad4315800f00120004255879700ca0b4434784c109de2a32036c00f00d7161c10e840500ee0ee2032c4770e45018e315872107c61d0a01dc70307c61c1401d870e80c30004381400f80c615643fa800100da01842ac8065001e03ec008877e80cb0184032806a80c30afc030806d80221c82030c06b01c20184008874280d701e403e86e90dba1b941f1862f0c260db40ee86f309621bfa032c0e100c21c14318807900fa03840ef80610e8d018e008879080c31ce41f1405b80221d5202cc30b009a0a1a029c05b1565013e09180ad0b3a084429a403b821a00ea024c0330199011e01788988043051407a401187b62efc02385770042011c008808901260e6c697841a80632b4c1ea4011808e02245df804f177e015402380930aee0044225838b011210d437e84b50a36047c1cd8425084204ac09485550062361414a808b0e3100c621a80890aee004428d839b177e0154049811f02060de405a858907ee10d421085550ab210143188371003e17546ae809b023a00c404685c30c7e19bc216813f02260c845cb4047808e012418d854d0a86108c09580f08093011c5df8122808f011c02484350bf212da024cbbf086a01241a7821f073610dc16b4049886a1d6425b8047886a011c21284210a9a167c0a682a90c61011e0248047063501265df839b015a0044023c54d084604ac318404187f619c4249831c807f15b403240398ffe104c4ac403380660d5401c82bd04fa108a01cc41f057900ce272897d0a8e109a017c885005700ac01980e708ba00e410c8731005d00ce01984150f7100ce015803300770a04004824b059e0182019c0090b0e1ad4347862b10c606e40158281102606dc019887d1a5e0d1c261853d05060a92019c863037200ac1408813036e161c35a868f0c5621d40198085086a09ec448403389de0222015c72d0e5e2234019887d08120ed42b182250d6a1acc33e868f007606e401584531b9a018c18182ff0b52204c0b6814910c606dc2218241154e130a01dc88d01a61cc40764033911a055c20885870d6a19f46f7845f110900ae34b81b88053127c27283af0a6900860568011886a0c6c10f859e800b00140198be700222f8401f8aa3067e021a002c021169200fc5518035000a01c40148be500222f841728021169200fc5518035005616e2019c02917ca00445f082e5007e2a8c00280b7067a055470f4011807e2a8c00882e900660f5c0ea832517ce0de401d8be90682010201dc01105d200cc1eb832514ce0a3c50080bb0076033c08380c3190900ee008839d17d60f5c0ea8be706f211f45c1803b007e2a8c05b8bed00522f9403f8bd91bc6081448786750a0500ee008839d17d62e0c09f803f154602dc5f680ab00ae00a45f2807f00422d24002803b0b6e16ec2ed85e90416053c5ef826d1b560b5c0628bb4807700fc55180b700422d2401a800500d500ce019804700762c4a023ca0104bd00ce500801100522f9400b8bed070e00845a4836700662e0c62b8beb0b2602fc03d403386d22c4c019844917d500ce01f8aa3015e00845a48035000a04fc019871a8023011c024804717c62a8c04b8021169200d4008802917ca2f8c0028b1e808f00445f1802917ca00845a4800517ce011c530864d0b820164551803500a5016601d80c0808f00ec5898133025203742d68074808300845a48005006a02dc06b401187ae00440108b49000a01045518035008e02ec54e8bb5088e112c5f58be701ba04ec05b87ec808f2fa41eb8011020e04840f7404187ae2dcc008cbe31706011c00883dd17d2011402c8b1280232f8c0148be5002217743298320802300a45f28be317060b9c1c1804700422d2405e805d00fe001459480f7027a2bac1368beb176a2f7c0d58bc1008201b41a686550022051c6d58bd880db020c08a80291b56378a023cb8317c600a45f2802116920014551803500da027c0238a60813f2a8c5f180dd012f0ce4043c44b17d101ee0958bb480db01ec5518b8317c60f845f5806d08920372036c021169200d40148be517c600140438be7016e01b42db863f0641021e5f1802917ca00141b48321162619542dd830e80f700845a48aa3006a00a45f28be3000a379419086550b7601c2023c6490c9a32242e080970e3500ae32080d8805302cc589835f17ce00a40158c8317c500ae002804717c2031c55188770b82197c2db86430b7602dc02b8029014a00ac5c18a9d020e2ed403d8087027604e45f58bdf05aa027a043c37d008e2f840438cdf03ee02b41cd8bed09ea0492015c02b005202ec002804717c2031c55188770b6e176c07b844717d502ee0108b49017602f40ad4029808e2f8400280290b6e21dc0638aa280530f5c0238be10056190c2ed831917c60fb40148bea818f02cc060c045162502ce0158059889600ea023c36300b22c4a015c04716262fa40108b4906c600aa023c04717c201661ad803a808f2fa401083d1169100ee5f380b300422d2401d8005007e354c551403f8baa00845a483d317c100ce14685dc805300845a4800507ae0fc45978b82804300840978b12804300fc551803300522f840028127176a)) (q (ReplayFast.packedGroup 6 0x10c01e89b9009f285c51c8333145e0da44e78a2301a2067c504403d803e0034005804b135626bc4d981fd00ba0cc44d8835b06d226d44cf8383007a02c40ec85fb028211244dd404b803e002c2c785590b1a0cfc19c8a2b14260da40fa89cb008f07640824043934a27d419c89f8806f002c4d5833f142100c64e980d1000500be01f854309261672006c1a9005e28744d68349003e287c19c800c805f26b400f833f001b112c511400b805e00c4006858d004e2d2c64188dd006200342c68c83004e2d2c005836e806306b450f81ad003e0cdc51080310a660ddc59a400b8016003429980730a8636142ce400b8a66002c59a40318ab6163400a402f835a06bc4d64023879e2742006c031095a00c40118037033a00340218d850fe10036018801f035e06740d6802308fa0f5c51089ad000a02dc19b83411b0a287c5118a1b09260fc451289e307020032011c023006200bc574818d0865008e116803102a60ffc0d28022805f150c2a4802f0422083c314402f8062163c2ae8193003e011c15a80ad064606b40d7802e808f156c2c68015008715142a18377022100c6018803f8ab6156425b4031835e06b42c689ad0a66288400f833d066e287450f8d3316960dca017c9ad004b288419b8a1e8047163c2c68067006d007e00f84b3001200444ac4009801200c401182810afe000416282b502a212da004c023050200c42bf800901ca12da011c01100460094050802f0b06010c023803f0096034c422404b802202842c18a5d09f624b2023c0110002013a021c011115213ec40d403f802201242088009008602842c186b50c3e016c23686bf0c7a1acc313862b0972128472080e3008e209c01f882c808f004427d87d8805f00c40128001002201240508009097200bc46880631266212c593875d08da010c20881630d6a1acc35f89030c56189c31e803e8087156c26e897c804b008c01282bf049629a415c82d1010a02b2012c0810d6a187c01880110096011c03080251206262c67b8239079612ac0218986804b012c030804701021ad430f8011010633dc11c80250092212420883cb14f612ac42340258d6a1a3c008802309f624c40a1802481070044011882709f623a2030c04b00bf2cdc076404b80620044011804700960204000892d00c613ec4224047810200c4008857f00460004023804f81aa21a2025c0810d6a187c00881a3104e33dc07087a68063008c0258b4d001235a4018404b9ba2127c0118b4d015900c626f83b1009d008e0118031002200042b688868063008c0088577000200c4069887e8063157c2b68575043a008c25885850d7e18f40088001008e0a0443483b3101d008e04484b9002215dc2ba855f0a86008c018846d0962012c0e3821d00be160435a86b30d7e18ac313863d00c2020c47480a90fb1020e04183b31035020e31c80e3007e0ecc41340619096240c46884831265017e2c086b50c3e0182025c2810063008c00885770aea034c4b580230aee004406988cb004610242a185770112157c00880d30062089435f863d0d66189c35a862b09721bdc04181c7120200fe5a0848300be09d2018c0111259008e02580890ada15d400883b70aee15cc2a580ef005607bc01f80e10062008c17d83d50cd2189455488d28063057c01882fb010e06a404c8048809702242a584010a0a136c26883b106a20aac02540898ada15d42b98577002200241db808b011a0064044855f003e260c1808b19046e234a046c00900220004443408b896200442b6898f002215b40008887002215b42bb88d3002215b42ba89730ada15cc00c8011011613c44c6408b846e15b42b98019002215d41db855f0092263418980fc8113114422a8996810f137407f40858b3e0e842ce4059949a0162041c0e30c7100a62998529005101a611b8ca500d218742148627055e167a040c58300220282029c5450ab62cc2007c00f00a501fe007809c8027003c009407d801e38a203dc00f121d01e600785e4807700ec5114077896a0192038c37705b901b625987f6808315b42ac856f1ae2106421c8ccf04fe0104226406b80ca12cc4c040658092000403288850f1a015414f89711096101c0b284730ff90196032829f000201ac4078223000201241808a8b1c4a12bc440406b80920c04035806d0d061a1433386250f4e104c070853f07a901b602483011c4a12bc423406b8f1e0122032c29f00920004434882d0602059400088690ab2065407d88e88093012400f84b102ad018e442884b14ba2602024c0490502007a030c733010101260538959009220d448a8223003e018427780630b0616bc1638df7001213ec26e867e80c715840314061844602840794049906a24544778049014e256400f822300c2018e255895280c308e42b08cad079e1b5a02dccf3164e227a024c00110dd00ee1e789d68067321c1308aa4805700443ff400f801e00ac35a806a805700ac032807900fa00440008063038202540f881ad162d00ae01d80490c1e019402d800f00f201f4030836d03ba0004390802b00660ec4047406180c21c3c315806507c60434382403b8c56003c000803b00f2016c307807d03ba12c4008878a8093183c032805b00f201f438981dd0efe01243cc406580ca01c46cb86910d6e01b2038c0110f0d01960328071054601b435a868f0c1e) (q (ReplayFast.packedGroup 6 0xa002c007000615c412a804900d6088c2598295095e1e044bf8041000a1fdc08c80e106262d64604818b00e206bc0514007896a000e00480030002221c024802b00721fd44268007131e12c454a8982800f000c00387f5109a0004443802b01c2241467b86230d1a01240068983126a002c469805f131a050c255816e801b0c041e4400b84460b243c285b50dc60b644c681b5130618ec0eb8948800f000c07d8621130500162b7896a8007001c00284050006338401d4005801a005400980050016163400784450a69003e00280030a8615640074015802616341ec841d088a0dba009c00515cd003e0d08052801b000c0d88a22800b0014003c1b10005001600180070016283c2ad8559035612dc4f881a108fa001406880451391001e1d88003000e287c0be801b00e9001e001801f14420cbc2ea8a1c8007003c003801f001a0ce41a08003076228da007c007003e003400183b10016163429a80171629003600183b1000e007c001800b0b1a14d44db8335067626cc00b89b0800f003c4dc80191366007c00389b1065e112c4db4007801e26e4003855b068a003468089a2801b156c007800b1356000c2c6800d06d201341b18535136e0c2c0108b0d004626944da837b001626ac00380030a3a004c00a89a9022e166430d807f135d00560168003043214140e44013800e002c2c7858d075207b2006c00f001626ac001851d133e00344de81ff05de2c344d2400d933e156c00589ab000614742c7858d0a520dcc1758a4d00b2269417781fb03f2269c00689a8801f001c005855b0026005400c8a17145e2d2c1748c57139e086c52689eb13ba003c4fc4019800e000c005858d07da11140398534802b004c00f833d002a0ec40014015800e000c005858d0a6a2e345204013802628e422380068027156c2c68015003e001c19b84471482000c2948a45000e0e4c2a185490b1e156400480290b3a07a40c284ad1412120400c400780060ec4003400f83b20242003c007135a001c0188027134600744dc83f1136626dc001800f13620cbc266400f800e009c4d189b713760dfc01080030a3a156c1a28ced075634944d7865b134e050400740078062009c00e80030016163429a851d0ab6015c5958033000e133419b833d005e0d1400b80251476284c676837f144e004c1d5400794820fc451b84cd14860e24510800b142a2cac2ad8333145a0d146928ced0202281c514826d00f217fc0968006805f28bc1f8802e806727a4085801f002e0cf44f240138cb607f40094031803a000c005858d0a6a15640398031003e156401a4027803a000c005858d0a6a156400f802700e600cc01ac41b165900ce013801d0ab200c620d89b8805f28ac51683371361009e2c6800b000612b4075810b1a6614d400b836e804707ec02d89a68043002c59580b913550076202844c800f06a44fb4003803e0074010855b0ab2000c4d380071362008c4d284b7028a11f458780d10bfa267c3298b4b06c626cc19089b48047000c586400780062c340038003136e0cbc4d9855b0ab212dc24989bd070211f419d89b9003a02e401089a7134a00f403e89a3027e111c4dd4003803a0084003800b0ab615645958003140e008c5168b150666290451b84b708fa28840d4803d13ee27a458880d1198e27342db8cd5021204bc4ed4023800e000c0118a370672290401381a91441009e2ad8559000e12dc23e8023146e0084503801d13ee2c440688605139a19341b18a3d05ce0e0c20d83d7063d008e2ad80070042281c00e858d05d22d2c5268b3d139a27dc23e80d080070074010833d066e000c5018a0516960d2400b89c513da282c0ff8dc880070cdc19e8003035228741a48a1e800700740fd8341067a0084003800b0ab615640d984b70006008c4f989f905d22d2c00b83d9007a086c4e189fd13f6277c4e88381027e096a001c47d03f60cdc1a0833d00162cac2ac8b110bfa17fc6638cb90b8a16dc66a8003188a28bc249841b007a28cc1f689e5070201ec51840038ab615642ae8345031634a400189d9139628e408483630836279c51a83ef19da0dec51d8079144d000e2ae855b031616345a580270006273c1f881091381007601080070016156c2ac8a15135627fc595801d0b6e331c00f833d066e28445098349002e12dc4f78a1915590076005855b003a312c186806f13de271c01a89d5141e0254019401d80160074508855b0b1a0d0419b8a1714260ba45a5821b004e275406d83f102122782010c03f00b6001c24c819f0041008e59989f68043009400f400d899e059a003c02f001a002c2ad8559003e112c25b847d004226ac4dc89a5004626c419889b30722124c24c89bd134e2c4406885fd133e194c1af89b5000e084c4d44023934a26e400589ab003e163c2ac858d06d207d4023899e8043156c2ac800d089612dc23e801f008600844fc833f13e62b9402880228043156c2ac800d0896002c25b847d00861264249802f004200dc5728b4b00a20f3c01889d4806f007c017844b0ab6156400684b708fa010c249849900420cfc01b8a031622331c2db841315b900861c8800b142e2914504802101a217f44e7865306be2d2c51f8a2f000e084c5064043803e002c021804b009d00be225802e80b7067c4d6403d8ab21802017c02f007e11f4006800b003e) (ReplayFast.packedGroup 2 0x4400184b3000200140038932800b0004496851d00ca000a000c001000a002c004887e801701dc0014005800601dc002800b0966232a005c009000601dc3c0800b0ada012402a80e1082625ac37d80688017000c03b806c801312cc0014005800612cc0028845053e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21799 : (runProg 6 (evenMask 217) (s21799,get4 s21799 0) p21799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h80 h84 h100 h102 h106 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u78 Z788 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z797 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z799 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z800 78) 80) 112)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21799 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4889 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R Z6410 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2240,Z7627,Z2240,Z2240⟩,Z3503⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5392 u45 45),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1375,Z6750,Z1375,Z1375⟩,Z2632,Z3780⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5560 u45 45),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u42 Z1726 42),Z6894,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R Z2850 u63 63),(R Z4042 u76 76)⟩,⟨⟨Z932,(R Z5825 u45 45),Z932,Z932⟩,⟨(R u7 Z1987 7),Z7211,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4628 u45 45)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5218,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R Z6550 u28 28),Z1182,Z1182⟩,⟨(R (R Z2342 u110 110) u125 125),Z7729,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u7 Z317 7),Z5425,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6802,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2656,Z3828⟩,⟨⟨(R u78 Z635 78),(R (R Z5617 u45 45) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1805,(R Z6994 u28 28),Z1805,Z1805⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4283 u45 45)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5958,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2023 71),Z7265,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4711⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5281,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1254 57),Z6674,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u127 Z2441 127),Z7799,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3633⟩,⟨⟨(R u1 Z398 1),(R Z5473 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1544 126),(R Z6841 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2743 u54 54) u61 61),Z3866⟩,⟨⟨(R u7 Z725 7),(R Z5644 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,Z7052,Z1836,Z1836⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4376 u100 100)⟩,⟨⟨Z1058,Z6034,Z1058,Z1058⟩,⟨(R u121 Z2126 121),(R Z7491 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359,(R (R Z4805 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5334,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1328,Z6728,Z1328,Z1328⟩,(R u121 Z2544 121),Z3707⟩,⟨⟨(R u42 Z456 42),Z5501,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1659,Z6866,Z1659,Z1659⟩,(R u126 Z2807 126),(R Z3990 u76 76)⟩,⟨⟨Z869,(R Z5698 u100 100),Z869,Z869⟩,⟨(R u102 Z1956 102),Z7147,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u57 Z3020 57),(R (R Z4482 u45 45) u100 100)⟩,⟨⟨Z1103,Z6190,Z1103,Z1103⟩,⟨Z2207,(R Z7589 u28 28),Z2207,Z2207⟩,Z3427,(R (R Z4836 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4898 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1148 7),Z6434,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2245 42),(R Z7690 u28 28),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3519⟩,⟨⟨Z247,Z5403,Z247,Z247⟩,⟨Z1389,Z6756,Z1389,Z1389⟩,(R Z2637 u52 52),Z3786⟩,⟨⟨Z548,Z5574,Z548,Z548⟩,⟨(R u102 Z1757 102),Z6898,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u127 Z2856 127),Z4218⟩,⟨⟨(R Z941 u20 20),(R Z5830 u45 45),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1995 7),Z7223,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z3117 116),(R Z4638 u45 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1205 u20 20),Z6582,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,(R Z7744 u28 28),Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u71 Z329 71),(R (R Z5435 u45 45) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1476,Z6813,Z1476,Z1476⟩,Z2665,Z3833⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5622 u96 96),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R Z1815 u100 100),Z7012,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u116 Z2910 116),Z4298⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5982,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2053 u38 38),Z7273,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3321,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5288 u45 45),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1271 121),Z6714,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z7812,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3647⟩,⟨⟨(R u65 Z418 65),Z5478,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z6845 u28 28),Z1554,Z1554⟩,Z2755,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z819 1),(R (R Z5672 u45 45) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z7097 u28 28),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u121 Z2953 121),Z4403⟩,⟨⟨Z1072,(R Z6062 u28 28),Z1072,Z1072⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z7527 u28 28),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3376,(R (R Z4814 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,(R (R Z5344 u45 45) u96 96),Z159,Z159⟩,⟨Z1339,Z6735,Z1339,Z1339⟩,(R u121 Z2551 121),Z3715⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5513 u45 45) u96 96),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u65 Z1689 65),Z6875,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u102 Z2815 102) 126),(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R Z886 u20 20),(R Z5705 u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1963 102),Z7154,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3033 57),(R Z4494 u100 100)⟩,⟨⟨Z1112,Z6214,Z1112,Z1112⟩,⟨Z2213,(R Z7593 u28 28),Z2213,Z2213⟩,Z3441,(R (R Z4845 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5203,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1163 71),Z6502,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u42 Z2256 42),Z7705,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3530⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z5409,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u84 Z1422 84),Z6761,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 Z2644 116),Z3805⟩,⟨⟨(R Z570 u28 28),Z5579,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1771,Z6913,Z1771,Z1771⟩,Z2864,Z4230⟩,⟨⟨(R u84 Z950 84),Z5853,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2010 71),Z7243,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3208 126),(R Z4643 u45 45)⟩⟩,⟨⟨⟨Z35,(R Z5243 u96 96),Z35,Z35⟩,⟨(R u84 Z1221 84),Z6618,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u112 Z2428 112),(R Z7754 u28 28),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3596⟩,⟨⟨(R u7 Z337 7),(R Z5440 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1495 u125 125),Z6822,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u116 (R u84 Z2705 84) 116),Z3854⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z5628 u45 45) u96 96),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1820,Z7019,Z1820,Z1820⟩,(R u116 Z2917 116),Z4304⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5998,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z7287,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,Z3335,(R (R Z4786 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5301,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1279 121),Z6719,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),Z7823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u65 Z428 65),(R Z5485 u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 Z1592 127),Z6856,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2766 u125 125),Z3939⟩,⟨⟨(R u65 Z843 65),(R (R Z5681 u45 45) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1900 102),Z7114,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2961 121),(R Z4434 u96 96)⟩,⟨⟨Z1076,Z6114,Z1076,Z1076⟩,⟨(R u42 Z2151 42),Z7542,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3384,(R Z4821 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5358 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1355,Z6740,Z1355,Z1355⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3752⟩,⟨⟨Z499,(R Z5526 u100 100),Z499,Z499⟩,⟨(R u65 Z1698 65),Z6885,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2826,(R Z4026 u76 76)⟩,⟨⟨(R u84 Z894 84),(R Z5793 u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7163,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z3048 121),(R Z4508 u100 100)⟩,⟨⟨Z1126,(R Z6362 u28 28),Z1126,Z1126⟩,⟨Z2224,Z7605,Z2224,Z2224⟩,Z3447,(R Z4872 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5213,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z6530,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 Z2274 112),Z7714,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3546⟩,⟨⟨(R u7 Z306 7),Z5415,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6794,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u116 Z2649 116),Z3822⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5593 u96 96) u100 100),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1787,Z6977,Z1787,Z1787⟩,(R u127 Z2869 127),Z4246⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5864,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2018 71),(R Z7251 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3257 127),Z4683⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5255 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1242 57),Z6638,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7769,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3616⟩,⟨⟨(R u7 Z344 7),(R Z5449 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1499 u125 125),Z6832,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2719,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z5639 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,Z7046,Z1827,Z1827⟩,(R u57 Z2941 57),Z4351⟩,⟨⟨Z1046,Z6014,Z1046,Z1046⟩,⟨(R u57 Z2097 57),Z7370,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3352,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5319 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6724,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2524 57),Z7837,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670⟩,⟨⟨Z440,Z5496,Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6860,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2771 u125 125),Z3967⟩,⟨⟨(R u65 Z854 65),(R (R Z5685 u45 45) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,(R Z7130 u28 28),Z1923,Z1923⟩,(R u126 (R u121 Z2992 121) 126),(R Z4451 u96 96)⟩,⟨⟨Z1088,Z6142,Z1088,Z1088⟩,⟨Z2194,(R Z7568 u28 28),Z2194,Z2194⟩,Z3390,(R (R (R Z4830 u45 45) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5384,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),Z6744,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 Z2602 116),Z3763⟩,⟨⟨Z515,(R Z5530 u100 100),Z515,Z515⟩,⟨(R u65 Z1704 65),Z6890,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2838,(R Z4032 u76 76)⟩,⟨⟨(R u84 Z904 84),Z5804,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,Z7181,Z1977,Z1977⟩,(R u121 Z3058 121),Z4603⟩,⟨⟨(R u7 Z1132 7),Z6386,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2236,Z7613,Z2236,Z2236⟩,Z3491,(R (R Z4878 u45 45) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4890 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),Z6418,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,(R Z7645 u28 28),Z2241,Z2241⟩,Z3505⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5393 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1377,Z6751,Z1377,Z1377⟩,Z2633,Z3782⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5563 u45 45),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u42 Z1732 42),Z6895,(R u42 Z1732 42),(R u42 Z1732 42)⟩,(R Z2851 u63 63),Z4191⟩,⟨⟨Z935,(R Z5826 u45 45),Z935,Z935⟩,⟨(R u7 Z1990 7),(R Z7217 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4630 u45 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5219,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,(R Z6554 u28 28),Z1197,Z1197⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7734 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R u71 Z325 71),Z5427,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6808 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2657,Z3829⟩,⟨⟨Z644,(R Z5619 u96 96),Z644,Z644⟩,⟨Z1808,(R Z6996 u28 28),Z1808,Z1808⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4291⟩,⟨⟨(R u84 Z1007 84),Z5962,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2030,Z7267,Z2030,Z2030⟩,Z3317,(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5283,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1265 121),Z6678,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u127 Z2444 127),Z7800,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3642⟩,⟨⟨(R u1 Z401 1),Z5475,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z6842 u28 28),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R (R Z2744 u54 54) u61 61),Z3868⟩,⟨⟨Z811,(R Z5645 u96 96),Z811,Z811⟩,⟨(R Z1839 u52 52),Z7088,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z2949 121),(R Z4391 u45 45)⟩,⟨⟨Z1060,Z6046,Z1060,Z1060⟩,⟨(R u121 Z2128 121),Z7494,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1331,Z6731,Z1331,Z1331⟩,(R u121 Z2547 121),Z3708⟩,⟨⟨(R u42 Z460 42),Z5503,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u1 Z1663 1),Z6868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2809 126),(R Z3994 u76 76)⟩,⟨⟨Z881,(R Z5699 u100 100),Z881,Z881⟩,⟨(R u102 Z1957 102),Z7148,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3021 57),(R (R Z4484 u45 45) u100 100)⟩,⟨⟨Z1106,(R Z6194 u28 28),Z1106,Z1106⟩,⟨Z2208,(R Z7590 u28 28),Z2208,Z2208⟩,Z3428,(R (R Z4840 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5196 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),Z6446,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2246 42),(R Z7692 u28 28),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3521⟩,⟨⟨(R Z268 u14 14),Z5404,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1391,Z6757,Z1391,Z1391⟩,(R u116 Z2640 116),Z3787⟩,⟨⟨Z550,Z5575,Z550,Z550⟩,⟨(R (R Z1762 u100 100) u106 106),Z6900,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u127 Z2859 127),(R Z4221 u45 45)⟩,⟨⟨(R Z942 u20 20),(R Z5832 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1996 7),Z7231,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u128 128),(R Z4639 u45 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5235 u96 96) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1207 u20 20),Z6602,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7749 u28 28),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3591⟩,⟨⟨(R u71 Z332 71),(R Z5437 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1484,Z6814,Z1484,Z1484⟩,(R u116 (R u84 Z2696 84) 116),Z3835⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5623 u96 96),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R Z1816 u100 100),Z7016,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u116 Z2911 116),Z4300⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5986,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z2054 u38 38) u48 48),Z7274,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3326,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5289 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1274 121),Z6715,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z7818,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3649⟩,⟨⟨(R u65 Z421 65),(R Z5482 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1559,(R Z6847 u28 28),Z1559,Z1559⟩,Z2757,Z3907⟩,⟨⟨(R u1 Z823 1),(R Z5675 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1895 u38 38) u45 45),Z7100,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R u121 Z2955 121),Z4410⟩,⟨⟨Z1073,Z6074,Z1073,Z1073⟩,⟨(R u46 (R u42 Z2143 42) 46),Z7532,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3378,(R Z4817 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5346 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1340,Z6736,Z1340,Z1340⟩,Z2556,Z3716⟩,⟨⟨Z493,(R Z5516 u96 96),Z493,Z493⟩,⟨(R u65 Z1692 65),Z6878,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2816 126),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z5790 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1966 102),Z7155,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u57 Z3034 57),(R Z4498 u100 100)⟩,⟨⟨Z1123,Z6218,Z1123,Z1123⟩,⟨Z2219,(R Z7594 u28 28),Z2219,Z2219⟩,Z3443,(R (R Z4846 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5205,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1165 71),Z6506,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u42 Z2257 42),Z7707,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3531⟩,⟨⟨(R u78 Z290 78),Z5410,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1424,Z6772,Z1424,Z1424⟩,(R u116 Z2645 116),Z3806⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5589 u96 96) u100 100),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1773,(R Z6961 u28 28),Z1773,Z1773⟩,(R u127 Z2865 127),Z4231⟩,⟨⟨(R u84 Z952 84),Z5855,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2012 71),Z7244,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z4644 u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5249 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1232 u72 72) u96 96),Z6626,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u112 Z2429 112),(R Z7759 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3613⟩,⟨⟨(R u7 Z338 7),(R Z5445 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1496 u125 125),Z6825,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u116 (R u84 Z2707 84) 116),Z3858⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z5629 u45 45) u96 96),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1822,Z7031,Z1822,Z1822⟩,(R u116 Z2923 116),Z4306⟩,⟨⟨(R u84 Z1017 84),Z6002,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2083,Z7289,Z2083,Z2083⟩,Z3337,(R (R Z4787 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5305,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1280 121),Z6720,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2512 57),Z7824,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u65 Z430 65),(R Z5486 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1594 127),Z6857,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2767 u125 125),Z3951⟩,⟨⟨(R u65 Z845 65),(R (R Z5682 u45 45) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1903 102),Z7121,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2962 121),(R (R Z4438 u45 45) u96 96)⟩,⟨⟨Z1077,Z6118,Z1077,Z1077⟩,⟨(R u46 (R u42 Z2154 42) 46),Z7547,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3385,(R Z4822 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5359 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1358,Z6741,Z1358,Z1358⟩,(R (R Z2585 u54 54) u58 58),Z3754⟩,⟨⟨Z500,(R Z5527 u100 100),Z500,Z500⟩,⟨(R u65 Z1700 65),Z6887,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2828,(R Z4027 u76 76)⟩,⟨⟨(R u84 Z901 84),(R Z5794 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z7164,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4590 u45 45)⟩,⟨⟨Z1127,Z6370,Z1127,Z1127⟩,⟨Z2226,Z7607,Z2226,Z2226⟩,Z3449,(R Z4873 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5214 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),(R Z6534 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z7715,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3550⟩,⟨⟨(R u7 Z309 7),(R Z5418 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1447,(R Z6796 u28 28),Z1447,Z1447⟩,Z2651,Z3823⟩,⟨⟨(R Z625 u45 45),(R (R Z5594 u96 96) u100 100),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1788,(R Z6982 u28 28),Z1788,Z1788⟩,Z2874,Z4248⟩,⟨⟨(R u84 Z1001 84),Z5866,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2019 71),(R Z7252 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4695⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5256 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),Z6642,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7778,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3617⟩,⟨⟨Z387,(R Z5450 u100 100),Z387,Z387⟩,⟨(R u126 Z1533 126),Z6834,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2735,Z3862⟩,⟨⟨(R u7 Z720 7),(R Z5640 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,Z7047,Z1829,Z1829⟩,(R u57 Z2945 57),Z4354⟩,⟨⟨Z1049,Z6018,Z1049,Z1049⟩,⟨(R u121 Z2121 121),Z7372,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3353,(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6725,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2535 121),Z7843,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨Z443,Z5497,Z443,Z443⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6863,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 Z2800 126),(R Z3982 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5694 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1951 102),(R Z7132 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4458 u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6150,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2196,(R Z7578 u28 28),Z2196,Z2196⟩,Z3422,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5386,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1370,Z6745,Z1370,Z1370⟩,Z2611,Z3775⟩,⟨⟨Z517,(R Z5551 u45 45),Z517,Z517⟩,⟨Z1712,(R Z6891 u28 28),Z1712,Z1712⟩,(R Z2847 u63 63),(R Z4034 u76 76)⟩,⟨⟨(R u84 Z905 84),Z5807,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),Z7203,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121),Z4610⟩,⟨⟨(R u7 Z1135 7),Z6390,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2237,Z7614,Z2237,Z2237⟩,Z3498,(R (R Z4879 u45 45) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4891 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),Z6422,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z7669,Z2242,Z2242⟩,Z3506⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5394 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1384,Z6753,Z1384,Z1384⟩,(R Z2634 u52 52),Z3783⟩,⟨⟨(R Z543 u76 76),(R Z5564 u45 45),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1735 u38 38),Z6896,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 Z2853 127),Z4199⟩,⟨⟨(R Z938 u20 20),(R Z5828 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1992 7),Z7220,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4631 u45 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5223 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1202,(R Z6566 u28 28),Z1202,Z1202⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7741 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z326 71),(R (R Z5431 u96 96) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6810,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2658,Z3830⟩,⟨⟨(R Z651 u79 79),(R Z5620 u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1813 u100 100),(R Z6997 u28 28),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4294⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5974,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2049,Z7268,Z2049,Z2049⟩,Z3318,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5286 u45 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1268 121),Z6698,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2485 112),Z7808,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3644⟩,⟨⟨(R u1 Z402 1),Z5476,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6843 u28 28),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2745 u61 61),Z3875⟩,⟨⟨(R u1 Z814 1),(R Z5647 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u52 52),Z7090,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2951 121),(R Z4392 u45 45)⟩,⟨⟨Z1067,Z6050,Z1067,Z1067⟩,⟨(R Z2131 u106 106),Z7505,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3373,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5340 u96 96) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1336,Z6732,Z1336,Z1336⟩,(R u121 Z2548 121),Z3712⟩,⟨⟨(R u78 Z472 78),Z5504,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u1 Z1666 1),Z6870,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u102 Z2812 102) 126),(R Z3995 u76 76)⟩,⟨⟨Z882,(R Z5702 u100 100),Z882,Z882⟩,⟨(R u102 Z1960 102),Z7152,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u57 Z3022 57),(R Z4490 u100 100)⟩,⟨⟨Z1107,Z6202,Z1107,Z1107⟩,⟨Z2210,(R Z7591 u28 28),Z2210,Z2210⟩,Z3430,(R (R (R Z4841 u45 45) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5199,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1158 71),Z6478,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,(R Z7693 u28 28),Z2250,Z2250⟩,Z3524⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z5405,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1392,Z6759,Z1392,Z1392⟩,(R u116 Z2642 116),Z3789⟩,⟨⟨Z555,Z5577,Z555,Z555⟩,⟨Z1765,Z6910,Z1765,Z1765⟩,(R u127 Z2860 127),(R Z4222 u45 45)⟩,⟨⟨Z943,(R Z5833 u45 45),Z943,Z943⟩,⟨(R u7 Z1997 7),Z7234,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3204 126),(R Z4640 u45 45)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5239 u45 45) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1209 84),Z6610,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),(R Z7750 u28 28),(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3593⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5438 u96 96),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1485,(R Z6819 u28 28),Z1485,Z1485⟩,(R u116 (R u84 Z2699 84) 116),Z3837⟩,⟨⟨(R u78 Z683 78),(R (R Z5626 u45 45) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1817,Z7017,Z1817,Z1817⟩,Z2914,Z4301⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5990 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z7279,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,Z3328,(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5290 u45 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),Z6717,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z7819,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3651⟩,⟨⟨(R u65 Z424 65),(R Z5483 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1564,Z6849,Z1564,Z1564⟩,Z2758,Z3915⟩,⟨⟨(R u1 Z825 1),(R Z5676 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1897 u45 45),Z7102,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z2956 121),Z4412⟩,⟨⟨Z1074,Z6082,Z1074,Z1074⟩,⟨(R u46 (R u42 Z2147 42) 46),Z7539,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3380,(R (R Z4818 u45 45) u76 76)⟩⟩,⟨⟨⟨Z163,(R Z5348 u96 96),Z163,Z163⟩,⟨Z1341,Z6737,Z1341,Z1341⟩,Z2560,Z3718⟩,⟨⟨Z496,(R Z5517 u96 96),Z496,Z496⟩,⟨(R u65 Z1694 65),Z6880,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4014 u76 76)⟩,⟨⟨(R Z888 u20 20),(R Z5791 u45 45),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1969 102),Z7158,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 (R u121 Z3045 121) 127),(R Z4502 u100 100)⟩,⟨⟨Z1124,Z6350,Z1124,Z1124⟩,⟨Z2220,(R Z7596 u28 28),Z2220,Z2220⟩,Z3445,(R (R Z4847 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5209 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),Z6514,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u42 Z2258 42),Z7708,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3534⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z5412,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u84 Z1429 84),Z6775,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u116 Z2646 116),Z3809⟩,⟨⟨Z599,(R (R (R Z5590 u45 45) u96 96) u100 100),Z599,Z599⟩,⟨Z1779,Z6964,Z1779,Z1779⟩,(R u127 Z2866 127),Z4235⟩,⟨⟨Z969,Z5857,Z969,Z969⟩,⟨(R u71 Z2013 71),(R Z7249 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z3254 127),Z4675⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5250 u45 45) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,Z6630,Z1235,Z1235⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7760 u28 28),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3614⟩,⟨⟨(R u7 Z340 7),(R (R Z5446 u45 45) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1497 u125 125),(R Z6829 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u116 (R u84 Z2710 84) 116),Z3859⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5630 u45 45) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1823,Z7041,Z1823,Z1823⟩,(R Z2928 u128 128),(R Z4322 u100 100)⟩,⟨⟨Z1023,Z6006,Z1023,Z1023⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7322 u28 28),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3341,(R Z4790 u76 76)⟩⟩,⟨⟨⟨Z88,Z5308,Z88,Z88⟩,⟨Z1288,(R Z6721 u28 28),Z1288,Z1288⟩,⟨(R u57 Z2518 57),Z7827,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R u65 Z431 65),Z5494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1597 127),Z6858,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2769 u125 125),Z3955⟩,⟨⟨(R u65 Z847 65),(R (R Z5683 u45 45) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1905 102),Z7123,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2963 121),(R (R Z4439 u45 45) u96 96)⟩,⟨⟨Z1079,Z6126,Z1079,Z1079⟩,⟨(R (R u42 Z2160 42) u58 58),Z7557,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3386,(R (R (R Z4826 u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5360 u100 100),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1363 u28 28),Z6742,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3756⟩,⟨⟨Z503,(R Z5528 u100 100),Z503,Z503⟩,⟨(R u65 Z1701 65),Z6888,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2832,(R Z4028 u76 76)⟩,⟨⟨(R u84 Z902 84),Z5802,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z7167,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4592 u45 45)⟩,⟨⟨Z1128,Z6374,Z1128,Z1128⟩,⟨Z2230,Z7608,Z2230,Z2230⟩,Z3488,(R Z4874 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5216,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1174 71),(R Z6538 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,Z7723,Z2332,Z2332⟩,Z3563⟩,⟨⟨(R u7 Z312 7),(R Z5419 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1461,Z6798,Z1461,Z1461⟩,Z2652,Z3824⟩,⟨⟨(R u78 Z631 78),(R (R Z5595 u96 96) u100 100),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1789,Z6985,Z1789,Z1789⟩,Z2878,(R Z4266 u100 100)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5869,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2021 71),(R Z7253 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4699⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5277 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1250 57),Z6654,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2438,Z7787,Z2438,Z2438⟩,Z3619⟩,⟨⟨(R u1 Z389 1),(R Z5451 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1535 126),Z6835,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2740 u54 54) u61 61),Z3863⟩,⟨⟨(R u7 Z722 7),(R Z5641 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z7048,Z1831,Z1831⟩,(R u57 Z2946 57),Z4356⟩,⟨⟨Z1053,Z6026,Z1053,Z1053⟩,⟨(R u121 Z2123 121),Z7379,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3355,(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5324,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6726,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2538 121),Z7845,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨(R u42 Z444 42),Z5499,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6864,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u126 Z2803 126),(R Z3983 u76 76)⟩,⟨⟨Z859,(R Z5695 u100 100),Z859,Z859⟩,⟨(R u102 Z1953 102),(R Z7133 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4460 u96 96)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6154,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2198,Z7581,Z2198,Z2198⟩,Z3424,(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5387,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,Z6747,Z1372,Z1372⟩,Z2613,Z3776⟩,⟨⟨Z518,Z5553,Z518,Z518⟩,⟨(R u42 Z1714 42),Z6892,(R u42 Z1714 42),(R u42 Z1714 42)⟩,Z2848,(R Z4038 u76 76)⟩,⟨⟨Z915,Z5808,Z915,Z915⟩,⟨(R u7 Z1984 7),Z7208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3060 121),Z4612⟩,⟨⟨(R u7 Z1137 7),Z6398,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2238,Z7615,Z2238,Z2238⟩,Z3500,(R (R Z4880 u45 45) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4894 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1146 7),Z6430,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2244 42),(R Z7689 u28 28),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3517⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5395 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1388,(R Z6754 u28 28),Z1388,Z1388⟩,(R Z2635 u52 52),Z3784⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5572,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u102 Z1744 102),Z6897,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2855,(R Z4206 u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z5829 u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1993 7),Z7222,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4635 u45 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5227 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1203 u20 20),Z6574,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7743 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u71 Z328 71),(R Z5434 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1475,Z6811,Z1475,Z1475⟩,Z2659,Z3832⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5621 u96 96),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1814 u100 100),Z7009,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z2905 116),Z4295⟩,⟨⟨(R u84 Z1010 84),Z5978,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2052 u38 38) u48 48),Z7272,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3319,(R (R Z4776 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5287 u45 45),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1270 121),Z6713,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7809,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3645⟩,⟨⟨(R u65 Z415 65),Z5477,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z6844 u28 28),Z1553,Z1553⟩,Z2749,Z3881⟩,⟨⟨(R u1 Z817 1),(R Z5648 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z7091,Z1871,Z1871⟩,(R u121 Z2952 121),Z4399⟩,⟨⟨Z1070,Z6058,Z1070,Z1070⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z7526 u28 28),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,Z3375,(R Z4810 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z5343 u96 96),Z156,Z156⟩,⟨Z1337,Z6734,Z1337,Z1337⟩,(R u121 Z2550 121),Z3713⟩,⟨⟨(R u78 Z483 78),(R (R Z5509 u96 96) u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u1 Z1672 1),Z6874,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2813 126),(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R Z885 u20 20),(R Z5703 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1962 102),Z7153,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z3032 57),(R Z4492 u100 100)⟩,⟨⟨Z1108,Z6206,Z1108,Z1108⟩,⟨Z2212,(R Z7592 u28 28),Z2212,Z2212⟩,Z3437,(R (R Z4844 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5200 u45 45),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1161 71),(R Z6494 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,Z7698,Z2252,Z2252⟩,Z3528⟩,⟨⟨(R Z270 u38 38),Z5408,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1393,Z6760,Z1393,Z1393⟩,(R u116 Z2643 116),Z3803⟩,⟨⟨Z561,Z5578,Z561,Z561⟩,⟨Z1768,Z6912,Z1768,Z1768⟩,(R u127 Z2862 127),(R Z4223 u45 45)⟩,⟨⟨(R u84 Z947 84),(R Z5835 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2007 71),Z7241,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3206 126),(R Z4642 u45 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5242 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1215 84),Z6614,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7751 u28 28),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3594⟩,⟨⟨(R u7 Z335 7),(R Z5439 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,Z6821,Z1487,Z1487⟩,(R u116 (R u84 Z2701 84) 116),Z3841⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z5627 u45 45) u96 96),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1819,Z7018,Z1819,Z1819⟩,(R u116 Z2916 116),Z4303⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5994,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z2059 102),Z7283,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3333,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5300,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),Z6718,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,Z7820,Z2507,Z2507⟩,Z3656⟩,⟨⟨(R u65 Z427 65),(R Z5484 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1590,Z6852,Z1590,Z1590⟩,Z2761,(R Z3927 u100 100)⟩,⟨⟨(R u1 Z827 1),(R Z5678 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1899 102),Z7103,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2957 121),(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z1075,Z6086,Z1075,Z1075⟩,⟨(R u46 (R u42 Z2149 42) 46),Z7541,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3382,(R Z4820 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5355 u45 45) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1352,(R Z6738 u28 28),Z1352,Z1352⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3750⟩,⟨⟨Z497,(R (R Z5524 u45 45) u100 100),Z497,Z497⟩,⟨(R u65 Z1695 65),Z6884,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2825,(R (R Z4020 u45 45) u76 76)⟩,⟨⟨(R u84 Z892 84),(R Z5792 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7159,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z3047 121),(R Z4506 u100 100)⟩,⟨⟨Z1125,Z6358,Z1125,Z1125⟩,⟨Z2222,Z7598,Z2222,Z2222⟩,Z3446,(R Z4870 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5210 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),Z6518,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2262,Z7713,Z2262,Z2262⟩,Z3545⟩,⟨⟨(R u7 Z304 7),Z5413,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1435 84),Z6776,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 Z2647 116),Z3818⟩,⟨⟨(R Z620 u14 14),(R (R Z5592 u96 96) u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1782,(R Z6972 u28 28),Z1782,Z1782⟩,(R u127 Z2868 127),Z4239⟩,⟨⟨(R u84 Z998 84),Z5858,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2016 71),(R Z7250 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z3256 127),Z4679⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5252 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),Z6634,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2432 112),(R Z7763 u28 28),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3615⟩,⟨⟨(R u7 Z341 7),(R Z5448 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1498 u125 125),Z6831,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u116 (R Z2713 u100 100) 116),Z3860⟩,⟨⟨(R u7 Z716 7),(R Z5638 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z7045,Z1825,Z1825⟩,(R u57 Z2939 57),(R Z4338 u45 45)⟩,⟨⟨Z1032,Z6010,Z1032,Z1032⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z7355 u28 28),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3351,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5314 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6723,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2521 57),Z7834,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3666⟩,⟨⟨Z436,Z5495,Z436,Z436⟩,⟨(R (R Z1600 u79 79) u96 96),Z6859,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R Z2770 u125 125),Z3959⟩,⟨⟨(R u65 Z849 65),(R (R Z5684 u45 45) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,Z7124,Z1914,Z1914⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4440 u45 45) u96 96)⟩,⟨⟨Z1082,(R Z6130 u28 28),Z1082,Z1082⟩,⟨Z2189,Z7561,Z2189,Z2189⟩,Z3388,(R (R Z4829 u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5382 u45 45),Z194,Z194⟩,⟨(R Z1364 u28 28),Z6743,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 Z2598 116),Z3757⟩,⟨⟨Z514,(R Z5529 u100 100),Z514,Z514⟩,⟨(R u65 Z1703 65),Z6889,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2837,(R Z4030 u76 76)⟩,⟨⟨(R u84 Z903 84),Z5803,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z7169,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u127 (R u121 Z3057 121) 127),Z4598⟩,⟨⟨Z1129,Z6382,Z1129,Z1129⟩,⟨Z2233,Z7612,Z2233,Z2233⟩,Z3489,(R (R Z4877 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5217,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),(R Z6542 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,Z7727,Z2336,Z2336⟩,Z3564⟩,⟨⟨(R u7 Z315 7),(R Z5423 u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6799,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2655,Z3827⟩,⟨⟨(R u78 Z632 78),(R (R Z5596 u96 96) u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1791,Z6987,Z1791,Z1791⟩,Z2888,Z4278⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5954,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2022 71),Z7258,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4703⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5279,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1251 57),Z6658,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u127 Z2439 127),Z7798,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3620⟩,⟨⟨(R u1 Z392 1),(R Z5452 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z6840 u28 28),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R (R Z2741 u54 54) u61 61),Z3864⟩,⟨⟨(R u7 Z723 7),(R Z5643 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,Z7049,Z1833,Z1833⟩,(R u57 Z2947 57),Z4359⟩,⟨⟨Z1054,Z6030,Z1054,Z1054⟩,⟨(R u121 Z2125 121),Z7489,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5328 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1317,Z6727,Z1317,Z1317⟩,(R u121 Z2542 121),Z3696⟩,⟨⟨(R u42 Z455 42),Z5500,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6865,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u126 (R u102 Z2806 102) 126),(R Z3986 u76 76)⟩,⟨⟨Z864,(R Z5696 u100 100),Z864,Z864⟩,⟨(R u102 Z1954 102),Z7145,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3018,(R Z4478 u100 100)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6178,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2202,(R Z7588 u28 28),Z2202,Z2202⟩,Z3425,(R (R Z4834 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5391 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,Z6748,Z1373,Z1373⟩,Z2629,Z3778⟩,⟨⟨Z519,Z5555,Z519,Z519⟩,⟨(R u42 Z1720 42),Z6893,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R Z2849 u63 63),(R Z4039 u76 76)⟩,⟨⟨Z917,(R Z5823 u45 45),Z917,Z917⟩,⟨(R u7 Z1986 7),Z7210,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071,(R Z4627 u45 45)⟩,⟨⟨(R u7 Z1139 7),Z6406,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2239,Z7623,Z2239,Z2239⟩,Z3501,(R (R Z4881 u45 45) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21799 ok21799)
