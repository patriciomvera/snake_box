import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35080 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 8634085135074296856634) (lf 102816082665643) (lf 102816082665643)) (node (lf 129756332376204) (lf 134704671424600) (lf 129756332376204) (lf 129756332376204)) (node (lf 109412288167125515646877738) (lf 972878685588357156) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 128657088397396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109380) (lf 7010429357724455305228) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1859763) (lf 999906881764573252) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033204142098) (lf 123156845821996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1581121) (lf 1130491477332590612) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 8560036929110215540756) (lf 123710025195727) (lf 123710025195727)) (lf 141304358953183)) (node (node (lf 10625756967207516225552) (lf 116561118134336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113263121064130) (lf 1130525562998865952) (lf 113263121064130) (lf 113263121064130)) (node (lf 130307766132933) (lf 1044936278955327514) (lf 130307766132933) (lf 130307766132933)) (lf 3211553))) (node (node (node (lf 2483134469) (lf 3277151) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 9371927879724791709760) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1103509464806129726) (lf 14966989007) (lf 14966989007)) (node (lf 1941739) (lf 7969786164642314584102) (lf 1941739) (lf 1941739))) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 9371981937213971415130) (lf 169328146415636) (lf 169328146415636)) (node (lf 8120901717) (lf 828750301761896460) (lf 8120901717) (lf 8120901717)) (node (lf 139654621749478) (lf 1071975470918910040) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595480224) (lf 1130488178931875862) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332689952801) (lf 7969930269934786052116) (lf 53332689952801) (lf 53332689952801)) (lf 17249067201)) (node (node (lf 8265006124671624773776) (lf 123159530176596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101532535098123534404) (lf 1130534359360454692) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407277777123) (lf 828759099197227040) (lf 131407277777123) (lf 131407277777123)) (lf 3457325))) (node (node (node (lf 1646737) (lf 3228009) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 9371900862525073948744) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 1130517869235929162) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452495) (lf 8560081977201117233194) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10537312389) (lf 8043645193033766928412) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 9372063005305799114848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711950553) (lf 8560081960708442816524) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 7969885260326791331908) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 720662262378037388) (lf 8412697176895033917484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 1130525562327777302) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976446263456) (lf 7305658333195195957270) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3383707)) (node (node (lf 368677) (lf 1835104) (lf 368677) (lf 368677)) (node (lf 14564335817) (lf 1130500274902138922) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 7674728328156437577760) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 774704907479523460) (lf 3424633) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468967) (lf 8634058127770183745620) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 1044953869060997208) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 811059) (lf 8560145030894435418160) (lf 811059) (lf 811059))) (node (node (lf 14564139159) (lf 9371927859933582409756) (lf 14564139159) (lf 14564139159)) (node (lf 11732417495893935505438) (lf 1130488178260787212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1126021967331868826) (lf 7305604288900155785236) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056381) (lf 8781695123058330501190) (lf 2056381) (lf 2056381))) (node (node (lf 10805829787) (lf 9150638997438796218412) (lf 10805829787) (lf 10805829787)) (node (lf 15369576645) (lf 1130531060154433562) (lf 15369576645) (lf 15369576645)) (node (lf 15504007331) (lf 8781541974282720559126) (lf 15504007331) (lf 15504007331)) (lf 3326229)) (node (node (lf 126455515504802) (lf 8043645209526441345082) (lf 126455515504802) (lf 126455515504802)) (node (lf 15772377291) (lf 1130512369932877872) (lf 15772377291) (lf 15772377291)) (node (lf 136904835899593) (lf 7010510435711887654948) (lf 136904835899593) (lf 136904835899593)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 138003608961118) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 7969849213937586257956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 3539327) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 139652204838996) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098997070629994644) (lf 7674512144379207122956) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007269) (lf 972886383511928902) (lf 2007269) (lf 2007269))) (node (node (lf 120407194837147) (lf 1409068) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 1103478675661520916) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 855785094202769428) (lf 140202833862815) (lf 140202833862815)) (lf 141304358756543)) (node (node (lf 12953329823) (lf 126456722931776) (lf 12953329823) (lf 12953329823)) (node (lf 126457663250626) (lf 792723702625468452) (lf 126457663250626) (lf 126457663250626)) (node (lf 9003074085041039229124) (lf 8781650062872800903194) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211559))) (node (node (node (lf 1155205) (lf 3440993) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 8634112159970596012096) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 1130514570298343492) (lf 16040714443) (lf 16040714443)) (node (lf 1941677) (lf 909828290939273254) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 119857237147676) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 828752500785184780) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307161176) (lf 7305793463174249873470) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15944730714125) (lf 8633977040986658373676) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1130496975025029142) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 8560262109091584475156) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1157564758855778496)) (node (node (lf 2886000675) (lf 1736788) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 101166210834470) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777063) (lf 8560081971703559094304) (lf 131407277777063) (lf 131407277777063)) (lf 3391797))) (node (node (node (lf 1206980094371930116) (lf 3457387) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8707709976289488486540) (lf 9150593976835685220424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206673) (lf 1103509465611436106) (lf 15101206673) (lf 15101206673)) (node (lf 1076488969238724782) (lf 1044936280029069354) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848892909928580) (lf 7822320292945868685340) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 136354743648356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398212635) (lf 7969885229540465754124) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007707) (lf 8560226106682844512324) (lf 1007707) (lf 1007707))) (node (node (lf 846764701413179532) (lf 9371927868729675431980) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55531042021443) (lf 1130493676758532122) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 891813891356016662) (lf 1859683) (lf 1859683)) (lf 3260685)) (node (node (lf 6778363941) (lf 128658162139236) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 1130514568553513002) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 7969885240535582031904) (lf 7047274597) (lf 7047274597)) (lf 3522881))) (node (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8412724220483030745172) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 1130531064717836382) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056437) (lf 8191327243009885143088) (lf 2056437) (lf 2056437))) (node (node (lf 1515669) (lf 125354795368476) (lf 1515669) (lf 1515669)) (node (lf 106115691405471) (lf 1130494775330652172) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869909) (lf 7231844334202947633172) (lf 6241869909) (lf 6241869909)) (node (lf 2007277) (lf 8560262142076933308496) (lf 2007277) (lf 2007277))) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 1130494776672829472) (lf 14295801989) (lf 14295801989)) (node (lf 1876069) (lf 6051252716781923729434) (lf 1876069) (lf 1876069)) (lf 3293463)) (node (node (lf 3288653861) (lf 9150449853951027707962) (lf 3288653861) (lf 3288653861)) (node (lf 14027415749) (lf 972874284790382640) (lf 14027415749) (lf 14027415749)) (node (lf 1117020816129425608) (lf 8191120070829955956772) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 130854232744046) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234301610) (lf 7969930278730879074340) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1712273) (lf 7822194192156302082076) (lf 1712273) (lf 1712273)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (node (lf 5570617367) (lf 8781316788803793485836) (lf 5570617367) (lf 5570617367)) (node (lf 8121147495) (lf 972888582535184458) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008776339) (lf 7822257251347178405932) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744825) (lf 1130514567077117972) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 1071957876316946452) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 140203773386943)) (node (node (lf 15100813469) (lf 139650862661696) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 1103490771363348516) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 7674584212968361459744) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408169))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 9150639008433912496192) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 1130514570432561222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 1044936279760633894) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 9150612004428334268512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691900407449987481672) (lf 828753600296828940) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775456441) (lf 7969885257028256448574) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521223397517) (lf 8043735273822407524396) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1130507970141470742) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490649) (lf 7010456384819777716246) (lf 141302345490649) (lf 141302345490649)) (lf 3219847)) (node (node (lf 15235063971) (lf 126458467762266) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 1130512369261789222) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143526599) (lf 936849888300892192) (lf 131407143526599) (lf 131407143526599)) (lf 3522869))) (node (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 9150611991234194735176) (lf 3288719403) (lf 3288719403)) (node (lf 696403) (lf 1130522267685158992) (lf 696403) (lf 696403)) (node (lf 1007735) (lf 855785096081817648) (lf 1007735) (lf 1007735))) (node (node (lf 10805764245) (lf 116558702215196) (lf 10805764245) (lf 10805764245)) (node (lf 12953559213) (lf 136354877866086) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357961242) (lf 8560262104693537964044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056411) (lf 8781650085962545086532) (lf 2056411) (lf 2056411))) (node (node (lf 4228128799) (lf 8634103141776224976940) (lf 4228128799) (lf 4228128799)) (node (lf 11953940559313576148996) (lf 138001058578458) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181492323) (lf 1044936278686892054) (lf 7181492323) (lf 7181492323)) (lf 3211535)) (node (node (lf 125355869642914) (lf 1884262) (lf 125355869642914) (lf 125355869642914)) (node (lf 1486246156383641666) (lf 1103509463463952426) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 66527500738633) (lf 7969930276531855818784) (lf 66527500738633) (lf 66527500738633)) (lf 3227973))) (node (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 9371954912317672259668) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 5534689831825006821388) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056439) (lf 891817192172601406) (lf 2056439) (lf 2056439))) (node (node (lf 1777825) (lf 128653330300956) (lf 1777825) (lf 1777825)) (node (lf 140200551866543) (lf 138001058463756) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241820701) (lf 8191075026037589147668) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 8781695136252470034526) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 123157785346106) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1130507970812559392) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 7305631313796454940698) (lf 59930162274341) (lf 59930162274341)) (lf 3244315)) (node (node (lf 1333122667527847972) (lf 8634031091878768312378) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13624713357) (lf 138001461477438) (lf 13624713357) (lf 13624713357)) (node (lf 61030211084363) (lf 7305703376888051138596) (lf 61030211084363) (lf 61030211084363)) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 1053944579064422562) (lf 8265096213702441074752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731143) (lf 1130517868430622782) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 8781623046772594769956) (lf 7315742821) (lf 7315742821))) (node (node (lf 1204243) (lf 8486276978811053899804) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 125358956118106) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856315781142) (lf 7231817308207136849932) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 974951) (lf 1044949475108126800) (lf 974951) (lf 974951))) (node (node (lf 981871590655615122) (lf 102266124582956) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197695649) (lf 1130525562193559572) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144036915530023070) (lf 8560172037099036901396) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 9445881521099197104318)) (node (node (lf 12953329809) (lf 128656283091016) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852101) (lf 1103503965503078436) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 7305658338692754096160) (lf 57731273252903) (lf 57731273252903)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3539301) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 8412670170690432434248) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791076880) (lf 1130525565549002822) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 131407411994831) (lf 7969930279830390702118) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182981046450943836164) (lf 8043618171436002656284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105016045559963) (lf 128657893703776) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564368585) (lf 8560054939110678544396) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360920) (lf 8191291221909447508030) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88521223348365) (lf 116559775957036) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 1130514567211335702) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441489) (lf 6493992586751244533782) (lf 141302345441489) (lf 141302345441489)) (lf 3350935)) (node (node (lf 12013887651) (lf 139652607492186) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 1130525563401519142) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 7674701306558673305632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875))) (node (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130534362313244752) (lf 14295916739) (lf 14295916739)) (node (lf 1007715) (lf 972878686393663536) (lf 1007715) (lf 1007715))) (node (node (lf 12416458903) (lf 8486484144393913319452) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 9372063010803357253738) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 7969669061156398088212) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 8560262136579375169606) (lf 893021) (lf 893021))) (node (node (lf 6375596059) (lf 8634112148975479734316) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 1130517866014703642) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 8191210135125922136086) (lf 15369789635) (lf 15369789635)) (lf 3326223)) (node (node (lf 125355869642884) (lf 139653681234026) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698537163) (lf 138001058758704) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757368004680) (lf 8781623044573571514400) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211591))) (node (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 9150611997831264501844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 6124985642184786214924) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 1044939579503476798) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689374) (lf 1103500665357533196) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825498701915) (lf 8560027921910960783380) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544902529086)) (node (node (lf 53330676293661) (lf 1523770) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106405347394) (lf 1130517866417356832) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 13134568224772871192612) (lf 828753601236353050) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3440925)) (node (node (lf 58827831894059) (lf 8486484160886587736122) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906513037) (lf 138001998348358) (lf 15906513037) (lf 15906513037)) (node (lf 61030076604459) (lf 855785095276511268) (lf 61030076604459) (lf 61030076604459)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (node (lf 129204361732267) (lf 123157785346106) (lf 129204361732267) (lf 129204361732267)) (node (lf 129755929673868) (lf 118759604838488) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407546245323) (lf 999900283352629284) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 9150639019429028773972) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109332) (lf 7231790286609372577804) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1728691) (lf 1044942878038360132) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426501156891) (lf 125355869110316) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738356162593) (lf 1103472078591655956) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 7674638249566820237332) (lf 140202833862875) (lf 140202833862875)) (lf 141304358953151)) (node (node (lf 10805829789) (lf 119859653066816) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177416278210) (lf 1103509462792863776) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 130307766132901) (lf 7969930273233320935450) (lf 130307766132901) (lf 130307766132901)) (lf 3244321))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 123158187999296) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1130531062570352702) (lf 16040730831) (lf 16040730831)) (node (lf 15906726061) (lf 855785095410728998) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 20669825044) (lf 128657491050586) (lf 20669825044) (lf 20669825044)) (node (lf 6510288969) (lf 7231844329804901122060) (lf 6510288969) (lf 6510288969)) (node (lf 2039929) (lf 1044957171689521246) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 9150449846254446313516) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933327044768) (lf 1130491477466808342) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332555735073) (lf 8191291198819703324692) (lf 53332555735073) (lf 53332555735073)) (lf 17249018081)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (node (lf 12101532535098593321030) (lf 1130496976098770982) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 128108608643271) (lf 7305703374689027883040) (lf 128108608643271) (lf 128108608643271)) (lf 3522861))) (node (node (node (lf 13422952580) (lf 3359083) (lf 13422952580) (lf 13422952580)) (node (lf 6936768500368374268044) (lf 119860189937736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 1130522267282505802) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452463) (lf 936849888971980842) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295474325) (lf 8633941003393546321948) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029082) (lf 126459138850916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 936849886958714892) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 846764701413228692) (lf 8486484153190006341676) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8338874188302428700867) (lf 1103509462121775126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564909216) (lf 828759098526138390) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178765)) (node (node (lf 6778363941) (lf 136354475212896) (lf 6778363941) (lf 6778363941)) (node (lf 15638077641) (lf 138001058709546) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 7969876233336327274528) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1103512765085892696) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7969876242132420296752) (lf 679987) (lf 679987))) (node (node (lf 1319061) (lf 8412724189696705167388) (lf 1319061) (lf 1319061)) (node (lf 11732696719620923834398) (lf 1130491476795719692) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1126021967331803290) (lf 7969687075554907602964) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105589) (lf 7969930299621600002122) (lf 2105589) (lf 2105589))) (node (node (lf 10805829783) (lf 9371999926323713490988) (lf 10805829783) (lf 10805829783)) (node (lf 13490495621) (lf 1130534358689366042) (lf 13490495621) (lf 13490495621)) (node (lf 15772442819) (lf 7969930271034297679894) (lf 15772442819) (lf 15772442819)) (lf 3162391)) (node (node (lf 15436406946) (lf 8486367067296275890234) (lf 15436406946) (lf 15436406946)) (node (lf 129207314800843) (lf 1130514568956166192) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425608) (lf 7969741127546529169444) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457353)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 102816082649251) (lf 9150611983537613340730) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 134705745166440) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 8191210142822503530532) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 9372062998708729348180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376071239) (lf 7969660049559096819724) (lf 6376071239) (lf 6376071239)) (node (lf 2007253) (lf 999907981276201030) (lf 2007253) (lf 2007253))) (node (node (lf 102814874558611) (lf 136350985551916) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421881) (lf 1130500273425743892) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202699612367) (lf 936849887495585812) (lf 140202699612367) (lf 140202699612367)) (lf 140204310388959)) (node (node (lf 15100813471) (lf 128655746220096) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 1130500274499485732) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 7010501426313609642016) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227943))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292772) (lf 126456722931776) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 1103500669115629636) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 936849888703545382) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 139652607492186) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 7305649320498383061004) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307046488) (lf 7674728344649111994430) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 18143888187405) (lf 109962706092076) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1130500273559961622) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600452128) (lf 8781623037976501747732) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162371)) (node (node (lf 11208532131) (lf 139652204838996) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 138001058676774) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288199) (lf 855785095008075808) (lf 135805324288199) (lf 135805324288199)) (lf 3424565))) (node (node (node (lf 1206988890464952324) (lf 3539307) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8707709974640019669132) (lf 9371954905720602493000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 1130531063375659082) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144045712696787118) (lf 7969930282029413957674) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1237015) (lf 8043735265026314502172) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 139653278580836) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 8560181039900245147660) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007675) (lf 8191327254005001420868) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 8412724198492798189612) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1130494776270176282) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 936849887629803542) (lf 6913040483) (lf 6913040483)) (lf 3293453)) (node (node (lf 125905692565667) (lf 1867876) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1130517867088445482) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 8560181050895361425440) (lf 66527500755017) (lf 66527500755017)) (lf 3547567))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 8486511196778003169364) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 1130534363252768862) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 8560262124484747264048) (lf 2007267) (lf 2007267))) (node (node (lf 1777813) (lf 9371972895929856196636) (lf 1777813) (lf 1777813)) (node (lf 140200686117051) (lf 1130496974353940492) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241869853) (lf 7305631310497920057364) (lf 6241869853) (lf 6241869853)) (node (lf 2007229) (lf 8781623070961850581072) (lf 2007229) (lf 2007229))) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 1130496975696117792) (lf 15369543813) (lf 15369543813)) (node (lf 59930162520101) (lf 828750302701420570) (lf 59930162520101) (lf 59930162520101)) (lf 3326231)) (node (node (lf 7046750245) (lf 9371810782835944980538) (lf 7046750245) (lf 7046750245)) (node (lf 15906513099) (lf 1130522265537675312) (lf 15906513099) (lf 15906513099)) (node (lf 136355080093896) (lf 8560054952304818077732) (lf 136355080093896) (lf 136355080093896)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 9150639005135377612858) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989323) (lf 138004682702958) (lf 6375989323) (lf 6375989323)) (node (lf 9224435015574619766954) (lf 8191291207615796346916) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11879587985) (lf 8043555121041219354652) (lf 11879587985) (lf 11879587985)) (node (lf 483379) (lf 9150593986731289870426) (lf 483379) (lf 483379)) (node (lf 6375923735) (lf 7969669056758351577100) (lf 6375923735) (lf 6375923735)) (node (lf 991351) (lf 1044946176573243466) (lf 991351) (lf 991351))) (node (node (lf 120409073901723) (lf 8043618180232095678508) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 1130517865612050452) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479582) (lf 8560145015501272629268) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445881521099734106334)) (node (node (lf 106113677893777) (lf 116561655005256) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 1130514568150859812) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7969732118148251156512) (lf 1892455) (lf 1892455)) (lf 3457321))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1130517868967493702) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1071957877524906022) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 1277980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 9371972933313251541088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709622493385) (lf 7969741114352389636108) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956185305) (lf 8191246185913173721150) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914654638235) (lf 8265096202707324796972) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624713411) (lf 1103489670912180246) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 7010483406417541988374) (lf 141302345490641) (lf 141302345490641)) (lf 3227907)) (node (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 1130514568285077542) (lf 14027399367) (lf 14027399367)) (node (lf 135805726941383) (lf 972878685319921696) (lf 135805726941383) (lf 135805726941383)) (lf 3359035))) (node (node (node (lf 95118293082253) (lf 3359091) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103503968455868496) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 882806693846089776) (lf 974947) (lf 974947))) (node (node (lf 1237141) (lf 9150539909450900865052) (lf 1237141) (lf 1237141)) (node (lf 12953559197) (lf 139653412798566) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608357357895706) (lf 8781695091172493295628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056379) (lf 7969930297422576746566) (lf 2056379) (lf 2056379))) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565910847266820) (lf 1130507970409906202) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7181459491) (lf 1071957876451164182) (lf 7181459491) (lf 7181459491)) (lf 3244303)) (node (node (lf 1026915284114751620) (lf 139653412798566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1486246157188972619) (lf 1130531061228175402) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8121032805) (lf 8560226086891635212320) (lf 8121032805) (lf 8121032805)) (lf 3260741))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8486529211176512684116) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 5682263784414951669772) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023651) (lf 936853188446388286) (lf 2023651) (lf 2023651))) (node (node (lf 14564139169) (lf 136349911810076) (lf 14564139169) (lf 14564139169)) (node (lf 140200551866527) (lf 1130507969470382092) (lf 140200551866527) (lf 140200551866527)) (node (lf 12839366271999406669852) (lf 7305649324896429572116) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 69826975227967)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (node (lf 4899528771) (lf 1130512368859136032) (lf 4899528771) (lf 4899528771)) (node (lf 13134568226422340206660) (lf 7969714100451206758426) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3277083)) (node (node (lf 162734700625956) (lf 116560715481146) (lf 162734700625956) (lf 162734700625956)) (node (lf 15906463885) (lf 134703329247300) (lf 15906463885) (lf 15906463885)) (node (lf 61030211084331) (lf 7969786163542802956324) (lf 61030211084331) (lf 61030211084331)) (lf 3178833)))) (node (node (node (node (lf 106663500726404) (lf 3490139) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1103500668712976446) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 8560289139485441769508) (lf 7315742765) (lf 7315742765))) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 102266595197074) (lf 9371972930014716657754) (lf 102266595197074) (lf 102266595197074)) (node (lf 1777753) (lf 7305604284502109274124) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 1071971072872398928) (lf 17114800375) (lf 17114800375))) (node (node (lf 981886983952629915) (lf 9371783753541599313964) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7121298999747529801888) (lf 1103509461987557396) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 7674737328758622568468) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 15100813457) (lf 1638472) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 1130525563267301412) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808365607) (lf 7674593220167616217120) (lf 61029808365607) (lf 61029808365607)) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 8486457146985404858440) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 1103509465343000646) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411994799) (lf 8560289140584953397286) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10537312403) (lf 8633913981795782049820) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276715) (lf 9371999954911015813216) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 828759097855049740) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360888) (lf 8191327250706466537534) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638229) (lf 9150539918246993887276) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 1103500666028621846) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 7010501420816051503126) (lf 123709622460577) (lf 123709622460577)) (lf 3416479)) (node (node (lf 15235113123) (lf 125359358771296) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 1103509463195516966) (lf 14027399365) (lf 14027399365)) (node (lf 8781695141208057757862) (lf 7969849211738563002400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244351))) (node (node (node (lf 10537246853) (lf 3252619) (lf 10537246853) (lf 10537246853)) (node (lf 4228243499) (lf 9372062992111659581512) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1103503968992739416) (lf 14295916691) (lf 14295916691)) (node (lf 1007699) (lf 999900284157935664) (lf 1007699) (lf 1007699))) (node (node (lf 14563942551) (lf 8634058096983858167836) (lf 14563942551) (lf 14563942551)) (node (lf 35738356244511) (lf 139654620758136) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 6051225691885624573972) (lf 122610245001371) (lf 122610245001371)) (node (lf 208915397443676) (lf 8781623065464292442182) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 1130522264061280282) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 7969876227838769135638) (lf 15369789603) (lf 15369789603)) (lf 3178773)) (node (node (lf 1368103) (lf 2031736) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1130507971886301232) (lf 15772278987) (lf 15772278987)) (node (lf 136904835916005) (lf 8560289137286418513952) (lf 136904835916005) (lf 136904835916005)) (lf 3227975))) (node (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 9371972926716181774420) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 6272559594774731063308) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056403) (lf 1071961177267748926) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 109962706092076) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751483038) (lf 1130525561656688652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8523620447) (lf 828753600833699860) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902398014)) (node (node (lf 10625612834976808796176) (lf 136351925076026) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 113812943986883) (lf 1103500666699710496) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134568226422339960868) (lf 828759098794573850) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3490077)) (node (node (lf 10994520702001000833058) (lf 8634058113476532584506) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 15906414733) (lf 138002266783818) (lf 15906414733) (lf 15906414733)) (node (lf 58830516477995) (lf 882806693040783396) (lf 58830516477995) (lf 58830516477995)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 9371954898024021098554) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756332327052) (lf 138003206307928) (lf 129756332327052) (lf 129756332327052)) (node (lf 131407411962059) (lf 1044936279626416164) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187981) (lf 3473791) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 9371999948313946046548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 7305577262904345001996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056518695862450) (lf 1071964475802632260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426501148690) (lf 126455380754476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 175926223028272) (lf 1103473178103300116) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 7969786154746709934100) (lf 123710025195679) (lf 123710025195679)) (lf 141304358887647)) (node (node (lf 106113677910173) (lf 123158187999296) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457260597442) (lf 1130534359092019232) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108474179749) (lf 8191327230915257237530) (lf 128108474179749) (lf 128108474179749)) (lf 3277089))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 9150593972437638709312) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 1130534361105285182) (lf 13893198023) (lf 13893198023)) (node (lf 1941733) (lf 882806693175001126) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 9150639022727563657306) (lf 16711688377) (lf 16711688377)) (node (lf 8120967257) (lf 7305631306099873546252) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264484952) (lf 1071978769453793374) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 18143888236557) (lf 7822320301741961707564) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 1103472078725873686) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332287299617) (lf 8560226080294565445652) (lf 53332287299617) (lf 53332287299617)) (lf 17249018049)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098593321028) (lf 1130500274633703462) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 135805726957799) (lf 7674638256163890004000) (lf 135805726957799) (lf 135805726957799)) (lf 3309873))) (node (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 8412724213885960978504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206729) (lf 1103503968053215306) (lf 15101206729) (lf 15101206729)) (node (lf 1144045712696983758) (lf 972878685991010346) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408773) (lf 105563585773596) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 128658162139236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454554312) (lf 1044936278015803404) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1040507) (lf 7969930296323065118788) (lf 1040507) (lf 1040507))) (node (node (lf 846764701413228684) (lf 8634058105779951190060) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 1130534358420930582) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 7969786155846221561878) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195149)) (node (node (lf 827429) (lf 139653010145376) (lf 827429) (lf 827429)) (node (lf 15638143177) (lf 1130507971483648042) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 8191237162221244547104) (lf 66527500755045) (lf 66527500755045)) (lf 3440961))) (node (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 9150566961834990714964) (lf 11879702699) (lf 11879702699)) (node (lf 51132995625029) (lf 1130534362850115672) (lf 51132995625029) (lf 51132995625029)) (node (lf 13651140118577370775602) (lf 7969885249331675054128) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12416458901) (lf 123155772080156) (lf 12416458901) (lf 12416458901)) (node (lf 11732696719070832476190) (lf 1103472078054785036) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1126020317460381850) (lf 6051252713483388846100) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105581) (lf 8191327257303536304202) (lf 2105581) (lf 2105581))) (node (node (lf 12819112095) (lf 136350985551916) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 1103472079396962336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 8560262110191096102934) (lf 15772442787) (lf 15772442787)) (lf 3227927)) (node (node (lf 15436464295) (lf 8633941019886220738618) (lf 15436464295) (lf 15436464295)) (node (lf 129207314768067) (lf 1130517867491098672) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355080093924) (lf 6494019616045590200356) (lf 136355080093924) (lf 136355080093924)) (lf 3490121)))) (node (node (node (node (lf 1161964990027153412) (lf 3178841) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129205167055019) (lf 8634112156672061128762) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 127555697860712) (lf 6376005711) (lf 6376005711)) (node (lf 9224444023324234498250) (lf 8560145024297365651492) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1319057) (lf 6862963500321660567580) (lf 1319057) (lf 1319057)) (node (lf 105564995960976) (lf 8412724223781565628506) (lf 105564995960976) (lf 105564995960976)) (node (lf 6376071191) (lf 8191020978444014092300) (lf 6376071191) (lf 6376071191)) (node (lf 2023543) (lf 1044943977549987910) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 139649520484396) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 134702523645972) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612319) (lf 999900282278887444) (lf 140202699612319) (lf 140202699612319)) (lf 140204310388927)) (node (node (lf 10805813393) (lf 1572928) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 134702523777060) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003056068993060733092) (lf 7305649331493499338784) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260711))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 11068532857727317475340) (lf 9371981922920320254016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 1103503967650562116) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 972878685722574886) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 9372063002007264231514) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 7969732107153134878732) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956300009) (lf 7969876249829001691198) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10478164982626875768844) (lf 9150485875051465343020) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5570601027) (lf 134702523662358) (lf 5570601027) (lf 5570601027)) (node (lf 12986944727638820388896) (lf 8781650059574266019860) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3187075)) (node (node (lf 11476967587) (lf 123159932829786) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1130507971215212582) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 882806692772347936) (lf 135805324288167) (lf 135805324288167)) (lf 3473717))) (node (node (node (lf 1206988891270283277) (lf 3285391) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8707709976289488437388) (lf 8486529204579442917448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1130534361910591562) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1144045712428351662) (lf 8560262121186212380714) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 152834129715218) (lf 8265096193911231774748) (lf 152834129715218) (lf 152834129715218)) (node (lf 12685107373) (lf 128658296356966) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 7969930265536739541004) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089211) (lf 8560262135479863541828) (lf 2089211) (lf 2089211))) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 1130496975293464602) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 972878684648833046) (lf 7181475939) (lf 7181475939)) (lf 3326221)) (node (node (lf 125905692565637) (lf 139653278580836) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1130522265135022122) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032807) (lf 7969903254934091546656) (lf 8121032807) (lf 8121032807)) (lf 3178821))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 1103512766159634536) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 8781623053369664536624) (lf 2007251) (lf 2007251))) (node (node (lf 14564139157) (lf 8634112140179386712092) (lf 14564139157) (lf 14564139157)) (node (lf 140200686117039) (lf 1130500272888872972) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321749) (lf 7674566191972782178324) (lf 6510321749) (lf 6510321749)) (node (lf 1941693) (lf 8560289163674697580624) (lf 1941693) (lf 1941693))) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1130500274231050272) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930430971973) (lf 7010483408616565243930) (lf 59930430971973) (lf 59930430971973)) (lf 3162395)) (node (node (lf 7046832167) (lf 8043735281518988918842) (lf 7046832167) (lf 7046832167)) (node (lf 14027415693) (lf 1130525564072607792) (lf 14027415693) (lf 14027415693)) (node (lf 136355080077512) (lf 828759099465662500) (lf 136355080077512) (lf 136355080077512)) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1053944579064430763) (lf 9371999934020294885434) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731147) (lf 1130512370872401982) (lf 7449731147) (lf 7449731147)) (node (lf 9224444022773874507946) (lf 8191327236412815376420) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14027071633) (lf 8264916049926136627228) (lf 14027071633) (lf 14027071633)) (node (lf 417827) (lf 9371954915616207143002) (lf 417827) (lf 417827)) (node (lf 7986536471) (lf 6051225687487578062860) (lf 7986536471) (lf 7986536471)) (node (lf 8523800679) (lf 972891881070067792) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868947) (lf 8264979109117012951084) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744817) (lf 1103500665894404116) (lf 141300197744817) (lf 141300197744817)) (node (lf 9371954918371161129118) (lf 7674728321559367811092) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099734106302)) (node (node (lf 123705863938193) (lf 119860189937736) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874311) (lf 1130517866685792292) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616135) (lf 8191093047033168429088) (lf 61029942616135) (lf 61029942616135)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059277) (lf 139650862661696) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 1103500669249847366) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13503516619794991923246) (lf 7969885243834116915238) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 126458870415456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272277) (lf 8560036924712169029644) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185273) (lf 8560181067388035842110) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 8412670155297269645356) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1103490770423824406) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 7969714098252183502870) (lf 123710025113761) (lf 123710025113761)) (lf 3285391)) (node (node (lf 12013854883) (lf 1785946) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906183) (lf 1130517866820010022) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143297191) (lf 999900283084193824) (lf 131407143297191) (lf 131407143297191)) (lf 3391803))) (node (node (node (lf 10537279629) (lf 3391859) (lf 10537279629) (lf 10537279629)) (node (lf 4228259887) (lf 128656283091016) (lf 4228259887) (lf 4228259887)) (node (lf 745555) (lf 1130525566220091472) (lf 745555) (lf 745555)) (node (lf 974931) (lf 891813893100847152) (lf 974931) (lf 974931))) (node (node (lf 12416376981) (lf 8265123215508996046876) (lf 12416376981) (lf 12416376981)) (node (lf 12684992669) (lf 136355146301546) (lf 12684992669) (lf 12684992669)) (node (lf 104576584816600607743361050) (lf 6051207677487115059220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007725) (lf 8560226107782356140102) (lf 1007725) (lf 1007725))) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 13490495683) (lf 1130512368456482842) (lf 13490495683) (lf 13490495683)) (node (lf 15504023779) (lf 7305766419586253045782) (lf 15504023779) (lf 15504023779)) (lf 3260687)) (node (node (lf 125355399856260) (lf 1917034) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328519692063694914) (lf 1130534359763107882) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7047258185) (lf 8191327234213792120864) (lf 7047258185) (lf 7047258185)) (lf 3342661))) (node (node (node (lf 113261375897744) (lf 3441021) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040452263) (lf 8634103163766457532500) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 5903624713299868942348) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023635) (lf 972881985465417790) (lf 2023635) (lf 2023635))) (node (node (lf 1777849) (lf 139648446742556) (lf 1777849) (lf 1777849)) (node (lf 864796144299262110) (lf 1130514566540247052) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 7674584206371291693076) (lf 1826911) (lf 1826911)) (lf 69826438225983)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 1130514567882424352) (lf 5302198343) (lf 5302198343)) (node (lf 13134568226422340206628) (lf 6493992588950267789338) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3293467)) (node (node (lf 1400875) (lf 9371900854828492554298) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 134703463465030) (lf 15906513093) (lf 15906513093)) (node (lf 59930564976683) (lf 8191147092427720228900) (lf 59930564976683) (lf 59930564976683)) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 8265123235300205346880) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1130522266477199422) (lf 14027448523) (lf 14027448523)) (node (lf 7315693613) (lf 828755801064947750) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 1812111379) (lf 1812111379)) (node (lf 20669939748) (lf 8634112174264247173210) (lf 20669939748) (lf 20669939748)) (node (lf 6510288981) (lf 7969687071156861091852) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 999917876880851032) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983818403986) (lf 8043645201829859950636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9445602264933595545776) (lf 1130531059751780372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690018385) (lf 7969885233938512265236) (lf 53332690018385) (lf 53332690018385)) (lf 17249067257)) (node (node (lf 15101075617) (lf 139651399532616) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745221) (lf 1103509463061299236) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 7969741125347505913888) (lf 61029808136231) (lf 61029808136231)) (lf 3326251))) (node (node (node (lf 1187973) (lf 3408231) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791027728) (lf 1130531063107223622) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140203773485263) (lf 8781650069469870669862) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408787) (lf 102265050841116) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 7674638245168773726220) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812229816) (lf 8560262132181328658494) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914654638221) (lf 9371900847131911159852) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 1130522263792844822) (lf 15235342531) (lf 15235342531)) (node (lf 141302345375905) (lf 7305649325995941199894) (lf 141302345375905) (lf 141302345375905)) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1130531060959739942) (lf 14564270277) (lf 14564270277)) (node (lf 9076843046387410583718) (lf 8191210140623480274976) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277119))) (node (node (node (lf 11610988677) (lf 3375481) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 8265123246295321624660) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1130525566756962392) (lf 14698569923) (lf 14698569923)) (node (lf 1007667) (lf 1044936280431722544) (lf 1007667) (lf 1007667))) (node (node (lf 1515671) (lf 119857237147676) (lf 1515671) (lf 1515671)) (node (lf 69823350956091) (lf 1103463281961631756) (lf 69823350956091) (lf 69823350956091)) (node (lf 120410684874907) (lf 828747003763834900) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8560289158177139441734) (lf 2105595) (lf 2105595))) (node (node (lf 6375596055) (lf 9371981911925203976236) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1130525562596212762) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 7969885235038023893014) (lf 15772475619) (lf 15772475619)) (lf 3195157)) (node (node (lf 1324114368627269666) (lf 2080894) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14698504387) (lf 1103489672657010736) (lf 14698504387) (lf 14698504387)) (node (lf 128108608659657) (lf 8781695102167609573408) (lf 128108608659657) (lf 128108608659657)) (lf 3260743))) (node (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 126458065109076) (lf 4362477613) (lf 4362477613)) (node (lf 117112149942421) (lf 6493920523659648335884) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 891820490707484740) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 116559775957036) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019871287591070) (lf 1130534357749841932) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8523604059) (lf 7674593213570546450452) (lf 8523604059) (lf 8523604059)) (lf 14093884496544365527102)) (node (node (lf 10625756950164884652048) (lf 139650460008506) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007083520195) (lf 1130522264463933472) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108474425541) (lf 7969786158045244817434) (lf 128108474425541) (lf 128108474425541)) (lf 3522845)) (node (node (lf 10994736874783114616866) (lf 119859250413626) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 129756332376260) (lf 134704134553680) (lf 129756332376260) (lf 129756332376260)) (node (lf 109412288176133265261609034) (lf 891813892295540772) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3342673))))) (node (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 8634103149472806371386) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 134705074077790) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 1071957877390688292) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 105564995961004) (lf 136353669906516) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098995421161226388) (lf 7453151215494289850380) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2040053) (lf 936857586492899398) (lf 2040053) (lf 2040053))) (node (node (lf 102815008792731) (lf 128654404042796) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 1130496974890811412) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 8560081965106489327636) (lf 140202833862863) (lf 140202833862863)) (lf 141304358887615)) (node (node (lf 123705863954589) (lf 125357211287616) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457663258823) (lf 1130496975964553252) (lf 126457663258823) (lf 126457663258823)) (node (lf 130307497435301) (lf 8560262112390119358490) (lf 130307497435301) (lf 130307497435301)) (lf 3326241))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 125357211287616) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 1103490773510832196) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 891813892429758502) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 9371999951612480929882) (lf 16644571321) (lf 16644571321)) (node (lf 8120901705) (lf 7969714092754625363980) (lf 8120901705) (lf 8120901705)) (node (lf 206716307161192) (lf 1071984267011932264) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 51129505521691) (lf 8265042159511796252716) (lf 51129505521691) (lf 51129505521691)) (node (lf 1597507) (lf 1130493676490096662) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 8781587009179482718228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17248821441)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 134702523793446) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777095) (lf 7969786161343779700768) (lf 131407277777095) (lf 131407277777095)) (lf 3375413))) (node (node (node (lf 9887652997286160605188) (lf 3441003) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399313) (lf 1130525565817438282) (lf 14027399313) (lf 14027399313)) (node (lf 1144045712696983726) (lf 999900283755282474) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 9371810766343270563868) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224218816401005428890) (lf 9371999957110039068772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 7969876222341210996748) (lf 1794139) (lf 1794139)) (node (lf 1007723) (lf 8191291225207982391364) (lf 1007723) (lf 1007723))) (node (node (lf 846763051944411276) (lf 119858310889516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734143692867) (lf 1130491477735243802) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214162190496) (lf 855785094336987158) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3244301)) (node (node (lf 3020201989) (lf 126459138850916) (lf 3020201989) (lf 3020201989)) (node (lf 8560262142083443769540) (lf 1130512369530224682) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273498697) (lf 7674737335355692335136) (lf 57731273498697) (lf 57731273498697)) (lf 3506497))) (node (node (node (lf 1216014783430770704) (lf 3506553) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11879702695) (lf 9371927890719907987540) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 1103509466953613406) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 7969930285327948841008) (lf 2023669) (lf 2023669))) (node (node (lf 14563942549) (lf 9150593952646429409308) (lf 14563942549) (lf 14563942549)) (node (lf 106115691405487) (lf 1130493675819008012) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321755) (lf 828750302298767380) (lf 6510321755) (lf 6510321755)) (node (lf 2105533) (lf 8781623067663315697738) (lf 2105533) (lf 2105533))) (node (node (lf 14966595743) (lf 139649520484396) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 1130493677161185312) (lf 15369674949) (lf 15369674949)) (node (lf 8634112179769926238370) (lf 8781623039076013375510) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277079)) (node (node (lf 126455515504802) (lf 105565599039546) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053962173398212802) (lf 1103500667773452336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108541542600) (lf 828755800930730020) (lf 128108541542600) (lf 128108541542600)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 9371981919621785370682) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 134706147819630) (lf 7449747535) (lf 7449747535)) (node (lf 9224444023324234498218) (lf 7969885242734605287460) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1450129) (lf 7084324429206577840156) (lf 1450129) (lf 1450129)) (node (lf 105564995944592) (lf 8634085152666482901082) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973270551) (lf 8559955859918876213260) (lf 5973270551) (lf 5973270551)) (node (lf 8523817079) (lf 1071965575314260038) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073885339) (lf 7084387488397454164012) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 138001058529300) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144037465621479630) (lf 1044936278552674324) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 140204310257855)) (node (node (lf 12953329821) (lf 136352327729216) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 1130507971080994852) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 7453223284083444187168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 128655746220096) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1103509465208782916) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324303) (lf 999900283486847014) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 125359358771296) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 8560027917512914272268) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956299961) (lf 7674737351848366751806) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88521223397525) (lf 9371846803936382615596) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 138001058545686) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 5903651740395191353366) (lf 123710025179345) (lf 123710025179345)) (lf 3195139)) (node (node (lf 12013838499) (lf 125358956118106) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013063) (lf 1103489671985922086) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608413863) (lf 891813892027105312) (lf 128108608413863) (lf 128108608413863)) (lf 3506485))) (node (node (node (lf 1206988891270258692) (lf 3309935) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1103500669920936016) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 8781650071668893925418) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10604437650) (lf 8412670146501176623132) (lf 10604437650) (lf 10604437650)) (node (lf 12685107357) (lf 9371999958209550696550) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961290) (lf 8191327223218675843084) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056427) (lf 8781623064364780814404) (lf 2056427) (lf 2056427))) (node (node (lf 2214846487) (lf 9150593961442522431532) (lf 2214846487) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 1130500273828397082) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778806307) (lf 999900282413105174) (lf 6778806307) (lf 6778806307)) (lf 3162383)) (node (node (lf 94569074278532) (lf 128658296356966) (lf 94569074278532) (lf 94569074278532)) (node (lf 1486237360290619458) (lf 1130525563669954602) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 7047274569) (lf 8191264183819008819232) (lf 7047274569) (lf 7047274569)) (lf 3195205))) (node (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 9150593983432754987092) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731908) (lf 1130534363923857512) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007219) (lf 882809992917844030) (lf 2007219) (lf 2007219))) (node (node (lf 1515681) (lf 126454307012636) (lf 1515681) (lf 1515681)) (node (lf 140200686117023) (lf 134702523580428) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 7969714097152671875092) (lf 6510321693) (lf 6510321693)) (node (lf 1153058959936815292) (lf 8560289168072744091736) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12819095703) (lf 119859250413626) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 134702523744288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 7231844337501482516506) (lf 57731139018789) (lf 57731139018789)) (lf 3195163)) (node (node (lf 7046832165) (lf 8265096210403906191418) (lf 7046832165) (lf 7046832165)) (node (lf 15906463941) (lf 1130534360165761072) (lf 15906463941) (lf 15906463941)) (node (lf 1925227) (lf 7010555471708161441828) (lf 1925227) (lf 1925227)) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 136351925076026) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 1130514569895690302) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 8560262117887677497380) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 8412490002516081475612) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 8634103167064992415834) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856315781190) (lf 828747003226963980) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1040503) (lf 999913478834339920) (lf 1040503) (lf 1040503))) (node (node (lf 837756402579759250) (lf 8633913990591875072044) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557171377) (lf 1130522263658627092) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144037465621381278) (lf 7969876226739257507860) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 9445881521099733975230)) (node (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745223) (lf 1103500666968145956) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 828753601639006240) (lf 61029942616103) (lf 61029942616103)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 8265096218100487585864) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513254010252492816) (lf 1103503967784779846) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140203773485287) (lf 8191246172719034187814) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5704491029) (lf 7084387479601361141788) (lf 5704491029) (lf 5704491029)) (node (lf 105016045559979) (lf 9371981940512506298464) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762026697) (lf 828755799320117260) (lf 136903762026697) (lf 136903762026697)) (node (lf 136904835801273) (lf 7969930293024530235454) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914386186381) (lf 8486457131592242069548) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490593) (lf 8560009908611962896406) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 15235080355) (lf 136354072559706) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 1103500667102363686) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 1044936279357980704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955))) (node (node (node (lf 11611021453) (lf 3506547) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1103509466014089296) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 936849889374634032) (lf 974899) (lf 974899))) (node (node (lf 1319063) (lf 8412697168098940895260) (lf 1319063) (lf 1319063)) (node (lf 864795044787617948) (lf 139653681234026) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610245066955) (lf 7674521155976508391444) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007709) (lf 8191327255104513048646) (lf 1007709) (lf 1007709))) (node (node (lf 4228112411) (lf 9371972904725949218860) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1130514567479771162) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 7969849206241004863510) (lf 15772459235) (lf 15772459235)) (lf 3293455)) (node (node (lf 1026915284114751620) (lf 136355146301546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198019) (lf 134702523875376) (lf 13893198019) (lf 13893198019)) (node (lf 8121032777) (lf 8560262115688654241824) (lf 8121032777) (lf 8121032777)) (lf 3162439))) (node (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429617172) (lf 6051198665889813790732) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2023603) (lf 999903583229689918) (lf 2023603) (lf 2023603))) (node (node (lf 972878685320429716) (lf 102266124582956) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1144019871287689390) (lf 1130517865075179532) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6510338139) (lf 7969732111551181389844) (lf 6510338139) (lf 6510338139)) (lf 14093884496544902529118)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (node (lf 6912811079) (lf 1103496268653133856) (lf 6912811079) (lf 6912811079)) (node (lf 13134550210374361710628) (lf 7969732114849716273178) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3326235)) (node (node (lf 58827831877675) (lf 8265123232001670463546) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027366541) (lf 108864000188486) (lf 14027366541) (lf 14027366541)) (node (lf 61030076801099) (lf 8560081973902582349860) (lf 61030076801099) (lf 61030076801099)) (lf 3244369)))) (node (node (node (node (lf 1409392645) (lf 3211615) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 119859653066816) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1130525565012131902) (lf 14027448519) (lf 14027448519)) (node (lf 15906726117) (lf 828759099599880230) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 9371720694350722990108) (lf 1812127763) (lf 1812127763)) (node (lf 20669939732) (lf 126458467762266) (lf 20669939732) (lf 20669939732)) (node (lf 5973385289) (lf 6051252709085342334988) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 1044953873154637912) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983952621714) (lf 8412580083304722071596) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9445602264933595545760) (lf 1130534358286712852) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018337) (lf 7674755343157132083220) (lf 53332690018337) (lf 53332690018337)) (lf 17249067233)) (node (node (lf 123708011454609) (lf 119860995244116) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333810761) (lf 1044925281758674980) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798918) (lf 8560036935707285307424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391789))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 9150539933640156676168) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 1130534361642156102) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485231) (lf 828759099868315690) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 9371783744745506291740) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 139653010145376) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 7969786150348663422988) (lf 15101272265) (lf 15101272265)) (node (lf 9187586568371679461560) (lf 7674737355146901635140) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914386137229) (lf 8265123224305089069100) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 1103503964563554326) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564909264) (lf 828753600967917590) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3514795)) (node (node (lf 1351717) (lf 128657893703776) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1130534359494672422) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 7305793446681575456800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309887))) (node (node (node (lf 11611119757) (lf 3408249) (lf 11611119757) (lf 11611119757)) (node (lf 4228243495) (lf 8412697198885266473044) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1103509466550960216) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 7969849220534656024624) (lf 811091) (lf 811091))) (node (node (lf 1777815) (lf 9150566931048665137180) (lf 1777815) (lf 1777815)) (node (lf 69823216705583) (lf 1130484879725854732) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021967331868874) (lf 7231817312605183361044) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056429) (lf 8781650087062056714310) (lf 2056429) (lf 2056429))) (node (node (lf 6375858207) (lf 128654404042796) (lf 6375858207) (lf 6375858207)) (node (lf 14295834821) (lf 1103509462390210586) (lf 14295834821) (lf 14295834821)) (node (lf 15504007363) (lf 8560181045397803286550) (lf 15504007363) (lf 15504007363)) (lf 3227925)) (node (node (lf 11678310562) (lf 139654620758136) (lf 11678310562) (lf 11678310562)) (node (lf 15772246211) (lf 1130511270421233712) (lf 15772246211) (lf 15772246211)) (node (lf 136904835915977) (lf 828753601907441700) (lf 136904835915977) (lf 136904835915977)) (lf 3293511))) (node (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 9371981933915436531796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 828743704692031500) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 936856486981271620) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845128286226) (lf 119858310889516) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1144019321196232862) (lf 1130488178797658132) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658228184424664121374) (lf 7969741118750436147220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358953199)) (node (node (lf 87046201075363972919820304) (lf 109964048269376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 1103503965234642976) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474425509) (lf 936849887898239002) (lf 128108474425509) (lf 128108474425509)) (lf 3178785)) (node (node (lf 10994736881380318601250) (lf 9371927876426256826426) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114362766885004) (lf 138002669437008) (lf 114362766885004) (lf 114362766885004)) (node (lf 109412288176133265261609002) (lf 936849888569327652) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p35080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4e0d9821898cb1cb45d090011fa62efc0f58c1318de00a402183b9078a037461f8c65091e2d127f7c6d30d9a3fbc17b47358e6a1d9c066472da00220ec119823917aa2fbc128872d029605cc0b7816b02ca31ac5a28b63170a3f5403f806700fe304c8098ff88e5b1cb40908ff116c6304c809c0ef01d22e140918b1e9fc705540664fe182623fc2396c72d1fc53f7e2ee81d48e5b3fdc0399001107608e45f7807f1fc208cc5ea82510da61b4436682f7060205ec3bf872d0e9e019c7ea8fdea0032bf441d900f20022e1403c826920262f5480b901902e605bc0b58c6b168a2d8c0928fd51fc23fe4033825903be2efa80cc83b201e09a436986cd2031405e41d900f04d21b4c366901720333fbc17d501795fa20ec8079001170a00547f98b63024a404c5ea86e10dbe092c0d58bbf04b2006403c8fe10da21b3c038817302de0f9c6358b45189a3f5404f90078996401a80ac86d0edd404e57e883b201e40045c280791fc209a410d86d30da21b3c366822f04322e8400a801900423fcc5b18125008e1d0c396876d20260bec038817302de0f9c6358b45189a027c2658100a02720ec7f7900f8dc21b7c36986cf04920934137900ea0230934807c1ad0431403621385188faf21ac3eb500b8ede40264368750a00f04043b790058e62400e3a88066a003059436986cd04d20c4c17d483b9076304a3f6c773109a1fb27ffc72d1ffb1dfc0be4ff9813e3fe27fac17b1fb7019c7ed877e9fe31b4c368811a90771b4c3668ff1061e20ec5f7830d05f601a4142430f8da61b340b2830f05f520ee7f68bd5107608745d0821f1fea2bf27fdc09f00ce3fe63a787510e5a1cc43bf876f02fa13dc0804ff78da61b3417f4ff580661b8404281cf00c2005407481431fe705ac7834ff190763fb45ea86e10da61b34035806f04d22fbc10e821f17422bf4019806105ee0c3c0e780e9002a3c1c0a1478d8ece21343c648958f021d76436875c9077225436986cd05fe20ec1398269177e2fbc0f481d117413fbe1868c129fdb1b4c3678fe49fd7020462c478f8e6e1e3a7f4c881108b21cc4224fe78da61b447ee4fe584de08527f1cb851fc6304a0e8c1d1002207627f1c6d30d9a0c3c17b4fe182961b4c368814d029e2d8c7ee8b449fbf14646354fdd8152047a7edc86b0e9d3f660908123024a2c7c57e8fd7806201827eac6d10d9e105c2098fb7987e3da4626483b9fa60b647ea827304d22efc5f781ed18de304c7e4804301ea037441d8fb69fab1b4c36682ff112b05cc0b5816518262e145b18c6b0dc21b7407a80e918ca150c58f81430a3e048c44a4fd38da61b347e8c06900d60bfa7e7c2731f9b06ac0ef4fcb835607827e4c6df0cf219a4016802f0b1d3f1e34786f91f8b3c143524fc386620e127e0c0130032073a7dfc02f1e5d3ef604280429f6f3edc2f089649f771a5437c874190fa1d047dcc86f0db53ede36f86790cd20d842c44fb5811e0a22783c6d30da2047a4aec42b0a3120ee5a28c650d9e1b3436185c305f2258c783892f0bba25742a886910d4e21743a0883b091e167a783c4a718c90be63478f0685ef0be403782f69f431a2c1af8480836f3e843d941b5836a06dc3424f8b85a63e2a39fc73f10cd3ece02a84049f631a3c3d54faf90be1ea643987a89f5b09ec1824fab8e5a1fcc21b4fa780e6145a295c6db0a563e9c4384fa98362006a7d3c873104d3e9606181428f571b1437d473d8f560c1c39e87c49f4721f47d0c87f0f4d3e7e14f8f5b8db63d6c3d54f9d89460ddc76d480390c6200a7cdc6cd0d361c5240ac87f10293e660cb8546901321fc4044f978da60b0c162829704253e5643187aa9f27005400b85669f2301540ca81449f1f06ec7c6c27104253e2e0c9805502893e2633c866b1e393e1e13682129f0b18941b383fc9f0718847c0c3e107f93dfe3528f7d8a4e20a6430886310513dee34484809ef31c7435d4f77893e3dd6228846e9ee706bc0d68f669ee30b0c7b381ad1edf09bc1094f6d88563d3a7b5c2eb05853da6212833907cd1b0639186c0858f1b4c16682c69ecf1b4c1634f658d9a1c847b1c2d10ddd3d8642687668b470e0c2d185ab0d093d7e0b880ce9ebb1b6c4198f5b90c621d20d8c1af03621a127acc42507013d5e21383e69eab1ae434e83889ea710bc03a4f51814e11827a7c1670a213d3639286c09e971a7435f4f49881210e27a3c3c300853d1625e86c09e871a1c3604f418d0e1a6c35e4f3f8a6a3cf6210844c9e7701bc0d04f398d9a1b3c3698a149e6f17b42f3869d0d7a1b743424f35811e010a799c3bf00853cc643587f28a7b09ac32645338a7a1bba289c5330ddd143e28980710a1d3c9e20f8f269e5f02441dd80429e5b059c29a84210a293cae20f83b307053ca620f83b307013c9e1d9844c9e4b1b6c182887110e61f0a39dc8750e7a1eac438873b10be3be2791c6290cf619b4790c2d50ddd3c7e33d866d1e3b0b4c3774f1b899e3c6636d88151e2f21fc4374f1584e20852789c1b304213c4635385751e1f217c418c87310613c3633d866d1e1718a43774f0989ce1342225c443089601d2783c6a70df23c1642e8f0390fe21f2780c0b102313bfe2528efd894229b277dc45908b6006a77cc6a91def195c14e41e7836609b40f34ef589ce1b2427b8455099d3bce25284a7132d) (ReplayFast.packedGroup 6 0x410c2658bcea21b2f1412e8c24a21743845e74b0796d6048c583510980d201bc1445061a06a41845b143d58bf20f52470c6d10d9a1bd426588e0a1c7096c8714f318a423cc2883d0f3183e05945c051058bf20f42872c6cd0d9e43921e6c25b055a00240058105079a07fa80bd017187e10446265103983e05c459851018e9e019a487c303055a243a87fd0e904aa2f1287ed0fd04c2098c5d650fd977e097c61247ed8fda311a87dc6d10d9a2f145e486f509962a821e9c41b029643ec60b84cb0bf20f4a87dc6f5055a0b9287cc5f913f543de10d8214a1eb01bc32550f382ce05cc5b850f190e6215433250ef96ba059c5a350ed875e11324c1c6d113050b8615682e0a1d701c4037905698d301bc36786d3034606a463450e984b609445ed50e780e201bc36686cf0822105461c8c6b21cb16d432750e384c62f52870c52108753f5620d8fd4a1bf1b4436686d313720b744b750dd8826019a86dc09f02aa0ab407f90bf20021dc286cc98b13c94026006806720121cba86bc8230f35433e8678b62a18306b486050d580e61132869c521081a3cc2868c7f30875433e1568bd48fa3216c3e850cd835a09223f0c7c10fc1432e36786d304620852864c26b0c95408e8118066a18f00cc11990c5835a073a805c2ad00ce402c07f4f3180ce10ec798874ea1872f041568bdaa1831b3c369822f042d42fe04f80cca17b0ab40fd50bb89ce115427b84d0a17313dc55950b784d20bea852c06f2149421e8438066a16b1b8436886d304ce0a140348089023642ce78380a3029142c613e8308a15f1b8436886d3001e00dc019811d023e05840a450ad84fa28ba855c2dd0609425e36786d3212d42a643987b4a14f40043c150a580d20a32221c6d10d9a1b7428785190886151a851c093051942863fe87c10e99427e20f909d86620e023a5c79b10461d2a84dc267051940be0448239205d42660ce8546a12f06cc1368218a12b08e4144509384ce077a848c6a7211f1b6c42f887310e11e4e4288792a11b017c0a4508b801e00a4844c14902393f6e7ed817ea10f21343aa50858dc21b7407180e9063d420e37086dd01aa034418f5081816a0a7a39fc73f100941fe1338fcca0fb20a4294507b83d22e3a83cc68f0d4d41de36886d3023e046c3708015001e028c0e78239029141d6440881790e6205a430c86310c141ce5a98fe71661200643988009e730a4c14f4c6984322f12500c6d10d9e1b4c79c89fb142628045038a0d09f21714634498b86021b3c369898b12ed41c636786d313ca262e36686cf13b20b744c546fb8d2e13ec37d506f85260a72836cc17082a3092835c16b05fd41a6051811e8e771cec36d4fe782d23f9a833c6d10da6028c09a811c9fdf021c7f750658846192a831c87f10fa3ec2830cb4d0bf22d5a82fc6cd0d9e10bc325505d884601d282dd04f05fd41660429020a0af1b34367864aa0ab028c7f950538356073a57fd05315fe2b7c0918ae095ff04ac0928afea0a72c045a3812915c5414636686cf0c8d413e038864aa09b101c325504b96ea053c59c503d852640f2824c14b16d605340a78b4d1fce2ca2823c06720121e5a3cac86b0f2941160148fbca0871b443678bc91ed22f1a820c1a90b3a07723c5c85b0f1540fe0418066a07b0a740db82b28f6721fc3d94c3d8b2e167461e503b80e20bfa81cc29d206f3ebc35350358d9e2752819cbb30b3a30c23a2c86d0e893c5e33286db1e2e214a3a0c7410df540c6619902718a940be0198060a05b1e24815c86d0f2d40a60cb8324a04f10ac7fb502580ce0124811c74f10d61d0a810c02900c1407e37080d7203b034c0a1501b8dc24066014802b028d405e20a841918611ce63f080670e721d62809c75300cd403e03383790ea63fee42d87da9fef1b4436685189fdb1b44367841508322f8c7b48be08fdb3da461c430f8e5a1fb41878ff69717027c8034b27805a3d1a573c083081e09fa398c41d00e90c3e8078fed04e61b8436986d10d9e1b3418782ff03be01c40a5817302d600640d181ab028a0f9c593873116da2d3c5768b8b17822fb45f18125099608844494731a0263fec398821d043e2b9a7fdc25716ea2bd45ab8c4700fe049420d8ffaa0271b840a286d115d62e1c5a68b6b17922f3c11181250996224a593c16f1fda2c9c59447ed84e63f343f64ff78dc21b7436986cd1fee059419282f6a00f1cd4033500190b61d923d2c6cf0d9a28d43abca2f0c5a28aa39ac7350ea91cde1d985b684ff019c3ab827f0e6e1e927fcc033039d3fbe09c8fd69fa721ac3b147ed8fda20ee13981de8fdb1b8436f82731076091439686d10d9e004400a80191fe63fdc0348071029605cc0b2806107ce050c09087ed02de3fba3f6c0151fe6068c37086df04e620ec122825d1ff23f4c8008b4f17da2f8c04f841b099617e41e987ed02011dce4268772a003087439880e917f51cc612e86d10d9e10542fc894503fa1e5c398875100ce01fc5a384cb17013f4e5c58b4916ce2e6c5c9809f00fe3f4a7fbc2731fed3fe637086df04e620ec12286d30d9a0bfc593c0151fe6006436886cf00e205cc0b783e716562c9c5908b39168208742fc84cb12893fbe5948b6b17822d345e78bc900fe095c04f8fd38836401a41dc6d30d9e3f4a396c6e10dbe1b4c367883b0e5a31941398fef048a)) (q (ReplayFast.packedGroup 6 0x2a842168c5d84d630c60478074954345d48c18aa1223a3052550d18321920ab45508b29222e30c488b84cb1872123c0788c5c95432ca488b8aa1186330c42498c4696531b44369896e9543101c2659117170245a404f8081200d2086135808f104227e6216807490432ca48c18bc709262f3a172c0d71042410c8308fd913f2409c1b891750da21b3c1728c1716e2444461285f90fda0ecc80f8aa111b6049457947ed983e2dc436886dd0d9e151460c8521151d0b96813837120c20ab487c903116ea1fb47ea86f5140a0b941d98067154201e457a5031855a409c1b886d10d9e1b4c20a85f913f6132c8898b8110da1d44033807901022bec81883b3154143e6156902706e21b443698b851f6e283c1d9901f154222e40928afc941f31ac36e90f893f3035c33886790b821b8436786d313f2305c5d68c15184a45642ce85f9141a03ec80e88ec93f31b4436682ad13f2313450786f522f927e636886cd0a320ab436686cf0da627e42fc8a150dea44c24fcc6710cf2170404786dd187e31ac26589f9210643e62a2916718b13f6606b8fd901ba2fea7ecc671208619e44109005204e170421084f522ea1b3c3698fd9175a3054612859d0bf22a7450680fb203e23b27ecc2ad1fb244bc8184fd9855a19c433c85c1080e1b3c3698fd90bf2444c506886d0ea2019c0408b690b3a2dca7ecc40700da2efc5c281a90102019c3a8886d0ede1e5c0fd821b1fb203fc04e80d3163d401687d8371083e401460b8c47189a0ab437a8a04a00b1b742a2840722ea43e460f8c6b170231540409005222543e636886cf099643e48b38b71184a14842fc8a8ea2cf1b4436982ad13fe27dc2908b84a1f701b433c86710b8210c4219908321f6305c6238c4d055a1bd450750fba1f6307c63582ad22cb17e489850fb8ce219e42e084cb21f227e454e85f9184927e636886d3055a27fc4fc8bbf0b3231ba841c3c30bce3f24021504381ae46148644bcd8996459a583cc1901022dc2410c0d7179246245ea841517462d348ba86d10cf219c43668b6b160e2084033807901022bac5e58aa107860ecc2dc8c3d21f62f3c2228514954300a479a48218da21b3428c8755109a20843a8886d0ede2dac5ea841517462f145e786f5099613fc841852102022a840049042960f2dac5e48bd5082a45d433c8671160e019c0408bcb22da108420f9177179e170487d4b0797aa10543a9885b0fb62c1c5e7916508420cbc8bb8bcb06f20e4c06f8bcc960f1d44436876f160e2f128c4c0d704d6023c8c28074a2eb45d412d8259175945d68ba8bc4a30b46148c4518d97f6462e2658c08a31301b48c3c26b0519461636e86e101ba0c7a583c4cb160d460e21790c8a30309a417f517f880e10448728c14a2fb14646235179860605ea5a2d179168943fe5f18bc10bf22fba874d0e921fe2f028bdc5f9179545e62fc8b28a2ef2f542ce8ba2a2eb097c5d1516fa2de01d28b9c11f002a424a8b7c089012605228aec4232191437e0ad815f16823f9c5ae4a9d975a309436886790ce21b3c2e08c150b3a2a72550c6d10cf219c436683710b3a170455086f522b9413636786cd2099260e86f8982a2d70c0c4c147ed8da21b3c3f64fed9fda2fba8a5c07305fd451e36886cd0d9e2aac551862d153d319687e914b18c943e68a3916b22da45bc8b889ff21f145c660c841f182927fe36886cd0da60ab437a89fea2df45ac62c841f187d45b65e5841f178d45ae211842d186545a6217842318a943e636886cf0da630e45e78c6b1ed20ab487c8c469e6313d40fc8f30a14f429c0c043d5865e0f528b3c6d10d9a1b4c4ff84fb13ed45965e7842b178d458e19783cea2c3055c0ac8c1e83f310cc36e81770a4215140fc42df96e2096c5b541f98da21b3436786d313ee2a5454781f905be2f128afc521152145666128bad0da219e433883710b8245628aecc55179e456e04b9154a2b3167454f515790da1fa28aac26500e9454e57990cb178945468658400960f033c0ab80730d9e1b4c00a8099014208640828101055a2c1a8a7c0892289453636886cf07cd452e12b8261174945262fc8976a28f10842158c32a28b099c03a512f988231642fc912ea2872bdc8658bcaa2271dbc3cb87e9222544be1b886790ce21b3c369912f1769439613a90e4a1931b3436790c8a283450428c513d8d9a1b3c89e505784ce415a8a0c42b085e30fa89fc06d00e60a22889c157222544f613a864aa27701cc28c51398842146289bc25504be2e9289ac6d10d9a44ce2178518a2632ee463586790ce21b3c3698c39225f17042ce8a0ca1970994865512d8bee3c5a612c72d18493eae0338fab0e9d0b9637a82ad02b21d5442687bd05c944ae036828c941f313433c86710d9a1b4c2e09033141d281662086cd0dba1b4c2a28b750a422812894c0670ea6216c3ed83790b26191a487c21f121d449e36f8400a24b09dc325512388461b34367912184e2192a88fcc6b09262d1288ecc1f09262cc288dcbcf15d62f2c26583ed1791446659b8bc7182a027c1568104a0871d4443687e9079e410a841c6d10d9a2f145b58b07179e2f5437a84ff02f2420c51047598eb2019a88bcb4109962ce27dbcc6b09963eda88acb45082a2ce2886d0e32219444e1e691049f6f1b443678fb6a2231b443678c15183e3da42658c16a21f) (q (ReplayFast.packedGroup 6 0x2bac5b5812500f60c0c0bf88c311821e141e59086971f1d540334b4b8dba1b840658321226e055c36786d315da2d2c1568b8f179a132c5c0830300fe27941e580670eaa21343de82e0979b1b74370832113052e3e5f68b638996260a5a5c0450dba1b84190843317822dac88d916a95db1b8436f86d3049205145a582ad15da2d8c2658b81121e2bea5b1c6d10da627844898303043e2b8a576c6d10da62db45768bed024a132c45c4b4b8da22f045758b6b179e049418184cb11812b865708b4b01de2eaa5a5cae117460ab40658ba50dc21b4436686dd0da60c845b4830313c2132c8998bb895c3032c570913516952d6e204903e969744dc0ab912716b60ab40d48b4b18aa10240468bed0106019c3a8886d0ede1e5c0fd821b20423fbc0908b19013a03fa5adcbcf1697132c590c0ef15e71b8436e831d13052b8606591370dc21b4436686dd0642449c89989cf810a055c4bb82ad03522a843a8886d0ede1e5c0fd821b2042273c090810301fe027c88b4aa1953a2f945bc8c5500fe437254ec40900ce020c0408b6c939f0214370901d204125de36e85450da22f045b58bcf179622c618180fd8996148450e40cb8d9e1b4c07e806f0296032c5a98b571696097c875906116c643048658215082a2d24570821b00420b9403c90ef168e058c0788b21091a2d6a065c0fd00de1b3c36980cb11622eb44bb8bc5218208645c790f903d6308a4bbc8b1153a41b461290fd01fa2eb46348c170196052c03485f912ee273c8798bcd07662a84579807900ce1d444368797008607f40168221171d2f3607e80cb153a19c403880690cf21b7c893802920860ff42dc8bbd86620eb41c149cf82ea26e60778bf092ef01a40b1817111b522c606580fd00de19e433886cf0da62a744588bb3189a25dc5e4821921f216e4625859713a125de36982ad12f122c654e80cb01fa01bc33c86710d9e1b4c4588219003226e445890cb224d22c607e897702ce2a740658069139e0ecc55088b0941f17e486c48b18dc21b3c369814511620ab450785f9131622ec4f2908515fd283e3698b8515fa049445048b18da21b0c36686cf0da62f545758b6b024a22a445088b1104222d24e7c9cf224d25de3388a9d01960dc407e806f0cf21b3c36989772196086400c9127137343e42dc8f2a92ef26e41568976937326e45ea49778da21b3c369897712de17e47db49ff899627fc5074bb18dea148454a4a9da1d603f2506c0f513f3151c28749cf82ce01a436886cd0dba00a4287804311db12fc2a348af8a4227da397c2ad1799032e07e814b00e2432480b90fd115e305c5d68c25182a31a419780cb1662027c47685f9178a454c8608b8f00420034397886d0ea2019c2498079220d23b63388bad00e243246128c150b3a19e42e086e10d9e1b4c54e8a0d099603ec60f88ed17e2059c46cc0e90285032e5d680712192309460a859d0ce219e42e086e10da2032c0b1910316e2132c54e85f9178a454c8658125028a2362457c67101fa01c486486790b8240cc81880fd00e2432433886790b8201a437089cf02ce30fc4fc90cb028a22bc61e8bb10b2a420c5de4c3d915e420c61e48af8da21b4c4ba89b101f622ba61fc6710cf2170437086d10da62efc61f908318de16644ba89b1219e03ec8658145115d273e338910f206203f403890c90cf217040349083139d443e07e86e10dba058c0b880dd063e462c4c150318ce203f403890c90cf217048189033989a40cc4e8503181fa01c48649127219640c44fcc6cf0da627e487dc2ad229140c633886790b821b7c3698bbf187e433c4ba859906ee31bc4b58b29877e0ff207ec0fd04ca432c5949031224d43e6047801120870ee40215031812e107c03a4b2981fa099486586df16522f1c2004b298da603f4367826504322ca404780750862004421f8042939f19c433c85c10da2273c5df8bb117722ef426585951361273e36889cf136230f488f8c3e939f1b0c36686cf0da6132c26684c918d630f44e7897513a6407e2fb85f120370aac3798f16a00b1b343698fd9916a228416e88a2978f025c5aec42100e92ca607e90cb0dbe4574200497d802a033a172d023009503f633c86710d9e1b4c172897d20c2055c8b08c17175a2f1461290270bf2170460a8a9d0b3a03f4506497d92fa2d4c8c190de92fb460c8b042e58da21b34172906116ba2ca44be8c17184a023c2fc8bf101de2f1c28c88db86e21b4436791110fda0ecc021802b0052406c57f88da978f10ac802497d8da21b3436982ad178e31344be86f512ba311a5e3c371055a1b4436686cf0da625bc4bb84cb0bf245046354b2996ba0b9483086710cf21b3c36985c11652305c5d68c15184a023c2ce85f9153a283426580fb183e2fc4476901b008603d40778442965319c417286790b822d7483086d3055a2ca4626903312e92ca65ae82e520c22ca47fb8421055a01b433886790b821b7c36786d312ee25d42fc8bbf187e166420083fd18de00a47994b29855a2ca4265916518d52d7617290610da21b345e28bc917aa27e41b8895d13712a86014804293731b443668bcf221e1bd44dc49f997aa1b4433c86710d861b3436786d3178e17048bb89751362274c4e788218556133426486f30bee17c478b42e585ca09ac410808f13f22c848c18b5509262d72410c2e51042) (ReplayFast.packedGroup 6 0x457413390970dbe0a2410d824b008a00a4021838b2126068c85e914322162daa065c0cb01fa09fe0778b50819703f40658b53169e1b8436e8321168e0c0c4c640fd81fa26e407e80cb182e2dc40a6827f20da0abc5ed8b71175a309436e86e106421b3c36983d307aa08640d6907a87ab01bc0398ff687a701fc12980670ea221b43cb86cf178a06a42fc90ad03f90abe60b8c1f09960abc1e983d5184a19e433885b9228d0f5604886e10dbe1b3c36983c3164e010c0088029049a085a1e9cc17183e132c1578091086630945b8814d17b601fc5d6825320da019c3aa884d0f7a1d4443687e9178a09e41ea83d322e201d2157cc1f16e21b4436e8c190a8a457a13fcbad055e09fa170c02d00850abe21786cd0d9e43d47fb427f983e132c13f9123178a02445ed86e10da21b7c36786d313fa2a8c0fb8947048a07b45938c2284ff2dc40a68bdb00fe094c60f841300ce1d3c435881d099618ac36e86d10d861b343698c190a8a1fb429089f7152a1a5c37c887d110221fc439886f0f6a215413f8293056109fe2fa85fb055e1b6c332812708a213ca07ec0fd179a22c406586d10d9a03f41708f2d02ce13d40bb913702ae1b0c61f8821082a230c13f8af3099226344c58bff0be2020c5ad86db0e9e21c443588730fe6209c7a484370a3614a428a839308562fe2461c0ef17b1230636786d3055a283a410c0ef18251e964e8862d2069133626684c91e2d1e263708c3c85c303f45e682e101fa2d8c60442e18dba032c370831d04ff03bc07ec8b1019644dc0ab86e10d9a1b7436786d3064203f403782e117c631345ba830300fe41c44b48991055a18bc5e490f704fd0b8607e806f0dba1b84065832111621b3c36982e1042a0aac3698979130603ec02f900485c31b743708321226e1b3c369878905c22dac87d8b8485c3260c26484cd02ae1b0c36686d3060601fc83883cb00ce1d5442687bd1042055c1708bd48f131b3c36990ff21864362379c6d10d9e1b4c4f089e5099617e463540fd8dba1b840658321116244dc0ab86d10d9a03f45d98be3189a2dd4181807f0de61e2462388c117c62dd403f86e10da21b343678af5028a0aac0928073118e230c28a862f0a363f6a3c4cb75189a055c36886cd0da63f5437a8067144227ac3a780fb10d61dfc0bd46f397c62dd418186dd0dc20c843698bc902ff0ab44f340fd8dba1b84065832111621b44366817f0f1203f437987a516d2146436786d300e6085411981e916cd20862fb85f112d2406c4c847a5a26e1b443668303104214645df86790ce210ac2e087a490430c0c0ab86d10d9a2084460c5190d9e1b4c0398421042a086c1198ae703d22e52410c6d10d9a208428c48b78a360602410c6cf0da601cc10a823303d22e8207ec6dd0dc2032c19088b1104222dc07e8b63177122de36e86e106422d8c5c040fd810a00a436e86e106421b4418188b7143e1b74370832116c60c0c4608ae90cf219c407e90430b71230626484cd0cf219c436186cd0d9e1b4c2e08c390b3a278c516901f145122de63584cb22d5223e37a8a2090431b743708321028a20843708145170a2e0426588e115e603a457f48218da21b0c36686cf0da60c0c4478b6315f6049446088b7118e2084461488f8da231ac57e84cb024a230207ec6dd0dc20c842a280fd170a2e04265914681fb0c0c3d286d118b203f463547898dba1b84190913702ae1b443668ba51fda2fbc5b18bed0de600a40428519084210ac5f28be1153a0cbc2ce875310b61f6c021838b06f11bce36886cd22760aae37086df0d9e1b4c808821482ff1b7437080cb064222c489b81570cf219c413c8789139e05fc0428075080e108421585c105560ab43798b5b0ea221b43cb888f0352444c5df488f8da607fc2fc8b850606279a155cbd516d60c0c3d2417f819622c436e86e106421e2436f86d3049205140bf890f139e1b443669139019622c436e86e106421e240a2817f139e1b44366851903520ab489b8157080e10ac155886d0ea22a74379d12f18650aae1568797222607ec10f8afc82ff1b8436f8249226e1b4436186cd0d9e1b4c5ea8b6b15d60c0c092817f1182223c45b88c71186139c266861b05561bcc89649cf819622c436e86e106422c845a58aed226e273c4ff8bb88f1344dc36686cf0da643fc5d28bc121863fb45f78a150dea444c5f6886d0f12409c8208be0916322c45708bb517992b863678ae104e21b348274bb58dbe1b8406586cf15c209c43698215043206b412688b1010e01d421780ef23162bca458cae10da609c43678219035a032c4588bb317c607a45c948b181961b3c57082710d9a413c36f86e10d9e09c43698215043206b412688b1085e021403a48b18dba1b8419086d1143a021403a84230a8a3edc5da8b6911622ee27dbc6dd0dc20c844c184cb03d22e6a50ec6d10d9a1b743698b6d17da02142658075084615145f28521143a27dc16e8a9495c31b3c3668ae118d301c487a4ae98766010a487cb69121e2ba2590c6dd0dc2032c1908b4b12ed2b860658ae116422f360778bfa96432f241568be30dc21b4436686dd06422dd418191330da21b4c4f086cd13d613f46234ae181962b845e68b210da21b3479684cb181303bc6044c3f8dc21b7461ec0ef06392f3657084230da21b3428c8b4a82ff055c36886cf1782)))) (q (q (ReplayFast.packedGroup 6 0x54783816d1fce40d403480f5029601c436986d1023a0f5459c8c430a2b123462343d58242099c84b9057221a0a34180851509e60f547fa451596d617e45c243d58a2a02048bd43cd82da2f1a07ec0cb01fa1b443698161023e003c7f0827f8dbe449c797840281fb032c07e8c170dc21b4436786d304fe432c1328219002a04740a480e917e109fe16f808f00860e2c5b880f920e6053c81a9175178a17e4612915d18322c1c20480670e9e21ac3f98bf1081203d460e81d98a4a10d20bfcbc30bf2304a07ec0cb011e1b8436886cf0da603f486582650432005408e8149210a0a3207ec0cb1fce19f404782df008603f487e90350dc219e436e867b03b20c7c13f81bd02fe3cbc1d983c101ee0d0c051801a84ff023c13f42df80560b7a0bfc08f1fce1b8436f828f0496419c01480f70086130c0bf427f8da21b4c14683cd00de41a20ecc08f0cd219c436e80e901ea09fc16f804307861ae40ec82a685bf1b8436886d32115076615283010cf219f413f81d9037a03a40478fe7206a19ec16f83d50052010c79783b30686006c04c86f30bea2ce2379cb450beb056c33c86710b7203343b2885b0f760b8c3d28bbf174207ac63743d58dc21b7c1258149051201bc7f842df87860f547e485ec83b303a404786690cf21b7c0168b271e5e162437086d10da607540ec80150472422213fc0f501d2023c81a86690ce21b7436f82df04fe00a402185f5054e2ca435c45f581d23f9c152817e84ff1b840a4827f1fe105fe01483d502fe2ecc5c981eb189505fe5a2815b0bea17e458f8515013605fa2facba3170e07ac5e943d5811e010c33486790ce21b7c82183bf0b82163c2f243cd8dc20a34147806f047205247f842df81d2023c83b806f212a09fe0b6814b206a3f9c37086d10d9a1b4c1ea8149023a02640bf8b75189a2c446238af50dea04ac45a417f968a13cc80340fda2ba1b7c8a880cb01fa023c135817f051209ac36686cf0c9601c402f8ff083f30714788417f811e09ac37086df05bd03f6065907700e24322065c0cb212e03f4830817f04ea3f345a78275169241440f785a916c105fe07e8b570196425c83083d316aa0cbc208827516a62d3412d915d079a2d645b0839502fe09fc5a3417f8d9a1b3c0a88081225103f60bf8bf101de03f20bfc17f01fa032c0fc80ef0de617d460946f384ea260c82f918c83f303f40fc8c3e8bf706ac264c27503bd07e607e81f902fe03bc60984c90beb23045fd44c981fa03bc5fd80cb01fa425c0bf86e120fe1b7c264824b0052035c04990930346099c0f2804303124514203837f0be913260498267051107e607e8bcd01960f4c8ae80fd0126099c0fc817f0992035c84981a3051a17d607e80ef04b6055c06590970da21b340ce818f0a1e408410d90bd0f36208c3ba87ef2316458c88c44c98126099c84b86e10dbe41fc16f43cd84ce1b3436785a90c8d05fe06580fd212e03bc5e140fd82fe305c0659097178a03f41e68c250bf21b8436886cf0da6284455180fb17e2236447843cda2fe2dc40a68bdb00fe425c87483d3182a019c3a8886d0fd20cbc89e842f183e0abe26583ce82ff1b7437080fd0642032c84b86d3055e2f8c5ba8bc9060605fa157c4c901220f3457480cb01fa1b743708321055e13242fa83cd0122425c33486d10cf219c436686df1e5e010c1e183c10b6e16242fd84450a1d17ee33886dd0cd21ae415686f30a86280487f85f906062e122fac6dd0dc20c8484b90e917aa425c5e08b6b060617d45e7807f082a055c36886cd00ce1d3c435877f116e143a2fac6d10d9a132c44744f38812105462c44c9819603f436e86e10642425c15783cd099213cc36886cd0be301a4036851889e7425c36e86e10642132436886cd008627e436886cd097e143a264c97713fe0ab45f68b8106061bca157c0cb0d9a1b3c13a9065055d0f3636f8029005e100a157c0cb04ea03f436e86e10642055c84b90e90d9a1b3c89e806d00e210bc5768977143a00a455087510ea621b442d876f0f2e1f6c1e68647212e0f4c0ab8593055e0e2c02142af83f20de461c8c3316e6132c0418f3081fb132407e80cb09e6023c13390970dc21b7c144907f055e092a28acfeb170913ce04782670dc21b4436686dd051a283418f44c981fa032c133905e87ab0f545bc807d15c50f56040807915ed07e62088409186503f6065909701fa305c5e28c1f011e07e461285f911b6305488e80df091630720fccc1f07a63054249848b1662037c60e40fd8196425c07e8c4717920ab40fc8c4d0dea2814065909717922dd437086cd0dbe0abc83f8af5028a092c5c981250442227a0fccc4716ea1b4436e86d322ba15146208a050a4213f44fb40fd819603f4047916104ce425c37086df20fe07e415782df84960a22157c08f04ce19e4338802900860f0c1d985b703c907e616f81f91702020420482ae85bf31544ff8bca855f1b742a290e3055e07e46358bcf055a17e40d3904703fd07e636e85450da21b3426589ff17aa2ec45b540fd8196425c8ae81f909920f5407e41f984b60b7c5e78bcb099607e2264c26720990f5636e8545212e0f5462a872f17950f5684b808116d61cbc5c043d3885a439207ed16101fa019a157c6d10da62e1c5cd8b67055a132c45740fd8ea221b43cb874f10d61fcc370907f011e) (ReplayFast.packedGroup 6 0x278e326864b0aba184a050c0a1019d1d4e0b7875293c3164c1c149cf802e0e024dcc17d009226463a28780918f10bc463498b88560e224c1c2771ea525de215838692d3155c309490f8ebe1d1a470c55d0b79236e19888d988560e02463c71110f5230e065810085630a4c15848c18b26179a45bc7f1087922c683781b7056122be0488f46913f00640ea488f883e0e02120c52502f908fe120823f0ddd21fe18886ee90fb1f9c7fe487b84ee193243cc46b017121de7b981ce90eb0bd413b871290e70ca41bc424780e60bd2121c2470dda090a438c033010e08fc09e806090df1884377486d8e2209dc17e486b9eba15e2431c09f029a1d0c3a480cb0f0a03fc0bd82a906020bd242dc58503a12166198836e90af188c12443378db61f241834335866e0cd43424855881e10da383c2770e0e0bf2429c71d1e8121463f488230a4d213e1dc82e08e831b143a0484d881a438217cc6c505f121263438f5490871b4c7b843d5829e0f52420c6cb207920fe3628fc6906b1b4c7b548338d0e3d12300c6c70c0117fe36385fe8bfb1b1c2fe44d38d92134a267c6c9099d1bde36286f685631b2c15844d58d921352268c6c909a120b63648f08856b1b2c15a42b38d960aca37cc6c50df11bf636286fc9057218c41947db90e61f6a3cfc8730f3d003642d800c904b216c420481190b620423afc85b0ebd1f9e43591008e5721ac39547cb90d61f9a3e4c7cb0f911ee63e587b88f631f2c3d847a38f961e8a3bec7cb0ef9208e416882a903720b440d480b905a202a402c82d10091f9641687e48ef720b43bd482190a2212240ec851107d1f8e42887e29027214441a473390fe1cca3fec87f10851f063e088248fe31f043fe47d58f821f523f7c823109d1fb642688128f0b21343c247cf90da1f3a36dc87b0db51fa643c86da8fb721c436d47bf90ee1b6a3dec8750db5199642c86648f77215c332473390a61992006c73300191cae395800c8f6b027c7f14735829a1cd23d2c6c921751bee36286fa8f431a1c7bc46c18d0e1b023cdc6871e951e5e3438f4c8edf0244793476d812a3cfa2c5c6890b15183e367860e8e371b3438d47198d9a1c6238ac6cd0e290b0e36982c28e271b3438947178d9a1c5a35cc6870d71120e345848289c31b4427046138d9e184a271c6d109c5139636884e489bf1b4426f45898d1216222c8c6890b211636344858c8b1f1a242c744898d161222242c68b090912063458480890f1a2c24346118d9e184230ac6cf0c291836367860c8d771a1c35d46bf8d0e1afa35ec6870d790b2636982c8858b1b4c16242c18da60b023b3c3391eb11d960168f348ec7024459347558e3e1bba3a9c27720b91d4631286ee8e6b027409180fe8e5f158c00d46698e521bba28ac63f04f113ce3d6844390a21e821e9c62904890f2e39382d11e150c8e31483fc8637055c85f42df90461efa13fc3230dce0c6a0bfc7c10fe103f63a180cb90d61db2033c3d317f6019c1e98bf080cf032c1e9827f02c240d403390970da21b4c08f801503be09d40bf4067819603e47f383d3206a1b7407e86e1063a260c1e5827f0da21b4c0b0811f01323f8436686df226e100479680f121be2cbc0668767109a1d54033875300f62bc213fc0cb05be0f4c7f386df09e601a4021827f20ce110c07b44f381960b7c1e98fe70dc21b4436f86d31fe2047c051814901ee0214021844387820ef41fe43d381de032c07c866907a641cc07480f5183a1d4406580f920e62dc407e8bdb182e0b7c0a7909721d21b8439a8ff087a7032c7f383d3167203a407a8c43088605b428a444398863f9c59c82df0dc23fc40a48085008612342218c4687a703f4334909721d2032c07480f507a613cc037816d0ec61cbc5be848d17011cbe0ad875300fe0c0c39747638826439a397c6d10da61cbc08e81211fe91d4e5f5848d17d91cbe00a81de89e7032c37083d305be3fc40a48085008613cc3978b7d091a110c5c044f3880e01d413a84f30766405a397c0cb1fe2048407e909721d20f4c0ad872f00fe1d3e1818ff48e5f032c16f86e11fe20524042804301fa2fac246844317d90f4e07e909721d2032c7f3872f082244541e98b368cd303f406580f90cd241cc60b8bdb05be03a407a8c1d0e9e3fc43a8c16d091a307a3a7cc1d16e22eb4129814f0dc21cd60908149010a010c39a8c190766123c60a473580fe2d6c2928fff0e9d19a60658fe70dba1b8407e83210cd219ec39a8be320962dd459c82df01d201fc1818b1107aa03d43b18483188621ac4c0877f08d6060461485251e5e310239ac0cb0dba1b8407e8321130644dc81a83cb01ea1cbc0ad873500d201dc3a980668e6b032c07e86710dba1b841908983206a0f2c07480f505be19a4021838b0e6a0f0c35c82a68e6b44dc397815b0ea21d3c43587f30ea605b439a809b16162c4c58b8b190a3a10d403f8b008ea71b44369811f01321cd23a8ca9d00ce2f9403f8b788e6b056c39a472f9fce2c8c595815100fe0c0c033874f10d61dfc0c0817b167a147c0908b4102da3fc21eac09b019903f607e80cb0da21b4c1ea816122e50f5607e8267212e032c37086dd0dbe0f5418f90b520fe1bce12585f581120a321eac0fd04ce032c33c867121260794008801500323c1c034804307aa3ca48ae83c30b6d0f5606580fd2126)) (q (ReplayFast.packedGroup 6 0x243c05c50f39002209c27685288f431a6c3d04ef1859e43ca76fc4e70e813b763138f649c77408414e4e379dba38ec71b85951c793b767788edd0b2e3b7a778c5990b3a3bc287bce8b0b3a3a9287ac3050f922222846c2d5211943ce0878142a1df0b2c19050eb8aaa16f286bc6090c1616da3f5c67f0d0606f20dac2cd058503f603e81590252132c02480fd03691dd620483cf069e1dce3e887ea8c9f10b41c144d980da01ac388864e836b0274094810081ff136408f4003836a077a000c2ad043e000c07f8001000e07ea001c7750ee6435c3a490bd0006011a874c06121cf0b3c3774105899604120fdc25103f543961a08684a1c70ccc01c801aa1c309640ee40ad815a033a86fc135182d437601b858e8f8b11c440187c4a1b3067c2248544a0d30b540a290690291433e0cd8544a1972dc42a250c98f7e20842fe4cd599e633dc2478cd4a187217c4188572a1831b4c16586eea17f1a7c3894f638e4e3d8a85dc4b71f4142d633082a0a15b15342b950058caa195c802509782ca3cc2845c6cd0d9e1cb413b8646a1131a3c3524bd586962f5260fc4ed183d421e1f08402a0af155482b50858aae080c30750838dca0f6c200507b89ce13e4267507785aa18a402f8248a0e712d45ec5071838a30ca836ce1d1c5217e4719506b8d3a1c9435d5067816a0a82832c7bd1f2a0a72831c72509761af2830ce49198a087c72e505f89821af282bc5dd0b1132de1118cb6a0a30a6c3424f339e6614a2827c19d064941362228546a097067418f47bb8f76411e402846ea083144438c4cdd99ce33740928c7ea07f0a7c81ec7b110d21aa2819c6270d121bba818c4b30901409e2ba902190261eb280fc0b5028d4076672812518ed406e3d4829c9eb73d6c837501790be1ea483750118a9a15d2805c45308e14016238829f1fff1ec44034ffd88ae13922d0c5a10d093fde3df88130ae53fd636587da9fe31d941924fed889a10027f5c2931f3d3f8e27c84d09fc3063c18f4fdb832205127eac73f08e13f4e5cd87bc9f932f6c2374fc790621f6c32c85749f7704a465342298f521f6c11482a29f6f1b1430d862d1f753dee0dc81bb0d093b9637386e30dba0a5c6e7c68503763d9a6e2cdcf0a3a14946e24dcf9d9614846e14dcd9b9e3b942908dcc9b9f14742928dce9ef31a5437c4f7182ca01d27b5c0931eb3059c03a4f55885a0e1a7a6c1ad04213d2e662801f1a1d3be618387c30f8a1ea44308ef89e8f17445294f458b9617145274f41a0c621726b0cf0f0d4d357e2a685788e97357c6b085971a8107ee10f80470e9607ea79fc26905e93cce41187e890f3009443c4f3184de01d2797cf691e5b18843074f278136027c6394f0b815e047a784c03b00353c1e38f871298df0a0c168862900ae0922635c6250b1d316612881a7043a07f262ac4190b2a0de2626c07300da0784625c0110085311e0b480a9019d2fbe2128bee988705ac15e826f05e90a3e2ff82d903ea0b02143c28f00d60a1a620cf950f8930f661e8324987f13043604beb833a2faa61ec9f70a8d30e660f849d09f630a416c8801063e209c0bb85289867152c2ba4c2988a212742384c23891611c260fc451093a1bec238880311053076260854298331c943774c178146045a60ac35f0911304e240867f0b11302622b8fa097ff09bc17e4bfb88ae12025fcc42f0c992fc615286bc97df0ce41c14beb8a8e150c19289f7063d2f8e35c86730b152f6e40287e897b3115c2414bd5900220c42b9865f08dd2f4e22b8486979f017c5e6c10f028d2f2e1b3848697930d942444bc58f7e20843004bc386ce163a3dbc7b71f2a3ce25e0c209058d2e862508ba108e12efe2ab860c97730b641614bb587c2137a5d9c8270a4d2ec608784e0975b0d947bd4ba38ab6006a269c4f909a52e8640288670d512e6e4018470972b1a3c3544b93818e121a5c3c55b0ab2006a5c2c4330a4d2e06255847108de02d41a28149080a05dc219852c96fb115c26f4b798cea137a5bac6730b1d2dce16686ee96e306540c3807496d7030c2414b6989422d4a5b3c2090c1d2d8e076814296c31b6c32886a896b7423c3524b5984120b025abc29305692d560d6821296a7423c3544b518e1e0b0a5a6c7a510322d2e43086a8969315343004b4784de0af48354b45882a1f9a043c08700e92d0600781ce967b3e2c03a4b398dda0ff21d4c33107520e024c8c17b1322011a59bc3e706661012598c03703a92cbe0b3809516b92ca600f807916462c9e1ea8fd30e852c8e09580469643157430642e580f6008c1724b1f84d6108c3244b198a0e01d258bc62908052c4626c8f00961712fc2a04b07808e26440be4b018f2e1b040d04aff811e2bf60178f3292d3187c4b44afb822e046c05884de95ef00b41e2804295eb01a41444af3812e0a22397c5650e5d2bc626385108b67108428b45b1802e029405383890b6216cc3424aed867a0cec3424aeb84b6402a573c41f07052b8e21083c108992b8622984ce95431dcc3a48048953b025c1464a95881a1f9a516c06905e928a60b78074850b0c341424a218fe210ea50fc6210c2528762ab8588941f09ac1424a0d84d60a22502c3c501ed28060b982f493ff0ab412d80cb0f2a27fc00381fe93ff0ab40ab80fe93fb09a414649f985d201d24fbc26902e62f1a4f5c1731305) (q (ReplayFast.packedGroup 6 0x497e02a818d028949760bb8308a4b71a6c38950f38d2243ca92cc19d0a85495e2358d5ea32b0b3c8ca50e5867e4392893d1270db549560e482a28bfb154431685fca4a719b437752518f620a82927c42900e94936255924b816e47f2924c179066d47f680291fca48f0d042b350f38b8a1a9a847d08f08e92f6e27d90f3185111de5ed8476a48b1274558524389f63cca8c6d18d0e2d4906160816b023148fe363854d0c323d767ae8574a1931b1c2a6861921912dce3698b72a47b217c40b8ef4a477107422652398d3a170291bc06d07cd48d679c8972a467479c3544faf9f5e1aaa918c4fd099d48be34b84fd0e8148b61f3841d080948ae03882fc905314a441486a4a453005c1f34b9386d22e4a5a5c68f1695489e1688c18a44b1c748d350fba1f616428cec6932339488e1328218a443005400b821900e60f9a902c06f00e248125d9c8171765487e0488042a43b03e45ab4b8189562e04355521b888e01d290cc6870e461bba5a4c6191691485e0c18074a42b0d142e190aca42702d407c8146a4230d041f34b8190be219c40088231701483e38f90bea41b1c8438951f78d8e154434890f123ed06de0db82b09fd71b2c7f5520b9e723ebc83c520986820ccc2c45207837606b42c55205843200641f351bda37a220a523c4ad148d480e1b09056a40305a40548118a3ff06fc2c751fd8d52468e42f87a91002468a8fdc1bf068a163a8fcc095089943fe87f86aaa3570bac8d551b58d8a46d28fbc85f0d4d47d642f86aaa2271f6c3de885f1f2a444c35351f18bb615548f851f382f204b2897c5db225d47c634e85b6a3df395c6d085211cb547b60c482a5063d47ae3168ab4a3d318b453e51e78b7e217a8f2c45320f5478e27e8e76a3c3020c7d541f98a9a174c0fc51c788a2471a8efc2a323bb3e5440c51db802607528ecc6670ddd475e0b08320974311445d051d5895611da8e9c283049946ae39091aa98331a1c60c51d196ae06dc83751cf835a163a8e6c5c10b72177c1c051cb900a219c84451c9888a12f429f51c7816e2e828e2c5df0b71470e1b0858e97431a4c5d051c1807610128dfc363080934463d8829e9a1b0dac0e6858e9a13342468886f51a1946f64309078a37723cc05b8a86a373058403a51b786d610128dac7db10be41e25e2c6c7178946ce16e8840a3631b143ed885f211146be132828ca35b0ef407b51ab8e321c5c34f90e0a35301ac0348219002a045a8d3c69b0e2d46860d681d497072e0c633852118ad3e763168f9c96ff468428e852516fd469616c83209d8f1b1c30c8ec6a34711c4847c663053d3b1e2a68bc49b8b1b143478b529a47423c3554cf18936348c28e85251b8a11ac6784d239a463b1c28f8dc0a3432dec2908c5aa33f0a9c6004d2388d6348c28f8ceca33b12945a9400184aa0002874c6d321d12c1e03c8b0695d7055c57550c38b8a430a023c07f008d26e603c89b88eeb0cac3ba41fb80f607ea8a9c16d163116c621685b0a263188c8a94021804244c2082c159020930760c88c1c9e8f17147a3519b80fa0122591c01f1645134e27384d2979f0b3c5e750bd84b642f2426c0811099457e204915ea33305b48a051498112452289ac01f2269421631190849abf18646af5063854a418a436c17310d930a62768c28a087023c8214835859620d2419c7231065445e36886d3023a005c367811b00e20f9c0b58066977f187c5df40ff82da03fa7c7c71d222d2c460b68b108c0f181c7c74f9b8e3a3e6a789c26d1e25465e08784e2a32b043c27086831ecd464e217827100e9464621583a8a31f0af4190518d8cee0b028c5c1c904594626259853ea30b065c2a25183821e459a8bfc6e522fb120433a86bca2f71a5c37b517785d61c528bac26703c945ce4188790a2e3005400781d4a2db06ac0f1516b8aae187c2c550e1885209c430486489f7706a48704f458e3e1c5a724c037019135ce7498ea70bf2392264ecc9d1f7635ca528c08f051929365288f45149903fe05880fe930702144c14fbd80520f0c7de5169835a074a8b3c45709c145960b68c16a2c3158400d4fc58d1e3f1437b515f86560f3a327c5a70c9d3e1e0d98f86a2bb009c1cd856f06a14566310856307be183244bc1c1038a225a323c16f05f9191632280730c8d454e1048244a2a3063c1698721063d45261188035806a0182861c6910a96430c35340478256011a8a3c4e908a611ba8a1c6f71e0a1aa24dcc01f1371450626d8118a27b073c2c7513b8d161a1c26245398a721bba4c8c12b00f2264289cc4610d09327609581231939011e1118046a26f04f437744398fe210e289ac12b00f2012207ec02501f926e609589b8994b007c03c8ca4a26716243f2c67f090d0e8635287e5074144c6111804aa25f15542c4512d90ca1aaa894c8690d551cfe39f86aaa24f1ec415151238d261aa288fc6a71f5e0a7a88ec61d03920a8c88dd0210af544667a09078862f0c5c54e51178d361ae288ac4e9201540f681e8f38a227195c14f51118e7e1a92887c54d0c3215d2886c5550b151f963f28866a1f717b42f585550b1d35c62a585728b7f1ea415145bb8b7e19cc2dd4ca5825643ea64dcc9b1ae204a46524c9b8256048c64d510b8d1e1bda883c3e10c19440e314805f0809440616e8fb0a1ff406c42f50fd838a41ba87dc049121f) (ReplayFast.packedGroup 6 0x3f8e2298fe29477173451d4f518ab6156475c4eef859e15f431285890b160d6c7b98eb89dcb0d6c2c74abb9502186c49c4a3b8bae28ea530c6c90d8e2982537c69113492906312805b236d28fe312801300b60dac9164a3794e212bc5204709a18a073c14b82c08e071cfc239457d8d02156c7b74477859e0b0c14b8eb8860b09f418243119d7e18941678311021e0c6423b870905861a0c340829909ca3b9402d836b21ba051a23bc2cf0622043c18c92c70c4a145c1ec842b085e11dc272835b06c20dac33a867f0d06117c00d8f671f0e481c2e085ea88ef10841ec83fc86331894932919686230c6475f83110e420a9a18cc31115760b3c1ad836b1d7e4ba41b085ad098a3ae400a930b0d3e1c043818385260a353474e84931d110c4655d831106320dac1b0835b0c4a4bec75c8015174644f491b82e086234ba455d83610b5a0dac1ad8ebf059e4c0c18c8f51031e15f4188930d0cee1a3416180f908ed16b651b849d094a28fa23bc319016a2aec1a292e90b5a29bc96f92f5150e13b423b4a6fa5d21aa442f8801102e29bc6ebc7a514c529be27691d48b5b0c6405a8abb068a4ba455e86a910be200453684730cc640fa2bec36b06b63ae42c2857d06d60d8414b92e70d4216b40de8a6f15fe09fa537c2cf057a16ae92f80428633189455d835b06d60b3c18c85ab26063afc537831105821a0414b81cf0b1529be1678a6e8b57481c75c44319dd2375c2908eee86330b3c981850f15760dac1ad8ebf0afa161498783190622050c0a49309020e01541f883f7262219dc35085a50b5610c45238eb8a6234ba4986530f95760b3c9818a6fa5d20d842628a6ea61b3ae4985c01508c24b9a984cf8714934bec1604a47837a082c03a4a37946e291c5244a6f831e050c62380f6946f29bc2538a36a60f0e042dd53038e523afa89ec625059e210c09a8fbf08012aee981862525d22aea524c49f14912aee89e8abaa60b311c067806f1f2d2aee75f8625059e48b4982805b0cee1c0c55d82c0a6074ba49818625227a480c35093058c4a48b4982805b25ce3ae251fc4a3147d2aee55d820b1d714c16167867f0d0611842c7810b10854c0e3129303227b0064009855922794c0e312904524594ba61b392e8a5e7109c214925aa5d34bcc97492a2a60305940a152ffa5f60b0a97ec42f1e9d3ae616792fb003636f60858f6e9b7336e475c85251b7936e628f851d1b7136ee6dd8eb70a423aea97dc2970532006a97cc18d010a052297bcd93060637ca978c2c30cee4bc297ac6c90d8e2a925b0c86916c148b69168402a5d3189422c92d925d20f9c7c2840301161132974c0c3091219fc312858925d22f0a979c45725454bc639082eb1f2e0b14977c2710e293b960878ebf07ba1c0477246078582181c34252ed817222540be52eb8e420bac38b52e980da2bda973c6890da60a5c2ad8684a5cb2b5c30d8966976713dc5d98ef4a5c71b1c95a52e19546186c4a352df95aa186c4b252dd8bb61afa96dc61b12114b6606184b909114b5e0c98320a39f030c8e752d589361222840c44f0cc64202969c0f905854b4633a84790d7143d687a86f8a59f070414e517b89fa45ea931c58924c61642966c61b12994b2e2de85b9259310b41c052c780de05cc7cb52038c4a480a75fc6890c4a439a269c4e70d8e3ee440a87bf104213e4269907b01f2197c32a86010e8207d475f4fc589f612947e25081a102121a962c1b1039d4b0e07c84d4a463115491852ad89764ab2553c6c50d922a9a960d25f00e9407e3de87bf1f2a110c150822d008a407a95fc0b5257b05dc0a152bb89861e6a95cc69d021e46541ee83d909c23e1c890867f239949ee364927a8efb1f0c184412d82f21df40964bdb893a2f6a93ac2230545496e38e925aa3570b2c8d5872124e94ade562861d12bd4ad63498b529dcb3b9400d52b3a0f23c46788885f0cc2406a958c6571c754abe8f386aaa55b030c24452ab89ce26ca563c9630c3a2b1a3bec7790efa3e5436d865d053d4aa68108c32a54f115426752a59f2a42d2951c0c3090d4a86018808900c1237e46f8a9309d6239a46fc4e709de237a7b7cf671ede0b0a94fc9bb135f139c4d7529d81f23afe16c82c4873f0e7c1ce83971d7d4a6e34082c0a5233e5441582a1252215e294cc34525094a5e78786a4a52b174478852938d5206fc8f35269a4d2357a948c345016a121a947c03b006e121a5dccfb101f22ee2946c27d1e494a2e31685fd1fd23de27cec93d126624947ce893695772aec1095289933e139c4d052879262139c4994a5d94ba139c27588cc94bb297427788caa50b18646b090aca4bb09ec92e52838c3a1f6a823d0ad208e20da46ac4f111a948f691e86a4a5031fbc3ef51cf831e052255dc55b239d1cee9408aa712c62b6455d86c90c3a0724255873a9def1ec477b528189d213b454748d589d213b446a50e78da6439a93fc61b0fd1221e443927d8c5a1a5437b527b88a63f2293cc1c9247d49de333866b0b6d49d6175918ca4e70044849527189f61bda937c11305e6138433a8716a4db13b44554ba38b22162c1b58ba29f5b0b647d6526b894a29a2934d0210545499e27d8740a4cb0b3c1ec810f232a138433f868310860b0c2c783f1028a497c84b52638d02210a930c4ed1d8d11b6354885f10621ea46af846d0545))))) (q (q (q (ReplayFast.packedGroup 6 0x113c33a868308ae0b0c16c82a5031e1af40a2814309360fcc05a919709ea1eac440880108e229da7f4d0630cea373a416c2a51fc11bf65398fe90df913362738fb9102a1f6c44086970df61e9426682d901f20a44161465589f2139c1608f6705b203e43a0865510592e6e3d2929d0df5212e147884b16c74adc30d861912a5212e5cd80f90632212c5538b631369407e1a28578983f1e945554b6389ce2d8a5cdc28f13960a3c990831910960b3c5538b9b05b20b0c1628683052207d46e78c1f12123e760e4901e983f13b49444b9b8632212c2878edf051e3e7460f84fb17362a8a7cec84b06321a1c27d8f9d0d06373c5cd84fb12621a5c27687409f3b13ec16786b30306050c0618f8d0d1a1d046f4c4ed250d307e1678aa72032072460f868305220a5c0eb84fb1c160aec6f48f9d09ce134c3ed85f924c93e762a686970df61d0444184ed2522298a60fc1c9059e2a9c3598183028602d460f4edf863227726e7c0c30976120a60fc2a324d21ec41a286db255a4c525cdc6971dbd29ce2a685fe926b18b44ad48858da6373c7b7484b821e0c64167931d0d064104167810f06324c74341845724be0b0c16c8f6703ea113c49a828f09c60f2495c83d921c2425c0a18145016a01144ea8c1f10962e6c24e8a729097043c27180b5183e1d9c1e4888524c22d2442587a323163e72442c0b5021e138c24d8884983f4b9460f8aba97371b1c53984ed1fa529ce53d928b14e522161e48b49110a211c2768b9a910b0f245408b491042221437d8a88a0834b1c3594935851e410449a92b7178b186c4a94935a0820b3c0878319263a1a0c16182d9262e0a3c5e28957126a13b49334bc5a0824c5c1478bc5264b13b453b4bc586324c74167810f0d061acc08782cf263a1a0c7b381f5258e138c1e489d5178a1b1c33081c1203d4c8e341931aa4cf1a5c9335041851e4104990c619256d4106167810f06324c7434190410d6547362768938a083043c1678319263a1a0c7b38f8703ea130c33a845d0cfe1a1c369807103064b1c890814509c647341f883ed079227548208b49078e211c2e1882b038a404298fc2d908ed4c6e08782cf0d66060c963931aa63b043c16784e517620f649638516a637138c98cc3f302894c562769314a42b13b42738a5e9baf2e4c1ac92fa86331c7434390e70c2e0a3c18c8dd71396071478c921509ce26d290ac7bd105627544cd92151abe0d2c4d44dd78e3a1a1c87382cf021e4c3c96086831bae13945d882c507e614341788145031a01d2988c6c90d8e25127a8ce3b20213c6636486c71545375e14b82bb1ea10c6638e868721ce185c98b8319021e03e46eb89d509da1b1c3f4881b0f4a26d26ebca61262a1fa440d8dd696c73c643d243438f4a206c5b143198e3a1a1c873869b059e130c18c86bd0bbe4c4498b93190e3a0b3c1a1931b00de0bc428891a6a6373e5c179931a86870a6414b92f306860d541b1801a868710fc340868307fe016c97d837b06854c6e288864924b54c661678f8c81ab035406c8142a62f0d7c96c5311859e4b0434184e507e603bc0a252c1a61e0b3c7b382c304de0bcc960530f8a160f64271530d884e1442985c42921ca0f9a90dc43f24354ba60e49064a04f0a742e190269ffb043c7fe521589764ab490a8f8ea5c312ec7c7527f8392251a48ec1c312393e363698f6f1ece00547c6504195da0e227c6c01908c23dea7a8cf8d1f353c1613a80029ddf162401d81ce8c0f1b4c3034bff898617847c74b638d8e49fa37cc6a91e0a1be252cc07304e2221a4d8c42f0a21221e390904090331a7c38a4797902a13422d5c8191006451a188c4c3054a1e5a147c31126160a3a18cc7a116c63e3a147c311261a0c64147810f1ddd0a3e18c85ab13aa0c644e08625147e0a3c1b08bfe851f4ba477780f9110e2a9c7a8834525c22aac9748aa7147e3bbc07c88871ea20d14970835b14b2267c97d8aa71f721ff43f4881b059e4c3c14789b0a5c3139c3ed87e91102206c9708a8924f612a44ce52e189ce13e47f1927d13493d4651f862517ff3d442c44a59a5d213b4531470988e24afc79945ab86221a742aa82cf0c4a3afc51f8eef0b161624083835b1d721c240d587070b7115f607286bc86330c442f082cf0c4a16ac08783190afa4b1c52c88770b1e0d6c97d86b294b3016c520876d02891ace7b38bff058516ae1888ebf0d6a1acc2f086252622176c4e092e9059e28fc2d580f914b21a0414b81cf0b1e0d6c97d45ab947e0c442f082cf0b55296652c88878db22aec97292e10c363f8c27c895b1036221a52cc6c7262e13b43f4881b14b2259c987c4ed1fc6251a52cc287263228d49878a58a6331b1c2768fb90ffa1fa440d828f1fc62a7a98bd31512722a243638fb90ffa0a3c53e531589ce298a988c9c125d20c4475f86b515021acc2f09310a627005400c8460a6230a1c4af8a2f14aa4c3e13e84a91cb12d8e0798b62a61b1c7475f530b8e4a3afa931c01926153bbe31282cf24c60dac777530980da145a982c7db11021bda978c2eb25e14c0e17e8f9695b31b143638ad8a4cb220437e4f778d2644447bb51d589ea465a8dbc6e50b2144f639587cd06a12da63498b689f6f13d438b428f9f6e18b42a8828e9efb3df43544a8f8d921b1c5474aa78d8e2a9a86ecb610f620a7432e865716a5) (ReplayFast.packedGroup 6 0x15e41a2834c96332e6c147871f059e0b0c7b38f911f1a0bc417981f51e621ba41a4822d0a0e0114389842908012b1e36982cf051e1a1c5b1884317363e3437d8685020e1c7c4ec82f108aa0d045338567002203e4364871f1f72205426884d509ea0f248e4836f06992a965cd89b494cf0a3c0838349059e158475c805b14ce141c5b89211029200e41a64a678e3e1c4c2a2864116e12916522834902ee1512522c33714650d0619a834106992766303871493931a6c55449af869a4bcc1f346fb820e1c7c16786d30cea118419a833f069a195617892ef05810d3638f834907fe04c402a8b190a890d26224844100e90d0e2538342863313f4563428f86320a3c7874343a62e2912147c28f0632272432a8319051e0d0c1a68f6f0d060d245c980c3151e4bea1a4d215178a0d24317c4ab13450d3618c828f0df618bc94f834c8df70c641479325069b0a3c18c8655094a0d0c5e283499b8a27321a1c28f16c60d0c32a86c7063226bc8ce434386860b3c22b8e3a863327041a6868306920c6424d8b6a86330d24533834d06321bec955834d14ce0c64148828f16c625865b087b1053a1c260e489068df70a4434182cf021e13946e780b50d2640fa18cca67063225841a68f3306921a0c37d92f5154a139c38446fb86923be41a6434994ce0d2437d84ab134d1bee1a48a6706863e2c48389d90df626ca7c5cf8b06993b7e27689a694cf3e5c76f8619136a139c2528a669f3b1b1c9744f97869a3e2c77cc2cf0d0638ea76fc349069a0a6414b86831726006c763c359254538ee08784e50186373e24383f1028d36f69588574977319fc22c92ca869b0d344e04b4b8abe4582563c4550fd248bc40d82d925a61342415c6190d8e07243de8f951056373a4ebc4fd13ad2a3e1ac8486869b1954252834c8df7139c37d434d869a195414784e70d922d8c95a4a678d924ad24ebc85f10ba205c7818bb909a1220e0408faa8f472a3c2ba46fb8c3a37121a6c655051e0d343178b630f46275c4d9434d8caa0d3437d89b30c32275a37dc655069a0b3c08782c3094a0b6437d8b4b1105275e34781f892a3217c42e88451e062d247d883c909ea138a442cef9257e48ca3d1c34d0c5e26d239dce3b1abd1c260e487bd10563e54151829d016a198480f84868cab0c644ed462f821e0b3c161868b08ae460c98e870f11090d361a4834306320d345538a670c5e1cec30c86db0f7e1ec44098dbd1dbe2522317ca67127a2a142ffc5d324f10d361a48343051e2a2427684ab069a258c5638b4c869b0d241a18a89095613b4167810f1ece07d436386190f7a3b1c40183c909ca465c22784f50e110d2618c828f15920c6455e831912ca25441a18349052213b418c8f3315b24ba21a4c95106320d0c7cb89d706323ccc4ef84ed15b20b3c09082a91f7220541a481f50caa26da1a4c1c909da1efc4098d5f069a0d241a58fb90ffa205436d87b10f46153476385ff231608ac317807b00921d0c3a680cb0f961fc41e7843709f23f8c295873505453e5e56c89df13ae0b3c0878f6703ea0b0c16c84ed1e661f6c7ce8ec71102195c1e491d50f553e2e1a18f6f8d064c72799c61d0c3225824a8c319150d0d0e1a189511e1f0a3c55749519e1e0d0c1478a7709da3ccc4a886c71edd3cce787828f068629dc25584ed1e653dbe5b18b689e672b14363861b25693c3e1a1828f06322b2276fc61d0392495492b90dc9b7b12ac27690dd0fb649ec2b791f4969b072486e4a978f961d0a547c813225911b654b86aa86870d0c23682cf25e2043c5a68dbd151e26fc4d6861909d22da25a6c9a108db0d0c4d4846d095613b416792f1021e03e43498b4d1dbe187430c89449dbf4b8c4d9446d93520d0c16792f1021e03e418c828f16c613b497a87e910361e944db4343868629b46de89bf0d8e18645b4869308ce0724480446788da119c23492689b7b0c6455e4343851e2d8c4c689a909da0d0c2558dbd21ba07249888b689b7b12ac27682cf021e47f45b08b9b016a1f243418143028e13940bb805b07ba4c7c1834343935236f424e83429b9f357c23582a286870c6416784ed25ea1fa440289b708a611c405a92f5068613dc07c92bd1e6536f60878b9b0d06134e26984e49737043c9604a979e1e40421a1c9d712160d0c4db4a478f2e1e9a4a0d2d700e9212e8138f8e86330c644e04843859e00546de482d952213a453646fd80b605222fbc6831b9d134e08782cf07ba406497d44cda3d62afa18cc84b0e4a0c64343828f059e1bf441689cd099a2a5c2738a4710851336147884b0dfa20b418c89cd0d2e2a9c7f486870e4a291c27d82cf242a250416784d30fb6220437b85f70999250639289410c36425a416c6fd06320a3c98e8457139a4c9482046fd90963fa44258edf0dfa4c543928687105a291e30b90e6905b1b1439282cf0fb6220441686fa90871b143ed88810df60b647dc88150e4a1e945cd80f91f2e0994152831c8dfb3b7c4258319263a19fc341845721c213b44d3810f059e3d9c7c381f505860ba416c8f6f10861a1c39290c10c2e3e2c52383d9232e13d4217842b0dfa48e48f450e1821e0b3c18c931d0d060b0c16c884b0d0e1c94860861724ce3b7a533c4ed09ce299a84bc741105b0b64416506381f2050a820c28f10961a5c39283190d0e0b3c087931d2182)) (q (ReplayFast.packedGroup 6 0x1c7c0c88b190af31284253899286330c644ed434187d61bba0c3c2cf021e061c1a086b2830f0a3c16792c7030e1502233cc0913290c661478723059e1b4c90c8319183a06443cb8d5f26461bea18cc12f09360a3c2bc846706321c7c49d849f16c115e65b1812f08ce2b54147849b0632242c543871f059e1b4c2bc8683052219bc4ec86ef136e07241fc845509d206442a18145029213d407c80b509a247741504579851e126c18c86c7121611042248a870e3e0b3c5cd8567110a0d244db80f9154a115427484f50af1242e147871f0936242a442c2c31e623d9a18cc319134d119e147871f025e126c7c789c9183a1e5c44285e705e2190c7cd428ba2360a72097c28f051604bc25a820b8da60a3c34582cf0e4e1bbc0cb85470a860fd41fc879709020514341845708ce0bac10549998d1e27724cac35f088a3e842448459132a1b9420283fd027226624d3c28f0ace082c178888493333d5c2a049958a8e14fc09c8f5707fd25860e492b28c03174449545ff83ea18022fbc10f09c911de33a848088cf1b945f88466825f0a2c2ff812f054e11dc2fb8c47018603da2fbc2cf1f4911de0c8828e86331a0c6eb8480825f0a2c2fb812e83770fd42a3412f851e0a2c39182cf0da648642ff868b08ee0c64233810f020e14640398441085e10ac17e8547058204bc7c38213090612240dd835f25a248e42f34601879218024a8c06b00d20bf218cc28f059e1b4c35992c7030e0c6247dc5ed0b6d11de2ff86d3051e0a2c34582cf0e3e1bbc47d820b0d06120c2408b9306b20fd423b812f0a8d082e147871f059e159c1608885041609c438a867509022e4c1ac8eb888cf119c097854291f717fc17982f1051e221638f8349100714fc2a3850716e117fe14584b5051d171e2e38ad088cf12241fa853e85170a2c4ea434d851e1c9c167819705d60c84978810f020e0b041328213002200643938197069246147ab834d16320dba145c6d3051e119c39382cf0bfe19bc37782910d06065c14586fb0a9a1b1c891885f0d2643c4228845514c517fe233828b1212210c4d489b509d217fa233c28b08ce200c1488b63068226cc4b084e9134d200e401828b110a186436388fb128e13a495a48fb8c32072486e84e9136922161a0846690070a2c2338291127218640e485d31ea11e7e13482fc88cf1e7c5b1828b0d263c644d4888508ce200c5514885928e200e2748b5288cf3c640e4846716a51e7e5b1828b059e043c5cd82c31ece200c16c81f5008a221447d8995172a217c4a8879f2316257a4cac96715ae0724349846691f737145a68966910b286c544893903921a3c44248478d8a1b1c5424319908e0512145c3190516276a423c6ef07f2151237dc2cf021e4c6427244d38d2e277a1a0c683021e134a145c28b0df60a3c16786d32432185c54f8a8113322a9c1a08aa28df70a3c16786d32432185c34189d9153e2a0455186c9068313a422986fa85170a3c33b89af051e0b3c36992190c2e0a444d48ac7108e0a2c54f88fb09d20724363829120c90a2e145894703920d044ca428b85162aaa563c28f059e1b4c90c861705221a0c4ec89c9158e373c47dc4e924f60d2c47d4dcf89d23e72563c9470a9a0724260884a939311144e449d98a062ec24ccc28f108f0b3c36992190d06043c27283f31fb5200e14782cf1fb51bee7e4834b13310d061a5873a86330d0437d83188f2f0b3c08392c68af31e5c7dc431995aa2b6c56c8f33059e2a1c2bc8aa909d20c622bcca87051e0b3c08782c31ece07d413785790a0a061c5d891970286051422783c907da02d45a48847100611cc1a58b0b14ad1bee14786fb032e210c56346fb93b21bec27489a8953f0644533428b851618b45418a9e85171c8c8e48a6702ce1464215842f084e101c22284bd0716146c1458ee71dd63b6c041832f086a0f3c8ab87f485171c8c25e91c914ce059c0ca851900e610bc1458e6c95071a745414ac7958e041c6afc723183a13045f8c519178b11042a34ac7851e065c39182cf0da648640a283f90982151a4ecc2cf16c627644ee86c906312a0e39184bd148b177c35c49d9851e2d8c37d81971086276434e8a671546298c54f8a4308a22912533c723097a41324ecc28f135f1c8c2608bf090870b3c08782c305ce0ba42bc46fb851e1b4c1679219263626d22bcc2cf051e043c7c8807507b214048cb43418af20d0437d84e9150d1bee5cd8aa886832e6c1478843059e1a1c34d8f8d0df60b3c147871f0d0e1a6c4ec82f10da60d043424567859e0bcc08382c28683041c3438b9b051e1b4c1a0834914ce27242b3801106de26ba522c34b0b8e411a4e4c71f097a242e0c885468af32e6c147871f059e15e44e484551216065c97882eb063e0c8408382c104ca0d248c285470a0e01d402a80ed0291242e34d890b17361a6c97a8f331f7220544e4828f0e3e0b3c0e48a4501f2041c26884d509ea0f245418345069a2a9617882c104e21c62541c7bf10263f246af8a82948b2e6c34d92f51e660a3c38f82cf05860b6417882f30e1e29122bcc28f0e3e2a945638f330af224ec93d834b16c324b40c88b19888a23b22bcc6c91e663ee440a87bf0886204c22a8b9b051e1c7c42181c9163203e408384d109aa13d41e4871705e215e437483490a8a04c42004579820e1b4c37d86850a92) (q (ReplayFast.packedGroup 6 0x2bee0b582bd15f54a562638118a52316140eb4d3182a234c2945c3f50ddd4a2612f87e6874f0e9c84f528182e2028293dc32f08220de293cc171015949d679c8918a4d312d42a35267825623ba853c14f214e0332932cfbf0a8d49863ea874ca4bf00b40ea81cf0c4e162292cc2d50c46486292bc09107861134822841d080549563918546848302041204dbb9b7236ea919c5550bb6162a136c1b304da077a84dc08f213548be212833907112ba604b8ae8a42f09ac895853c83b30e4c0ec5215a50218d28a6c61f229947d61f084e4a3db140c2704f1184ea07926decf110ca636f2788cf110d4d47ae05b84f123f94796204843683af00ec0eb51dd8dca44ba8eac0b50905472e22884a1239611c20e3c1c720dd474e25f89b2a37b13ac3ed44bd8e4612f435c51ada5fe02a400d51ab8b3a165c74651a7841a0804147519d82c20254398519b82c2045a8c5c3890032078a5aec17316b9461e0468546a30b02a48cc518386520e3c8b0c46b069d2c9e5939134a2431824890514d8aae183a8a1c4c310a544c67ff8c289f6f0b647db512d8aba2d9a7d1cfa31e712d4633b8675021e2ec41678b50a2373a242cc8e2c9cf739ec2ce8e708587043c16782c2a1e30f2430647a581f61e92874d1ab09bd0ace14982b2a10f12e484350e1837e4aba86ec6cb05261cca840c7a90d960a4c84087329fab3f5435250b390be42b64008f7496b30b345ac50978c4e1f942c7508996ce082494d4b678c462d9a843c36517f5415e1b29056951716d454550738e4a47b2023c01f008d2c5e02f8b1694e718645394a5d8e4e461246ac8d514b934363148d0ca0cb18648564bc38c4a2f0a4c1c173130541561669130804301ec01050418c42421a591c0791645409e38e90269edf189c7b74a158d8a2852563c6d3158d2fae3938bea84534104113c6d5044e08a43be50418fb61ef43e18f9524ea0c2281fc283050201d27cec71f1f39409e34d871304ee469a80fc69f0c861c5258fcb1f0e31404682282429fe702dc79c4fe9812a41727f1c71504e2195416280af02313f6e25a84829f930f6426f4f6b84d63daa7d2c2ef05da01d27d0c4b524b13e7628185448a5305e427785289e833d048444f9780a6474a7c8c60f1e26170239ec29305ba1cf27c6c6750cee02ca000c07b00013e2e169819702913e1e22b845b023d3dbe2ad81cb0b153cce0b281409e1f006c08592fe90a313ec42840ff8186064425a8543028203fc2414ef982ca1aca2d5c5ab23c908ae0fb822a9b9f0a4c6e74eef818641ca773c3670809285636586c714292ece2738bb29d730d7422c84869d0b08741584e3f8dea37e26f3c6e7029132de71f8cb71bcd39b67378e810dea3a1271dc1730585375e16e88f69b9f0b74159490b821a242a6e2c6ef216605126d9c26504d6183a496c5570b1624b46afc03b0b113076011919a97e31a040d78eee973705ac08f4b41802a2d025b0c14502922b1c05190550072019c5a6c33300352cde2fc81fc958f006400a86d1023e3fcc0388aa7a29a019a552c4b5091106562ab8194952713f427d8a928e7b1cf414e4aa385ba0c1a54fce751d3a1bd47504a6588aa1144532498f8212138206dc10b0166036c0a1497b92f6263a4b5c2dd12d5253e0e0906e85f701ac03482fa924b249c2558924925b155c30990c50b1512a6496894f095224ea0cac1950c1d2a2e13a81e08df31a3c37c4a858d1e450a52dc1090306050a525c2a71d3d290e77d801b017e120a51bc149028e060c08f49ed89ea1e5a4e4c9ed139228da506c18302e927e602f840093db296c54584a91581272625684ab149526ce0c88540935f39d472c83031b6525ee16e897a934f0424272499589fa27b24c9c0a5014e1a12497c4c30d7106360c69216836f41bc16e81b690570a4c4b84669a02e41e20cac6230aae184c0ca85890b1600ec0e5833305aa0fc483b826b051a024c00d908d014605120cac623105606543118585125e44bc36786890c460b54334492f8aae188c30984290c9a09ac83b41958aae188c309820b032924a65b8807500a641a2485c45f09c1221634986a6908702ec0a1419580be41dc1f0826b051a01a40ca906890570b54125824500a6461a105c20b0aae188c10486130c1e0b5402f8d0d20ee0f7c125826b03960a34049801b021605123cbd1bd221518063868684841708242ab86230c26082c68683df25f50d3617389f8862b188c3678f6284170b541608ebf062a41da0c3c12f0936061c1478727032e150c3cb85470882112410582cf0c020a3c3938197059e0bac1a683210cee1bee50687148c0314640878843028a19bc02d83f921d10c6613587148377100459b83d71ead061e097849b051e0c640dd818708ce1bec4428601094e24a2300c68f0c02126c4154885894e24ba37dc12f06322d8c0c3828f0936119c37d868f12c217444cd482b81864a6424446fb837627720c3c909063204bc5b189d5093606ec1478191030e20ac44284ad0df6290a442c54d13561a3c0e492951325061e14782cf0da6043c0a2818707f20fb42fb91970cda144a415c28f03761a8c24d8445030e0a3c0c88b190dca11145858797059e14640398427260610041fe8c47026a0a9c8d646fb89d220aa0ddc49b051e0b3c369871f0df61a2c37780c3032206ec24446fb851e) (ReplayFast.packedGroup 6 0x32140d28c89272631d456e83b9075a0edc6478c83191614943c68c85245e0694644828518f2052c0378c87065610d43fb87f50fe61f448ab87e722ba0f4412c825318ee17bc63d8c7d035a08bc1094add8f1a321403883868f1b4ee463880df277231c40b88c8d0916322a18bcc811e4e097c80341a5850a31e403481a5191e07ac63b82e107820ecc6458c850916123c3c68c8c834b4e4c63a828518f22b7c56e831718fa094c03f81a4862f0f0c038806900de0a2454e83cb089906961e181a5191a0c5c7b041a5834a1e360b88c70834b05b4639817319020c6c3c681a4862f105c9d58c84834b0a1463c876318ee06941e1806f03ba07a42c98c7f18fa0c5c54e90730bd53d860a58b8f1ec24dc463893bf191a05cc0b68c81063631ca9dfc48d27214ef607a8c8aa757106c2098c91190e0ce432753a19ef60862510c55d0c1216e2142d3ab04da31ec03781df003200440f280692726010c63a838b277616d49d083b3050a32446458c891902097420780810a4a288496953bba7723212514c0f5091e322a188c22f05110a160d582730ac20064008939300864eec64285af27420dfc1d68c8f1452163407b8311050a4ea29ddc015276e31c49dcc48f27214ede0b780ce9e570ecc6718f2aa76b0cac8ae53b382a209543f353b184b6404a8adc25304b231f48ad8c7aa75f2bb479453ad86723ca2784c3351e114eae9b88c70a1f30e4c9c84ae986f216646474311802206cc0d58243011e010c63d8019274243e45748c8b191231fc07780dd18ea31c4292814f275631d40408c8f06020c440c0877f061a31d40408c8104b64ac42da87e7081e32429d5c1b30356426c12153a998ee4e9e0f78c7ca74b01b40478c7d27460ee40f78c8ea74700641c053a1876e4e7e1c0806d00854e76041843aa4e749cc021539b9f9a31da19fc427067d4e661d69364a72f01fc9cacc75272703bc63f5391991603d463f538f89b63da29c6cc730152136c8c2811f27170b3c0a4538982a23eaa9b8c0dd18fd1ede3db82b28b4316942d04305860a31049674c178186305a6ebc48316d6305a4fdc6c713f53376292851d1b29325e64b8cdc9313261c16e897292eb262416e897491f323e46eb890c92f725ec4ef4b91859a4dc24fdc6c90d9627ea592cb97164a123c5c85387884e0ff29c2c32918a92a2e2168a8b0b6a00641c441d9881607629c1c01307054e0604d9006a6ff00c4064537da3ca17e4997c7f522ae0f428cfc03901912ac6343919e94d31a24343932f14d212840e28ab0a65f1a24343868b093a129499e4b3f891e122c59f4b35966a4cbc61a537b885a0e229bcd0a1086d4dde34382a718154dd6199836ea6e7130435c5371858e05ac160536f8316150a9b6c2dd12e128e62b78a38a6d71d1c9b4d0010f694d9e0479365805e010a9b1c39b1da5075e1b7801903ad4926008801906dd3e7e22884a108e1338605b8f9e993b3274670501d8b724ac2790c6291e41339633b86810b6d336e27792489943407466d4c9f993e35a40948ce49937326c6505361824a05f29afc47f06dd4d767fd8378a63b1a7c2ae931c974718945d1535b896e30529acc5d3038a479c83c53578032005c14d53558c4a1622992c55526491f961b387e51785344683292851072195c6885353849645541265297a52e41929a8c2cd046209a47b3816b00e94d3e36c931b8ba64c6a4a0c2d512811d563668754a69b1164916534b831e030c846534987b2140426f518f859a463c12453478c520a0481f834907b210029a2c55b03962f0a9a1c42910f54d061ed860ca03710a426f4661a03619842bb533fa28a16e299ec1c514f14cee213842f0c19227e01d889f06dd252e0e281c112954ce6330829ca66f1a2434385eca66b04ac44b53338d1200b40ea81ad03a21bac37490450eca0922534c6890d1607145344941a07e2502990c61d26414cc60cb8542a3071d1489a4b7789362dfc5bb851f0a4a314a8b7c1730a85216601788588ed31bac8b742e3804a460a16fc76905be0b8a997c48f091a30da15ac29303ee0ad2996c623265715743075329838a19a2993c55d0c6e183a7cfc4f11f3d4c9613685c0867f0cfc26b83e69f5f02d479c849b1f5d4c8e272916509bd4c860e48dbca63f0814163531d8c6e16da98dc1c51b794c66313858aa6230d9c2404f6b885e3daa981c63724b5465e1f09196a5eb10bc2138b209c7705b471d52f38d3e18dc2dc52ef803200441678a4892c31a3c30e8960a5db1b44377510b89f2442a7bfc69309ee3dfa96bc09b029e4bb23b9c32b07a21dcc1a84aa7954e0ccc03351258c46082416282c10d0202bc8cc86129ad710bc8924c97a5ae35ac64b52e98c4a1642971c0a3014e138296bc12b192d4b4e0a880810eb14b1e3228649085e1c5a960c27104314afe20f83869adf35bc7028e5d03d238c26b7cd6f03de07ac70f4d6f9bda07b46ef4ceb8e423e9438b4ca389e21f6a64ccc990252048c6514c99993204ac6b74ca199423212470c64b11c21932674c88f19c7004c0214ce19916338c0928cee99bf337c0928ce8994333ac0928ce0992f32840918c96a57b005c06752b9871e11ac4644d6b825235aa958d2b525614ade0e281c112054ad62e685d315854ace01692c4a5632b242e48ad0a5571754564529d85a6051294ccf7b0421)))) (q (q (ReplayFast.packedGroup 6 0x51a720c7bd0cb215ca6f5c623244d2b062c48a1d0ab248b23c7c0a30231172e5498ac08b8f1e3c2e385d10b962b0a2e3c5c715913306282898e9973188488343cb8cce19c41e54caf8032084410b827122b1322e0e28c8b054532462558b5a8e734e1420c87389543008c03c8125154204020e9c015001e074a647c62304120b341254c8d90621ea485a8574991740842bb4c89a2e6443a643c6511a4532162138f58945328a46608caf043a32e2569c44508092aae54884fb15552ad655a84f915a5320e0b6930c99030b4c165811698ff1b3c6b5872c98fb13cc14e4c7b8c4e163a4ebc45513ad31e680b8b9498ef02ec8464c75a5ea145a639c1730a2d31c631182090c2531361f08a1e971f0184035808b1f06084a59bc08b00c12ba602d836908052b7e16786d315bb1a2c37749f98c5227e254ac2771ee11e2e03f878a949b0b4c1904a29945239041108df69453088c10f8dea8fe705ac79947df81022a523eec32b22091e3e5268f4714ad1d66322864d0852184a2dac2cf00b63c3a1bcc3db062f1884590431180d6077a0f0c1ab1e11058e1c58766820b14bc79e406384da41fc12540078622164c082800706f231f2003c10500c6324418b8c8f000e058c644842303c1058e08283110b26058c642806319220c5c647800708160e542da827500ea10a43f98c870fee0cbc9ae4105862e323c035808f18fa041463c81ef2735041618b8105191d0c4618b8c8f0eb231e4188810580d601b4082431182c6321418b8c8f0eb231e42cc806319224e4c63a80070b6a0c4463e45b598f20c5c0f68c8e86f3058c642806319220c5c647939318ea001c188c76b04d62ba41468c8900ea321c1808add08160e54217832f191a0de40a985210fba1e140c0416382c6018c6488311085a01041c34163862e323c0318c9115be31f42da81628f1b0e6c8f245bb805a4312188c06319222b7c63e842d062e323c00381e180ea09d40b1c1ed18f1018e18b8c8f00c6058c2c985970b2a31e464281e718f60a146448add081e078463b802d03563f2c00d806b064e0ce41888c8707164df20f0c317191e058c2ca8c850b2e31e42c985bb00d64e940f045bb862e323c0b185930b2a32141428c890b2e31e40f38c7b272631d4003831107160eb41db8c831916149459b8425228a4e9a188c043189a4e0a142c0911e55058e1428c8902c6321420c8317191e3efc641839106520de43ef878f0b7631e40488317191e3eec0f681eb18f631f463b8265062116ee2dd8759862e323c8ba916d275116ee0b18c8508320c5c647828519123efc641839106520de47fd862b272631d403180070b761d640678c7120fe09b47e7814f18fa31ec640939727611d66315831702c616ec13687588f17095c8094759862e323c1428c891f7e31dc0b18c850832320c1c8832906f21f648158091000e31ec9d481a7228a099c20e8c870512086c3c64285a722058c6428317191e0e5456e8419272631d40ec87f70fe23fec1bc832f0916123c6438c8d18e228a421382850eb10776047927282c70774036841f084a1e2c0ee8317191e107c644939318ea10ac6468521156a15041db8163189a31e23c5c37f26ca0ffa0eec317191e018c0ee8c7d03da07bc63c8c77005a06ac00d8331067a497a0eec317191e0a149c98c75000e023c8aa8c31228a31ec1348c79035232040b18151076632240ee8add0f162e3a18bd37118e24eec1dc831718fe4dc4638848d277916be1dc85af18bb31341c34317862e3232574c42918b928a663a800702a605349c68c8c90e7102c1c688728fe74e4c63a840b085e323487c852127391dde2ab858e8ed7025c3f94063a6e231c463f80631452321221ec60925810986210852f0a21069638885f0819b0c04436409980da0e02031c0cd085632349b88c71080e057420f8c8915ba02640319006819b005c1c080cd0ed61fc49c983b3076e31d4644843d191503369b88c71019a053c9ca40cda6e231c404c80cc820b001c0f681a480cb1c2c3424063849e00540ef824f000e31e41298c7d186231e412f8c81049e001c03182ff04c232442148c87085a3214197842f191a3c9c644825918f6094c63e825f1902019404c82a9057a31cc26581050ee21ddc7fd817f22be320c57f90f915d1018e1308c910852321c2178c8d1e4e322412c8c7b04be32040328063049e026400a86f10c7a086415482bd18e6132c08287770f8213fc29093949e4f098464880070846456a59bc40f190e2cdc2fc832b265d338e0a990d2971f103c1319012887b0e2c2928add08792cde56e8c87081210d256fc42d000e31723f9c26b20b91e3612e8b36862f236419c833107fe23640488ce2850b001c1278257034b30c463e416383d607b463b876518f9001e003838b034a32240348c7f01ea322c9b283991905001e0d28c89000e1024643878d190a058c645816f876e1d9a0b1c1a51912001c2068c8d02e632040b88c7102ce31d40b68f2715ba149418b90a6800f001c640816f02e631c49df8c8c800f06946448add0fe6058c63a828518f2052c12f8b8f0f0a001c6388171191a14840c0831780d201bc1808303051a31f2003c28518f206946448add0296097c809878b03ba001c8034163834a322456e828518f2052c0b1816102ca0c5c6384add81024e523f9c5930f1a) (ReplayFast.packedGroup 6 0x18a412648198e3e2062a19c4e9201550c634e86bca85f37f46ef859d1c0d50b665c867f1769359e2498d669aaf3aec6ab542b841e3d9a853c4571e013d6616590a69e0b3e947ac4ce58d0219dc33e86830b7a3c1467254298c1a184c1389298a76f09bc9db54279bda1adc6f951338c4a0d9c89951b786c24d52609c5e106ca12dc35c86e5182516362f091b70bc21ae4339858ca84b4d942444bad8cea12dc5d654238ab606ac2c55421894a1284499539f82921bb42024ca18056010a64acc951941327e1919058992b327c095812319294aae5278c0a9ddb3bb4661808319753bb603d807d1cad295e662812b1b6d077e9cf801103bd293e52b85d30bae293a52bd2ab14ad376e6ed85251dd9077e0ef80730701507e187806699530eb47e1421d843a32a2a0ec2f5241a0bfa9b1c02f075a010c04cc331075a0262774c39126c53b367668ed9071a3ba26eec1ab005a37741884fdf871a3f7a4b3c96704fa28d2a0dc2cd0581506613e8964a143102421a90a10095505e2598488a01f3bec2434fdf8652403a47ac8e509f623d275dcebb092612347584ebb9d66123c75d4ddda2da3f7c6ee500f8832403a7efcfdf22d95026a04851099c702046714fdf805a3f7aa0ac48b1a91504e36886852823117c22e801a9bbb37740d5940f805a07542aa925e9fbf06ac7ef540d8c522b4aa05c3032809502628c871f0e29501e2478e86a80b289c2e98a329bbb06ac016836103a910ee207843a9b9700b40ea4d9f9bba372c2ce8d9ea80717849ed5401814e39229ffc54702ce14fa9fed3c922e531fe63f8066a7f71c7c7a28543012a14fa928ce49233e163a332c1c524a219926b6cc7108522d9a699c03303a934c6034806b0a060bd438c42599dfe2af424e8a8683fb06a412c81fc9a5f188c2b282070c1d055e0ab8155029e056c6b641579a5e05340ab8d329a5f34c46974857859a082442b53f989e202dc893478d81061e329fbc06900e211322bbc54b038a15da559c4fd1565405e80b86a4a7eb0bac9f9c2cb0581249e25684ab124d34de0a9815d1a6d374e9f98dd30a3a10c2188c31100854fce28f8430a7e33a9c8d58e30a3c3103c8f04f6b8e2a3dac38b532f812e113256dd32f15b54fbe39082eb14994fb6104914c9aab122c2468d54806b100401a83fca553071487e85c925514fae16a88f2a7d33d1c2e045778b9215da9f3d3110cfe2f0a9f2c4b918294f8e25c8c08a7c345ac1b085eaa7bf05b408d53dd9b662a72733c043011e024473353db86c228729ecc6371641495e7df9256a7af023417053d58d22173435353d38bba44329e8ce011cb207a471653cf86c21dda9e6c2a701ed4f2e00b801301914f1e9e382a2a79318ec5904a4781f6291c79c53c7917e02dc4fa53c5916a02dc4d54001825200029e1c07900954f061498f51838a3d429dfc9f3016e22f29dec58f0756162a9ddc8bb016e27c2880c9cb0c32275212dc25f04b638727d1cfa322014ee60df91b29fff048c55142a19ffe0a824c4c98913994ede33b866f0cfa1a0c9d053b181564eda8b2c6371e592ab68b2919b0a812a4e5498aaca6c302f4062801aa6af05349b04095812a4d5a891d0b52245076604081d8a4e31a5c9385125859a4492115c61b04554ca62e993289f2f0b4c7cb4b618da62d820c3c569030d04be2b4812e88cf12cc2334a5980de2962000c1570001458e2089162a663025c9394fa18e4e3e82979c727266137ae3678dea98ff1b3463f4a0f812e283a6b5c7111ad549662ae92f2a3931b3c92c5121885244827eec72323913dc638f8f70943b187c50e416982d23f727f1c2f11fc53c3e1678f0e9ea318647a850478c32411a5f5c4b517d52d863708b6094b30bb452c4de98a3637a2978c2cb25e149be286926ea75713c492650d98e4e436284fc767213e1002641c4db19053ea601b8fa8a6c301e49b052398bce48e42f653a98a8e1b941fe53a789b63d5a9c2c39127094e96312844506c20ff29cdc3c3077e440a9cbc27303c92f2625c8bc8a72b149c267843307920ff2891c28f21cf18a48734f598e423d6283ed07d22454e4e0d692c08bf71a748f890eb0bf644329c8c5df20d54e3625b8c089e7b3cf421080690a2d0d5e1ab8480a70711141fe500b88a6402c2689063816a418a9b8c55517854d7e3148b72a6bb17ac9aa535788462a52888d111228d4aee2ef92baa187430c1a290f310be420442e532f95a218b456a530d8c4a0f741ad8402a4e7108c2265261a4c201d42868ceaa4c3142c31e920ca3cb093412182cd258145ce309860d22bb09c4326515b80724d7a883cb411c912bb69ab8aeca20b09b40f28273058143e610781bca1a738741568e229eb33d6438b50b58c42439a853c2eb1eb24baa3bbc61f0eed41ce0e28574886f102c21b47bf80460d3c93080488aeb1efc36d88130f6215d282ec61d039220c43d48575a67215d281cc4a5224540ae0a48141059e3e1a7e7c14f02f919962a586990cc90a2e149828a971f155c62686250eee41040d6803304662e3a7c1c5a91e213dc634f85070c821c4a7b0c36125d117162e2869120713d66390831f063a3dac38a47dd882a1f7210fc045043e32da7a3caed07013cce00a801917460dba795c72721813c9e34f871690eb21d438b48958482225443c42af88260aba784c0370066)) (q (ReplayFast.packedGroup 6 0x4ece368886e8877020c21d44d38d26134a7bfc4a51efd2e8e5a78ba29f331c9c7cc529b8e4e526a8d7c16b235d3f9e166929a969f1564a5242bb85764eda547c459151d2cae0a68b4f029e3f9c595539589ce4e525c0c4ed17014df6204937c992313b464853738e464dca8f0c25723c13f8e0378fe28bf7176c2fd4ac18c4a2b0210fc27b043d3cce0088f32a10301fc9d947df82a61f7a7adc0f51add375e7c38dd6925b1b2c7ad49258c3e24b20cac623032912a649284a8926720c4990854d20ca23dc1a28693210117fea2e85ff162d249e7418e8d071a3a62492c925124e12bc49948cd894a2332a71c6250b154fa633a93e88e6705ac27144658a9a4a142328732933f270427689a891af139c27788d6914f229c27884e91151229e4cf84eb114d53864d184ed1375537e44584ef1201537617982f100e9536e1798e3b1e4d536647e8ca31115535e17592c6a987065c7c580a3253928262e98a08a5870d1496154a9a98652a490194baa9ab1b943738244a9a71c9c7df8f98a197140c86554d182e64602865cf710e3e483c32190caa99f13ac4da54cd897e42663939098a89b1a7ca2654cb895626a2a64c0b517a5531e3638ac4a98b26ec27788ac963f2c7c19054c38ba6272aa60c4b9016a3052a0ec42108465072a5fc4a1150152f62508a76a49b26ec4d1924d115952ee2e689d0a97327cc4d582dd13011c1e0b58706a96f3bec1abc4b9090612e41ab9360956713ec559526d8d22271a935d06f12e529c62508a709dbf044c76f84e30d0638ea76fc11309c904461668017001e292497f8201022201d24bac97513a533963378ce4956f12849354a7f94fe12ac55b49a5937a12ac4d249bf9dbe26fa4d0d26d134213bc45354b5806e006aa59c4b917f552c62e989a281b70b5406d54af8c522b72303c16d0c0d52b634486250ea952aea4181090a0621d2a54c5d71335295636586c7142124ae52a861b125549b6278926ca94f039c076831ea50f1b2c36389169eaf3d5c3894de985aa40ca49fcde9250e13a449f54a586b64d52a51d3bf0545528601980370291112e22585071ed5527e2aa90eb06624b2a4f2c6cb0d8e279278ec36726a937563938f1c9b0b189c7b14acd8d8a1b1c56b4a53959a186c4ad487f8bae1734529430b861621fa667cccf1b0a04946ea549d86ca4b62535c4a1094a173453549ef894a27ba538c4a514e1286625284a11431233625088cc97e31a045f8858a9f274f5c07b4e8580da01c40d04c799f26264a5cacb9510d21f2442f90a905ba31e474290aa9f97079c7e58244940f1b2c50351cf85a6473a559cab31519487e07b802b243d526e25a9098a9330b4c0a4530980d24c22856d0ad1101525e2b0848309020d649b0456188b23bec9b083690911157e2b0855ea92b145c0b684e48abf19fc2af9361090522e627e88b8a90b09146998248a0fb139c83e4a9583362a52523c4eb148d112e25f871f26de112ca4251c789e2471aa49c4f109d2235a620d06f188242aa7b5c71f1ed5524605a908d16c525062178940940f1b1c50342a188a202dc1508470a91f13ec2528a84a1130b34844537593f2440c01d9374a91b0b54a45c05f0289519e39381971499413e393904e933b06440a1816901ed25fe31c863b00e925ae4bf896b13392c86a338b20a91309240d88d32842f3dec10b54878d163c729b7c50926dd51d61679474a0fb129483e50c38a961a4486152d5868a02d496a52c7a58e1c52a42d18700e94fee77d84829ed74fec38949978d3e2d2c34248a5914a13bc4cb4f3b80d63cea189c72106263daaa41cb9b023e14247a252fd8e2e4bf438a5481823e4a72494c5070a120bb4494547581861c7c0c884b528ea0522a3fc1bf24b93ff61f08ffca8fb1c743668f20a8f71a6c9fd925a9eff139c7bf525da11a4974a1a547985aa017c51b545d85aa51723f9cde710ea1fcc38b46f38de609129f4c67f0d064fa2a3bd0cb16e201d40458148a60305ac98040ff81fe030c25a819128eb12241fb8546a8e70bac39092eb13621c52303cb1102320a643034803a5e6200c2848bc6a1d3140c87454718d264242810d0210aed51b630e946ca8df1cbc5b3507d89ee41f2a36c1c927f151ae2818bb490071c7c4015469a6be42d40c354678ece17025bccb791e0d51963148f64a8c70f849ec54618d3e3dc467552278c52489aa2fc4c103224952960c219258209bc38a52c385aa017c58b814707924b0a7c8c55d1f215176314805f0495516e2558d22a8b3179c3d0529b84124a6c63848c7918e0af48fa48c78c420f8462686110aba231aa2bcbb5232e19fc57d5455885e145a57dc3e1189a2bec27153258ece4c92a29c55d0c6e32e2302c5030cfe19cc26f86051e0d2f361678bcca8a31cbc342544f88ae2f2aa26c50327f63c1aa25c63722593c1e2818f06a8930bc431f8714a1d34bac33a90e8a88f18dc85f54458a061c7c2a151958c461bba5d8d19517620814a0854438c4a101278dc6c91e354dfe9bf801b1df651061ac8480a35f0af408d5145812646ba7eac0972289196e328865b1fa93f4e2288fd2a0971c9c82545c585261712a1fce891c5a167475050298e4e0b4c814500b89da13e4805543d8c46183aa1dc68b0ea93aee393819d1631356675d8d58a873129483e54378a96322aa1ac2d500be) (q (ReplayFast.packedGroup 6 0x284a7f2cf151fca1c52942c2f5258d49f633986ff0c1944e608d816b02da1c5a4c7c50d131d2cde9168031166e01841fe806d24210cd619a9138995f1cbc657801aa4d70efc240525d885e45ca925cb3707f9224e44984f109d624c291dd4cf116548d630e890895f7129485c49ef894227ba4d2c6911349224e44884e911251816281860528d62beca76522b940613b44f9482da62a20b2490c9210c3a289a8ffc4f516f926164e2936d13093de67b391690f1d22264448f78a3f70b744bc51e989ea18aca1651cb96aa4602660ccc100e9460616082fd22d30b040b58f66952714e429783eb09bd259654989649773120c33a8bb8a297127c46950b98c3a253284bc6ed080a100c9fb909381221cc282dd23b08050d561aa862107be4e0a774c0732455307e60f8abe9dab2a248f48a809d9b158c657ccaf1c993b26035806d0c993b0e3629304873f3b341cf8ed51d920e4c7614ecd9d9a3ba476283951d813b561cc838f1da90dee19c837b22e526064c082dd12d908463108a1f0422183275ec4450c421012437c6cf10dd39ae56d8ea4953742e454d4e4d87be287a6c3c55d1e592a4e30e8ac88b97172c27b8a929a5318845ca4aa78dbe2a9c2024cd187be25a2000ce6b1b0e393475e8d290002334281dc01706dd4066216920c963f3e9458f4fff8c42100a7f8c26d1f06453275cc7252861373e6e785970b323a3a6e7ce270b2a38ca688c01307092f3e8b48b80972b1d64307421184e208425c0c72f0c1d20ee849883b06412bd638686a0955700e41b741d78b0a075a52fc27720b525be0398fcc926724cc4b749ad92ee3d5492d49718bb641aa4b7cabf09fa2aaa499c4f71555240e039903a919f05cc8a58c72918709ac32448b59d1e38cc2cc8ea69153038c7f847918f2207ca452c325063e46041348af491471b4481947a38f461f92422c5f10a811e8e1b386251d7248b4019900f268a0184036808b07ce3e122a8c5510c5a49f4245859e8e07542460a45ffa926297c27588ce88e7043400d436d9b9e3ffc79c41c7838e2752158c54923fd071e1b695030bfe0db415881c729521c0c4d487a3133252a4353885f10021ea427481c703220ac42508451131a18944ee8909136a2e544bc82cf021e3bc480c80b501762e1c15191fb08e51e8ea5682cf0d261a9c42f87a91212253c4bc47038322423416a80b501760304a568b87133226a425084510e060d149498c7a8bff0db4a8181c706da0ac434981910d8e52a484892db211a0b5405a94ad1352472c4ee436d85620db40e3454d935613c445a42b193964d3c15842b5915a268ca5e924a856352a4363910128e1071e0e38b810562267c24d8367108a228c5fd88ab09d626b2158cb81038e267ca5486ab10be1ea41b382b1056a11b40df854d11564abc27580b517a626b22a6c4ef09ce22a4a6492ae88db1f945e180bd018a2e1a15ac36701860a3c3f28bd3037e0ad427382dba0de25c215ad06f12dd0ac61b3885f0f524d1484b9361016a15645e181bf0545071e5c086d9295217fc0e388a529c2534ca738dbc838f17fc5c086d90d8e52a4355885f10ba53a414782b1038e5384a69854d29ce1e8a0e3c121038e2f3a158c6d9098e139c94f894b08d9071e23190a90f5224cc4818973246a0ad40e381f7013a0ac405c82db11852f3e49989868bff2e0436c94a90bfe229498d94e0914b126c42288a3298a22ac2758d111359228e25784e709de211445493e31149211698b8ef28bff1b64a7885ff11461aac43487c910be1ea436c80c30d26497494281bf253e2f3c93545ff8d56217c42288310db22684a70854d0f4617fc83248a38d56217c42288310db226144c384ef0a9a1e8c83285ff11452e06a858b810d8e52a477f8d2325b62704a3f95039352471c459547f8c4a540c4d44b81aa161b1ca548b81156e18648394b81aa161b1ca5486ab10be21a43d487db0f92185c30c8b63130e26ec92689a3170247f433180b528fe0a72a85d50f0d8e52a4a85849b29f61a4c96d9090aa1752a4363950f1a464b6ca548367268a425c05a80bd018a2e1c8708bc2a12f542c84b550f8d8e52a4a8784a513761864a38550f8d8e52a48808d22aa1b26643534e418d4e217c43088311c81197e822824c88eb197c23a550b839a403a961d115228e02d496152858d4e217c42288310a9a4a142ff910eaa131c7c0718b18a9571c7ca554a8d951a13ac47155078c4a0d8482c8ad2aa0b1a8c2f5550388a22e02a80d04515fe09321b6c4b506da53fe3128367262253ec5fd845929f94be606192f8a9eb030c16694f526c153f682c922ca9f74d142b09310a41f140c90754f9859a53d2a7bc4b906ca2fec312931108b21584916934520b153d614b82051ece2e443c7500d89b605b4806436d86da53ce37382cf01fd4be60c8908c9793189487d436d818612d45e4848906da4be40214b8185aa2e02461c8c30eb52e0602f8b80a72b13dc9ca4d1197b22fec05a83451a2153c63638d23298a153430c81c50f4553be8469145a86a4514a2e52238496488c12640bf8fca2f0c06380bf170d53b633a8f44a9d7440c5a689f8a9d352a45b187db298a4c84a6f54e789da252aa72c61b12411f863f0879ca9a7268ca52d32111f917fe0df83450bfd526e04092d6a3ef11448fb53b7896a534a9b7c71f26dd) (ReplayFast.packedGroup 6 0x7e62e981f92642275c0e3856b11661e946de81bf0ca223f447f86c909d6544441448fd8c420b341048c8f00ba015c72692fb149245a4a6e949307b61842414d32111fa23fc3648ff68ca34c840fc81c70c0a19444f694de8ca34c848898651016a02dc1a28bd313da23f23d2c1f9264222cc0e386210db226344848829059a512c4da89d121e6217c3d488011c8226a4a1d89c102f241f22b5c9d703f2071c310950b12f222cc365856b19c226a48618ff713a2518c91d456b83f226340e386d9105226d434989791166542c353911f10be217405b87a9102e26a42b587a5138120a6459860507c2270434993ab02f212944d491ff10510226166820920aa323c726805d25f62924774808893af27740fc8f79264222cc4c681c720f2217c43487a90f9224247d680b7059a41e44d489ed15ba48ec4eb89b49f5b0a7c1518291037e3eb24ebc0b513ae3f6a7bcd50d1ef222cc4bc908f13b93de60fc898c97ab08248c049318d56217c5ea8d230d9224c27b2c20f14911a3e347890c9ec7083c7bc41f98ba607e2482c44506be46242599031282e151c19f8fef07fd23de5e994a717f507e60fc88f7120a1a2c3148f6513b92416a87890526352df636786291ec619bc33588dc951b1c84168862907c24ecc82086670cd6015c309820324c1067e39382cb10de199c337862105d620d49fa865525d61c540b691530c120d240cf931507fa4524190490da642243218ac7db1f8e072454641f983f241ec5be90790c32217c36291b5194613bc4d489c10d160b4431494e9247507e683d8619062a07e283dc31513a931be3e590d096fb25844844a91a21643c483d49ed87c231c47f3867f118d23761048b591ada31bc1a648939126139c27588e491272a4427788dc862b27b418a889315bb41e442e8f0310be205c34789b51166270488584f90c561eac16c90890f4a25e2449c89312c2537a449d07910be1b1444949ed8c4241e442e8f0310be42a434783e111ee27b422b8b7d23ea13d407c87ab0f2e0b6431590890c2207d45ab897893db0c544d088b313523bfc80248f7a6422422449d28312110c5631086cf20f2217c362872711260b447b183151e1a19ac47b89ed114e1f6a4f6c893062a241645989051d76266a482c6d9231a26a2449c6c520f2217c91a87db1126157445984eb20f2217c362932129b223fc22b88f799722ed431589ec91271b1483c885f246a1f6c449907910be1b14990890529b2430c47b48938e4e188436786f105963cac56e866b29da224a31dc209225a18ec8c052d58696539a949c29721f1423e42f88690f5242a43e4836c9fef348c32892d5222515ae79c906f016a15ac86e844f1fb53eb65ac8fad20a9390605b82a30ae2423a329d44b2525194672086530ca23fda348cb5b0d222412889d1130ca2197488f537d896a3efc5fd4893a642224a87cc56521f1196e36b865a88ff1b3423f527d8dca49f2726c5631c99304e22c9440975b2eb460947398d9e50a2018c03126fd0e461c88738a6a30cac9be42278db2089a150c4f10541231e4639456971705545c54d318e3e34c2556c0a31559374e27a8dd295430534550408981124d42567d0651ae22b3a443c2d30e42547438a9109227e199c3aa88869f6b4e5c2f28fb51add46362569004a24b0824892918c8b8b245c2e28958903318dc40c4cc1a69233020fcc68f03f223c218ac68b0629548e71d8516aa43188c1048b67172225fc5ca551f8bda302a4ebc68313ad32362e98aca9867174c4a94a7f9f7e03a42444937838a15ec6198a7f20f2217c4b08c8d08d624da254c6a312c212a2a8ec18f149954568da95150fb5249e07a8926aa370b4c9764f77895a3dda451c2d5114554660e08deca8eb1c7ca3a80fea14301f485050f18c5643c2a8bca551a455456364894893e31b2c36389f0a90f264c9285481832e530ca40447f8e42521a06dd2fb14863bec00d847f01b528867f88a20aa2724e4648894ca34724e48a38946a00b02dc80291a30d49544605b9112aa1f270445993ab1351542e1498978833306240cc9492944328842f540658d9e0f8465c8c4d040e006ca0884e5176a02bc032496b92d60ddc4ba5509a08a2bfc121550382da01d2a78cdf91c4607a472854ed87c232e48b98ec9084600d251eca7d06ee28f2a74c72725d94b6e96d89d4a9cf12b48a354518d9e5142a69ca9d09ba27e28e6d1cd12994d1690d8404a2cb15748b2462f92ca4d1457d862ea05b18dc8a641fda05a07f2932c0ef24c9533e21184210e31265e3668996964315745905419a83228ca28ac2f1041a1452a64c3db00e928862ab861f0d3e18dc5108b20a98b0d6c5e454938c7e18f403a544fa89e348aa3fc72105da407aa27c9a5212150c61e489689197114422a88ca944345345df85dd04da28820e1c1c31eb91c0e2598702a7c302d43d153838e3e511c284863710320bd41378d86a48b491453c536d87c247d4271867f0e0a32e29a7d3e10eed2f3e91783c68f47513c3d14a8d8d921b2c48948e791ce127446941d383a62f3a46bc8d71519296652c8f4ca5271c7c31b932d288e20641019292a68b42e455753158692100256acad50c322b22982c44715554abe0088060a53f31cc4d7444b897e112a66fc6130c1a18fc7a64c999932337c00352938a120bd2509c6cb0d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b34351931713364fdc1c085ed124d08560fc82d305fe050c0a483cd00721a2c06a882910be20c431086a30d4208541a283f107f61ce48b980711f0d0fee2a492350ae508560fc82d305fe00e406a8ecd0ad204bc23f848881ab00e40fc83cd05a61a8c2b4882910be20c406a82ff07f641941a2821487f741744834215a62e1a2c951812f0cea19ec33f868300e231a47a388fa81ab0f34414885f106200e40fc82d301aa06fc17f86fd07f60d14097900f00de121c10a81e50fd511fe35193171336178c1c293f7124d0fee2b48b631ae24194567896112b10bfe01c80c303f104be097814285cf0f344cc803903f20b4c06191cf0182050c980805505ce0bfc0c3810b0e5e16d217fc1f905a600e406193010286473c16c83cd05fe06ec7c38dd7090e126c1a283f10d4a4f2442f87a921524a5c82e89c9122d0b9e1e681f905a600e40618143168e03041fd818702160b9c3978d2887f70f340fc82d30072030c0a18b472602473c4cc856905fe233c0dd8f871bae09dc243849b068a0fc4352861109be217c5b1929707f50f360fc818f07990fee4fd905d12021a442738944879b07e401c868b0e4251a416983cd064244240dd847e879b07e401c87210d1651a423f82ef03770b4c06191cf02860fec097cf87090d00e60fc82d3025e00e439081bb0c525194161866f09520f340c7862905a61c8416194650cde12a47c48f2300be423494e80a30df6245419046fb973632e43888bb489531c8416982eb0ace195497589410e290f3616987210c520b0c1e6831309510f3683b88ff286906ee0fc818f03f204bc01c83cd05da0bbc17586fb05a61c8419286cd12521bbc16180c11dfe25240a480551f4a50742b4806d01ea317c0dd8043077e4e1a4a4c0e9064924f60748148926f142c32090be8df700e41e6808f05da0a221e6c0390e4207e41698321079a015437d89298c2e4c6a37dc2c30df50f360fc82d300721c8409780c10642052494e80b501760f3477f86ab10be1ea40fc828f20ba49d248ac2c30e2e1c540b6826b178e047c26d8400879b1c84310886f0e5e0b0c3378db30e2e1c5488483cd08020f8430493f5023d00e60fc818f007120a683c88290d5524464eb8fa8807307e401c812f09531a8c2b48eff211a12a4481d39b0bd9171683b9435035a2cc2254c0e901d63a7a01cc039025e15a45b181f9051e28544cc93212a250f2e990893c861702447d942c38ce2476206ad10f2642171201cc1f9031e0b0c2b481d10c421b3c0fc86a301aa19ac2ae803906160b9c7da40d583f20b4c09782c3114a03544818afb09520f2c02085b487971a4c6b0893681ab0b4c1748107079603542878a0c920707e4169812f058622944884887a2b23cb4107801a8b6b25fc46343cba2120ba413f42c383f2063c09781f905a60b0c2b286930d4e217c0608caf0176050c08689490795030606086fc85873b3409781f905a615a44a682c30b6a24544818929110d2536097894994e24ca44f745b58b6a3b342b48621025e07e416982c307c232e49e48915051225fc52d80e904fd24561f0862100aa52648209305080116d609786930d4e217c41885b515f624da2dac12f0d261a9c42f90a90c4207e416982c307c232e46269173085e07d427180f926422d5c48c403985a615942b185b51e1e245401c8148922b15942b186810c424fcc2da860b080517de1f085f6922307e4355885f1002205c4ee9321127225348058946918f1884796860d234e5322452c3e11972465c76f9454910f18841f08cb90ed225fc8b942c383f21aac42f8801102e4c8449f92351fea0b0a3b4c3e10212138a1e5c69303f2205c4009321127e0b0c80b8ff50ae2468a161c913122a246c8058910837707445bd8b9718b6313c290894a825f07e40cb812f110e017c31483cb10064a74161852f02da1da40dd8b7d2901221e0fc8569110e061c23285030a12520475d9044910f1c9c169862110de3c7c333946b0586141c284888700d601542248fb31f164c5401c83df1d760dba443cfa52926221a232c1970e4e0b4c52e90d928c2110458f42c394ba43642208cea825f07e40cb8727025e017c314929d058611940b6876920d206ec8c7828106911da60cb805f253a05b4314934709b641dca33826f262911960cb908d01d64bca161c05f0c521c9c7c48197253a530c8468f2316fa0b0c0b68929023e4d1ca3342c38e4e0b4c5da92f31736529a097c1f9025e126c7cc8445133612b4a52412f83f21aac42f885d058604bc50a846485871aac42f905d102e20040fc81970e4e0b4c35185690c4221bc78f88a50ed213d446382c28ed31c9c3108f8905a621bc52e90d925e6111422085ed069a302ca3380ed221236cc3b448a58e4e0b4c2b48197114a252407a92f2858719bc1698e3b28ce0b0c89f851892931c9c3108f8905a621bc49494671d76442489f8db30bda1da4a538c5e88cb41742b48b630d26542c48c893912be11947fa48c785b2231c88c893d28662522494c17305fe09bc13b8f2c900724a4140880293af00648ed4929832e4bcca33944527de24a24e4cf3920c60aca4e2cf651e1d12a635184a9139123fe0d692c0907f1884a499340905312944e241c38c3a070a3d2d37d2535194641f91e91e8115ae65a859d19951586993826d24b10d5e25c856106ad) (ReplayFast.packedGroup 6 0x24fa52dc3c524d5292e322850f0b9639aa35dc5db0d75290e13e8952941b2a7483b4a09a422163a4fdc01700be4c34a3c49a7969e31dc4d349c98a221c4a4d9cc99193a0e3c64d41a98a1e191456d85cb1da234b46c48e4f1c7a009404e81a92279269e7b7801b039a2e8a2adc6270ab6072c2c7499da08a0ffa4b0c6d1244d2566343947c920b11142599189120a4ffc01a8518929b0f844924947a45e4afc7e183fc928b13d48e949438d9e187c6ea49418c4a155c3bb83e119bd24fe2ab8b94926324c42ad8f1c92632d3c9b091329253539451749278c4a3712475c8eb016e29ea48ecb4d0801246e55e84ed150d227649d80b711390f3630e83cc922f440c4fc8345079216aa48ac1c5247d244e51184ed1435243e04f8aa0806b188403683db088200d21b1c36300b64102486c3df162d031e6098a4306d2031c24440c185a6063c06048518d8a2142483d0ad24e1240e22886990f7524063b3909f080523ee9258402919f337470948a58c422ed41f085b4879b1b140e483cc90874114170809108091ce610292ee8df72f3c191468f8cfa19bc79045f18ede0ffa2e2c6cf232915ce02e8363281914069a48074879706444764355859e15ca0d7c02f06dd03ce1b78aab0df9013e01c81c70c4207e436786a30ad2013c079849b06aa0b5402f83b5035e11142f685d326ee14cc84681452942028c39793dd0b8906be1da89f907c218841be805f05aa06444d9917103aa051469781af02da047c4368b5886ab03cc24d804f03f20d541e584450892030ca1243cb81e60d5402781f90936030c98b8eef28ea26cc24485f126c90df602d91c086ab013c1aa84450af203ca1aac04f0072071c079837d06aa15e21bec1f90072071c02780f3093626cc0c885470dce030438f850109ea1a8c2b482a703a20df44ce80b5079650146468fa314110f2e0fc849b136613d434786a710ba3c0c1e5437d86fa271497d8e3b00360bf413990f8879700e425083cb29723ec2328c05b237d03ce01c81c70c4207e432882d5009e03cc5588755076a1a8c2b4819101820a9c0ea86fb120634bc2228b0b1d3e18ac27a8a85191903ce0fc865100be0b540278039038e188436786a30ad2064497c84bf01e6240c39c85d3181614e237dc6a30ad217b42e98e9e8ca300e40fc86a30ad2194437d931710851bee01c8651009e1a8c2b486fb088a210e2f685d314951bee0278039038e188437d83df06aa20a682284008df707e401c81c7009e19440c885470e3e150437380c10a020a1c3518569054e07442e98e9f1c021aac2f2885f0aba200437d837d10511bee0c882f7133a39d44d780b52972445448e4651809e07e40c88039050e146c09086a30ad212fc2f685d30ca214bc15381d11b6e39747518e0500fe054c0be87810e8a00848228cc48ca307e401c81c70c42013c25f856913361a8c2f685d30ca212d415381d11e66210c45282cf27061bea452c191208a1ce2421c039050e078c6b74207840e5172414c9c510da221a39cc621080210140a483df15551bee01c82f71cf24c8447c46d78c4210043068a1f00aa464a348c0f5181519461fe8767124d140631083e10a021414200805500ea4ff433f872f021a47d22dad25d0c19013e2e9804e88ff0f7c00d43b580be0b54310914528ba50d484681450406081c54e80a30802438c20243158a92210a027c1f9007204843518569054e0c5410d82d500be0ed423180c3262e051c62385ed1aa233146878f4b0136243c02743b59dfe07e418a86a30ad2240c01c86a303f20c541538e9f01d603c484643158d4600e415381f90ad2074418a8eff262e17b40e28e04862b15a40e880390d460a9c0e3862103f21aac42f9235076a4c5c2f68c0d1c0a252c3ed84e724fe115c1f086fb176a269c63a8314876b00e491a81c70c4207e41da83e108fe4f6434788430ca21b5a23fc0390d4648d42b481d1054e17946068e051296513c2768a6f0b690ed691a847f0d22266c39c8c870072071c310847f0072071c2ae86a3054e20a45a9869f0c6e4c9c601826d07691ce62b480390d460a9c2f28c0d0d2648d45a9431580721a8c39481c7246a07e43108adf0d161a8418a845707c22e4c8fa8739021a1cba36bcb5323621b2c990891a8ca300e40fc81c710861a3c36c86d7121a19444c08c911309210e16785f70cfe2292414c6ab10be4c84a8a46fb8d16188422b8ffd07c22e4c8fa8bb5021a1cbc65c870b0e710c5642f83152642240427389432186244a348c6ab10be200423f86910c3a251c96a89388d234c8449840f381e603b484645498c421b3c167854924a617da2dac6d70ad25294648894a8ae703041be88868a93043c9b6447fa64224fa1fdc4471f650ed62e083b50b7100e62e9803887eb19d49a443cd8f7a4a947ae437d8216210a1bdc50b1f910c5e1698149253a02ec5cd42ff8c420f6c21183fc81ab48a408f403983f200e49a580d485cf06c47d4829b21c903560fc818f01a9061e20e91f881ff0fd41fb8b611ba9035606a8727007207e4345946901fd03560fc82d3007204bc17380d5030e271422c8ec6842b0df41bd412f818e1bf206ac3cd03f20b4c06a882910be205c17f81490286015407c8215025e0fc418b897f02da1da418b862b1382523c60f412f81aa07e416982ff007215a4097848900e2)) (q (ReplayFast.packedGroup 6 0x189c2c280b10ec60354032902f0dc202ec82280ef2406422c18e81828177035405d8ddd0c561b4436785850c4e0ff47b4805700ca40bc33c86e10ce21b34369867b0b8240d40ca80ef208a2bdc52d85e11daa0bdc56d904f099a12ac60241958c4e0ff4315805700ca40bc88b867d0cf609e403a83d711ce035c07180b281ab015c032902f01761b8436686cf0c4e1d8c06a8321208a480c2f08183038e2b6a0c1c6cd0d9e1b4c82292030bc2071c322897b1849035636886cf0b0a0ff47b4902f03061cb41878c6501aa2f845f28b6d16562f7c5d2859d01023f7a06ac72d0da21b3c2c283fd1ed2170c33c86710d861b3433d85c101aa40d482485f3208a296c2f08b1911aa3b5456d945b0999060e13b924e81ab1b44367858507fa3da433c86710d9a19ec31585c1206a411457b8a5b0716178458c8ed523c22b6c26684ab18a102ee31385850da21b3c03880bb002e0f9c3b183fc8177052c31385850396170c33c8d0d00ca1b8436886cd0d9e239c05d902f01aa1d8c0c1832102e6384c2a2838b24061784a5b908b15b623549288ed5206a1a4c35384cd10ce33c441189330a4e47845f64183a05e035419391170da21b343678183032a16142b4904501a637741c592030bc2071c0d44195a22e065436986cd05ee05d20cac6d10d9a143a0c1c06915ee151a06ac0d503161b4436686cf01de071c70992030bc2292a06ac1650f1102ee2c2862701631d8c20240658d120b5402f89a700ca4234a4580a3016202ec8738f211146249c5cd8ac700de01c45538219141902ee032908d05aa522c05180bb28ba07340e588e729d61d8c5a740bb81761b74032908d05aa522c05180b100be1a2406a88e706b64c3458b90e5057e481478540d580ca423416a948b014602c44d39435030628fc5c38c7b06b6006c10280d4830750d413282d500ca522c84680a301761b7405889a70d12043ca6993a08177019484682d52916028c33980bb286a2e8c57f8c7a81ab429408f40bb8176019484682d52916028c058805f11ce0d6c9868b1701aa481408f40d580ca423416a948b0146239c5a786ad00be4c340e580bb0ce6343433b8675134e1a24100810719a2194439489970bd502ee3398d0d0cee019484682d52916028c4d3805f28ba41dc0e588e7214a53ac9868a9d15ba047a032c0d500ca02ec058c0b10aae34344738207003502c61ad890c80cb035410589fb05aa017c0a3816101aa065436785571a1a1a24437820b134e060c3948065146e3c2c05886850dfe49f484283db0319065606a868905aa21bc36789a700be189c3aa8533032a420c1018b70830703544d3940327ae451206ac9a700be0b54313818315822904881840106b611cc0a391450396239c085810d01aa488403990a320ed11ce560910306b602ec2394ac19df2064402f82d501c6051c4d3805f0c4e451492b8fbf11ce04345604ef9969e0d6c2ac876318f511ce4d388e72289035606a930d08e5269e77c89a70b0a1d8c8814ef9934e0b54313818f211a522c05180c1170e163c551c3612a01269e0c789a685670b7402f8aa30f861ea48548f3924260aca551caa3215605dc13d948b286a03e49dc46518c52486c32894ea88eb201423a49438d12250a26ac1f52862135277bc6890b1e1b7c3424eef92f6013c4c44d579f821dda590cb211aad3b9674c8f4b1d2642846624edf8c0a140c314871f0cda1bac33384e11e0e1c5c0b582770a020d2402b91a91f3a024c1244ed18bda4aaa54bca9700913b364ed8ec78072272a735c4c70a1d393e0928cc49c8307444aa8b9c9c7b52840e74955838a255271dd10923ad25560e089549c27004c36686d3208a010c03680911fa22a9a6ebc6a3298935c616986890d9a35c26e2c1731e6136f6391905e9b131a7496e4d718e421d426b2c36b0eee28fa6b0c625170e3b947874cd1841608041028a3f069253aa46ec6db1dee424231dc5571a1a0b341048b6718e2334452492fb2686237431d46bb8d3a1aea6acc2cd1aaa4b1a651c8010f52328c2788e409aab082c8924d4184fa13ce0e0822b09e6253a4fec95113f934b624584931ac934a65218a2683c3116433a867f175a176c965845b0d0619ec34586b909121b940f0923299bb023457e436d8f921ec43dc836c91cf07340e5801a919b23344734ccba5f60b2265ace35091a3502657c6e50809247e0e281c1123d326e3928a4c9933092c1268c9184ca2942646c6e70dca0a1c85291550495321e2ed931898ef00e40e34c758b9600e454d4c69894a48f2232c50308c925062a483e1162e250236bcbc10d0231c21bec37d03a917de16786d10c420f842fb91971dbe19b433f85130dad307e1b08557240618948b982ff177d305631291c2981b408487e49ed83d22bfc72a4601859a1b4c34489ed0aae4fb41048d0d1c9a292497d827717822e445ea8f010c01300e3448750979f030ca79819102912f1e0618aa4972712cc60a4a2d80d628b2548c85f10ba205c7818a9096fb169c7aa4b4d84da4c1a21bc38d086d2d1e98981b09567130c8224a9b95662a6a598c93904fa286a590cd551ab12c7e31b8b20961701cc8954afb84da45d412141b59df206d256fc00f20752b76134941a959f02448c344859df6121255ec2691f352ac64bb8f550e252a1604b8fb294f70d9c9744a6f8c3e) (q (ReplayFast.packedGroup 6 0x262c4ae8f4720ae01bc0b983b914a2388c718940b1c3d04d67158e31083e168a081c35b1c4a04fc71581a5196204e46cb81351af2053415d851b024202040be87870fe21e0480a877f01d638b42a3854127520e640ec871f086a389c2078e33130644847118e1d13fe0ab42f78103098e3da209fc1a5196204fc15d80eb1c5a034c69f8ba717560fe4289848d1c5d0946026939881330fc404c8434834b069422182bb04a238940758e2d02ee150415583ad11b5110e12883d39c4a01341dd936484a3094403c81a484a3094415d80230242146c02487490f0a3f3c0c88d968577034c0758e2d1a7e0aec1e9848f0766389a21ec3ad1c4d0aee15d8e2506b703ac71683d3075a0aaa15dc0eb1c5a0aec717848d04a10aee0d282bb250234fa15dce2b01d638b4292808107a60e2c21e835b1af2028c0b69199057604621adce2b01d638b4292808107a60e2c1ad93690fee076421a8e27081238a49178eff2576270a21ec14f1c5603ac716812104821e0c3c090010e8a307465881350f6a35e21ebc3ed19610d6e1ad83d3809a32821adc0eb1c5a0d6c1dc82ab8556389a1adc0eb06b60f4c1af83c687a703ac1e986bf06be11da1e9c931018638c4075835b06be2fec95883a91ed2496428789331c5d0ea664f83fe874f149428e8d971eda38ba1adc0eb063a389c1d38ba71756120433a8683275d0cfe2e5804f15350c7606980eb1c5a0afe2478d3e855f0d4c0fc84b0834b038c6cb412580fa4de402440cd8f821e1c0be4099881238a2026c1a51c5a013406680911c5601dc0348085011a32c46cb85250132389415781210256049467d8d79057e1e3c15dce29098e1024637915e855f021465880911c56026471281a51c5a02346cb8525019a01dc60e88b70e99026615780991c4d0abe0488e2b011a365c0428cb1034a38b40ec87f50e8a44d467d82ab891e09460698d3e834b01340488e2b00ee0944713840b010a32c40468d9705763894011831d1c460abc1e28e31086e1fdc3fa8ffb22ae1d1443982ab1b9e131c0d2431d811a365c0478e1f019a0244715807704aa4e2215dc3bd055f03344cd42ab80ee01a489a804922c60aaa128c0cd076e266a026c0911c5638bc02685210639013671782bb1c4e0214658831d012238ac0668ce306b60244715840d011e387c12a82511c46387419f87f522ae1d140268e29065e0abc1e784931af2131c69f82bd02d1013603b806b0c1200846ef81ad16aa10f410d82bd088601321adce3307ae024471580cd04ae338c18e42bb86b638bc0488e2b081a0aec3a687f107510aee71782bb07a638a419c808f011a387c6cb825704a238cc70e86091ed2008489a8ddf19f64b8c0d694b4888704946bc43d3812238ac20683a90fea455c3a283d307af023c70f43d3812238ac12a82511c4638740428cb107a6026471243d3a2be307426384cb024246bc6bc43a9819a0244715807708690d6e0428cb0867f0334048939d1c550aee15d831d811a365a15dc0911c5638bc20687df019a0244715807721a103360488e2b00da0e2c0668e2d07320e4c712909d1c4d0aae67d82bf1c5103360488e2b00da03341558e3107360aea155c0cd07162df41558e3285770ea471242ab812238ac207807701e2023c04280df1b2e387c6588d3f0556095c0a79022819b0e2c0488e2b00ee389c0478085011a102c1c683951c3e32c46cb8e251c620aac3a280cd1c66095c18e40cd811e387c0488e2b081602346cb808519620aac3a190811c461f2c3a280cd1c5e0aec714832f07a217bc6b542bb811e387c0468d972102388c03b8ba717560aec70e8251063b400c0a7830f81be34fa066c08d1b2e054c06642bb8c120aec19f85a109b10aae89a80eb19f503360428cb1011a365c0478e1f012238ac2058077061e38a419980eb01be33ec69f812b05561d0c3a490810f0a124c711817b019a38ba155c2ab008e16146ef430f812238ac205832f010a32c40488e2b011a365c0478e1f00ee0c3c6ef80210e861d343e590810fe20f4471185ef1ad638bc2908f48861f16142f684bb113d0afe09081251af2028c8a042aba2b644d467d4279a8461322116c71d0d36496c500871484572c7458d86ee83ef1a1c38e9122839b3f045a08460830b26840c28d71007253820c2c1851236268441686d10d120b4c3928750830b0614a7041a9a61e2cf20c2c9a1105a0b4c36881851832246a0c2c91b03520724416821b1342072c310922b052626fc0fb818505b222c20c2c1a903ee0a4c4d0882d0436072c0e486d9045609ec64d81cd030a1cec8e887ad068a03e42218821045a2d245398045079218ac1ff84e31f3616ca115c2930352072463e822a839b06a40e4906f245506a60e691cd035225844164207828e07d490e41a9835207368e681cd009e246a0e6c9a100ca53820d4c1a923990436086845f23e9072e18a828e835320b44d08959039626844ac81a88397019416a810f291645140da89d71e124bea0d4c9a105aa244c91581a909da0acc55f41a985aa0acc5444195a86a4e4c83b418380b60dac20140d583a20a1c6fb40bb9e62464ca0440b18cf2343431380b10b120d8482286e100864d9c03582ab049102c631380bb01aa161411980b081ab1b8433e86790ce219ec3138aa31ded02ee33c86e1017631ac57f83d28177) (ReplayFast.packedGroup 6 0x123435181351a7e233406b81231b2d032e0528cfb013a203c3ae8879091a048c0654129815238bc081ce2d0916389a054c04519620fc471283ed1c5638b40528cfb0152389c17187d10fee123c0ec80cb824a34fa054c045196202a402e805f014a33ec71683f11c4a11ac01283ed1c560e6424483f3001635e404e83390196377c081887911921d841dc87d51c6215bc1a941039c4a38b47158399014a33ec0918d9702ce035c69f815502060ee4821864f1c3e47847194103814a33ec0918d971bbe38b4712846b091201347188591160215bca548a788197011465880a900be029467d8e2d07e212240058d79009a2e9c5d5823f109e032c0918d9702ce14dc58082588197011465880a900be0aba054c0a519f638b40228cb107e23894235802507da38ac1cc800b1af20274026802900c2048443c87610faa0d4c2b481d1014a011465883f1091238940268cfb001635e404e83ed1c5600a403081210206365c1f98ba7175644dc29b899f1c5a21e4012839908d61d843ea834f065a0d4c3ad80cb09ea0f246ef85711e3602a40804103814a33ec716800b1af2027443c875f029a2254715812902e20aaa057c3f11c4902a60aa81a48093003c14c8bc100c1002e0228cb1009a040c717842709b605b403a800b0242466408d8015001e005c0578061274e2d641f98201059a27ac13490852909002e0248e2b1c5a011465881031c5e109c26d83f11c4a0e640528cfb08d600940b6804d00ea02a469f809b10f21d6c3b087950faa123c713938f069e002c0b493df0262365c292949a82d317bc12782a9041a07fc70e40a9808a32c40818e2f230a04c46cb813709b605a4054842707e238940b6804d00ea01247158e2d00520fcc18793a7041a27144f58b80861f0e640528cfb08d600941938339069e389c15dc7d102c71fdc0ec4103809238ac0228cb11c5a147408182bb0262365c0a9808102fa1e1c3f8816310990aee081804519620abe71680a519f60fc4712848908d62342081c045196201247158e2d0a3a10340528cfb02420fc4712802508d60e6408184350fee1f4440882ae820701247158e2d0102365c06b848d1a7d01261eb80459c5a029467d8045003e040c6cb8079025601240048e2f057635e41f48e2508d60c3c69f92d70a36320a187c4db06390aee0818d97009238bc0528cfb0256002471682ab02e204a43af82ba82531e0c187410382060ce4794810304a210940228e2d014a33ec00481291af2035c69f8767091a38bc9c784db1d7a3d3a15fc76d1c5d069606b8d3e8207389c71680d7057d01260528cfb1c5a04ac004848b034900260528cfb0012026c69f809d02050026004804d27320122092c0d71b2d01267158e2708160ea4716804902c6029467d801f0249058e1c981631c4d01261d480091c5601f40528cfb003e013402487470ebe02e41d7838b26c90ebe0528cfb003e38ac7168e2900fa01243a687f10812127421a43a9893600241a28e2b014a33ec5d480f11b2e037c69f83a91c4e0ebc7148419029e26e220cce2b00fa146c2908e2f190635e40528cfb003e0f569b58048875f102c0a7807d003e0cbc0248ca513721d1c3a18523001a1f2c14a83d1092212542a987ba875300240788d9701be34fc0a78e2b014a33ec8c88e2f0a4226e2004ce2b014a33ec7128c1d0e8e400400483991c5a03c406f8d9707aa34fa004ce2b1c4a029467d801f008a002471683a91c4e0edc3b383fe801330743a3875f00fa11ac43c80090f7d0ea6205838d02490c76900938b02d109861e483e907da0c747128cb10e921e141d48d79275a09821d4c0a519f6126c219809d26ae2ecc5504261875205b426d82608753389c1adc1391c5d0aee0528cfb02460274716887905750c760528cfb07da44d4658430f809a1cc420e80a519f61dc439a830f1c3e455413490d2861f029467d809d029a1dc408084c7009a1cc41878e3300fe04fc0be8e2304de0c74716835b1c4e0ce41d78f691e5e1574573435b829a10643c5431d8a36107428f85111c5d0c3e13582771c3e04fc71142bb87d23892155c177014a126c07b41a5a75a389a09fc07f22f104e62458493061e38b209ac04d273204d407881351b2e0edc3b3830f1c5638a420480810a36029467d814f137232c464f81211f9e10e43c34135814a33ec71280251c5638b42358399026a34fc04d813f1b2e15040a7842b112a048c6bc816d0a8e1c7c09c413f832204fc3b383a8827f389471680a519f611ac1dc8e310d8252a4543413581ae38947158e2d0732029467d846b004a15042158171026a151c373871f028604e628c84c709b61dd471441358a82365c7128e2b1c5a0e640528cfb08d604d446483b91c621b04a5488d2826b029467d81231af246141d440d197f603442a0854702e21c7c4ae4103988e35e2052c103014a0aec075835b002e005418e8e271c4a38b45d38bab01c6365c09a8e2b0a82020409c83b91c6216c44c58e330b26503c42a8ddf0fee009c2b787d1104a0d4c25085d882730c7471382bb01d6038c2a0842b139d04d60818017063a3ca471340a5814e029400b831d1c4e0d6c71280eb1c5a2e9c5d5838b07320e7409a4103863a389c1ad80eb02060aec5d38bab01c6365c01580c909022fec33a868308b236f49d792690a824a6c372871f0856)))) (q (q (ReplayFast.packedGroup 6 0x34e2081ca19284252fc6a089ee82031b4403a8c0325da1a1c080901f0bca4ac49bb41018d0e19ac7988269189a0a9c83b8bd7038e5062054c5031e0e09dc7a24087831e1c8404380a902023c7c1bd82d302060c841858fa482070b4c39082c3150a1c841448fa50631021e6b887210dd218a431084650206448c33a867f0d063f940e88087221244fc09186750626099c7ea914f020a06a2043c6291ae2188408187210dd2119489181d10cea3f941698087031e24f419240878cea1c8402a805b28221fac09287170e2a2934286850b04ea021a092c7211f4a24dc9cb4105820a4e7a091c7eb0182504a082d0df09ba0ffa081c10300d6263c1bd8c3102060b4c0c9805502921c844a4410386f60b4c081869b054a3c12081c37b131e01d43908fa5203e1ba4081862108ca18a430b8d710bca4ac405481050e2a1a340c791510376061412c812312aa013c5038b5a824703d470b410584ea230c6b780ef1499040e4ec912282031c84a2e94350c522c5c8818f971e4609944c78730815335c4169872103a2017c3148b17151a3c8c34782c307b2263c254903f11fe0922052c72122ed02666e98ddb086101360048045a35622d2005c06b04d64cfa004c04d04a2002471680991c5601340058e29014a33ec712802506560e64235834f0eea1f4c26387ed008a0ee471894a90962146c1d34045801602644ce40098012011204cc0091b2e03c40048d97034a38b402683b30012365c24682be809b00246cb80d71c4e00246cb8d3f091e03c471640098012013408040098012013471585210102002c7148413014a33ec1c580a91c4e02647128025065610d43fb83b70fa245847164099815210f2026c009009a02640548ce91c4d02a609c800881330ecc1e08102801338bc054800b1c5200242088e27081238ac1d9809902e24af44474099814a05dc07b4009815238bc0048099020a38aa04cc3d3013238cc0548e2d00120e2c1c7839d1c4e2df47184009813238cc0928e23015238bc0bb80a5009a04a4004825b0246464a094ce2f015205dc052808100fe38ac70f876b024705c407b40099c5e0264719842f024a388c0a880a91c5a029467d804d2026400c3f387d10e8a1dfc0048cb1005204a40918d7902da01d41358e1f0606060428d8525008638ac3b783bb1c4e0b8c712412982a21f9c3bf90130fa221f409f82410a36387c7159331077604d4712400982a2029467d812b00122c8c09f817b0436387c1808a0e813304a4712809919623efc0044099825238940548e2f013204140a64099825238940928e2304c602a47168099029b0fdc71540998102149496987f1013104a60928e2302a2098c0528cfb025204dc65880792306400a09bc38b208904a60548e2d024a388c0528cfb08d60d14094808100f201fc7158cb11c3e3ef41fc8e31026a1f343eb93851c4e0ecc3b28ddf0b22122451c4135801638a419580a519f611ac012834e8253002c714815104c60cac0528cfb08d6009480987d1069d0496717804d024a27ac7194125825238bc0b9804d024a108479880a913ee002c7148e1d0bf2389470f81350ec6377c62c879d02fe1f7209ace1d04ba002c71485f91c5a3894718839d026a389c1d9899a826b4e142ca921482533efc092c009196202a47168e2b0a4a020471780a519f604140928e270252389415d82e2825302a47168e2b009a38bc0048cb113d638cc08280810a4a0494713800b1c520cbc0948e31077e0402094cc551ff6058a092c04d13d638cc0b9800b1c5210ac09280751e62093c1348e1d1c3e10ec3fd93510fde389431a8331075a2782082ce2d07160e641c98e2511b6389a054ce2f01520414080c00902010496005804d130605cc798906c820b38bc054804d020900260528cfb02560022080d045196102a61de84bf078202a41e28e25001638a471580810716389c71881011af205b421b87f70fea3fec8ab887322be373c26389b08203002c7148e2b0102029467d8025065e10440268ba9013a048c0048cb102021e3442a81251c3e38cc6ef826b13d64ed42b78e230f9a1dcc575872b0bde38740d1823104250406091814d013a0204012832f0fee1fd43fc8ffb0fa2003480a878510e60d4414a854f0202115434c856d02fa148c78b4125801638a4026878d10aa387c719826b212902a61db80a8815f525428740a988560e0402680a50152464400583ff151e04d455984c4815310ac29790ec801702a465880af1b2e029467d812b0012098400540a98152389c0b7800a815302bc6cb83ed1c5602a471281291af2053409b815906b60494026824f00ea05cc711826304b609547198e1f0c1208c4957821282b302940578d97025235e40a6835b024a0fb471580a91c4a01348818143059e04dc127807502e6388c131825b1c6605563048f14826f0e34205888282530d6c1f9800b174e2eac09481370dde14c46414129824a01341ad816d00ea136c8cc93df001e018408882f10a310496213800b06b605bc71340cb898e0f9a057c0f1001502a600580a519f60fc465883e9001204ac022c0f11b2d002e0228cb1015e032c090800b1af202a47178159014a33ec04e8045196238b42468d3f07da38ac44a8124819704a40228cb1015238bc0058d791c5a029467d83ed07e212247158e250732147423580cb0962) (ReplayFast.packedGroup 6 0x2a602580951f3a042404880a88097140c38f871902123c1c33a91ed1886137c92d80951f3a05940b0804b1de234c4066914d07da0fa41f58044819b140c38f871902123c1c33a91ed02d6058404a804b1de20bd41398f3f0242511425f8c43188e137c917867324b61bc428d84c71336062c0a486ed0c1e071c56885e30b8e38dc6cf8d37046205bc0b180cc8317140c783867509be0fb47ce404b812a511425f81610a061c7c38c81091e0e19d48f68c4302d6311c26f922f0ce6496c7ce86f1098e062c17a8f3f04e6085c4cd83e904920fb402542498cea199c7ce94450da22a4a025c51b0dda0b5c307821b038e2b442f185c71c6e367c69b816f103e1d1411881631646012c0118d18846315ac6694217812a511425f85031e0e19d426f867324b608c47ce418b8a06025438f87191e0e19d48f6816b09be3e74178909282df13fc1ba841b1dc10596281841d08462de20b0c09501d6511204ac0e3012904ce28184c128f5025608485030e3e02549128f450e3219d48f68161033602a6a4981c713b502560cd85030e3e02a404a816e815305940848f070cea47b4621813304e63c1c33a850309be48bc339925b0152042438f80ef01e214fc06c943d038e2b4422285e3009904ce78386750a0102a608485030e3e1b4405484e309be058433a871710ea0ae460140a98a061c7c0548f070e3219d433991ed03221c7c078853f233a0fa4178919b001e22bc9aa40a9885202a4324819b0316524a054c1090a061c7c81380a90cea19cc8f68c4702660a9c0b7853b07d211147c98c7a826702a433a91ed0a06409c33994ad0266541c10b823187d24d7210bc5030e3e05be078853e8213067410b85030e3e042438c90d91f49042628190d904623e74a2282170212140c38f94611f4a33ac91283210cea47b40b7806f04ea320422285eb16823d6a0b7c503042e51840b782378c0a1922118cf9d021209ac579416f9f3a140c38f823128ce3d1438c826b012e05ba118c2d31f3a511410b85030e3e0bbc7d282ed28ee025c1274217833a11047ce4109846e08c438f82d10a0643a44018a5d0212085c176824928ee40fc127c0ed205109261fa941c846f43a476f946484630b4438f8f0d23d9085e38f9467299e40fa109c48109121a0c22c8f6326c10836a49946e840f10ac80c41ff9abe162a0eccd811c9e36da0e5c237016240ca0ddc69521e906a671f8e02834b0ba48774195838a07044ab4193912e252c0bc891e831b13c48024185859a0934a6a805d040a006a0c0c97f225905fe1658fd082f71a5c27d8451093a1b149218fd310a21fa4761874102a20204405840f04c64e0424c417389663024482416f8cea33020b4c4dd1e01058e03c807b1b5104c639086890c6e51fca23869f02610566351934e829b1a2436982cb0e4e1d420a3c6891b0904f64a08b8e8277114c54841398f460d9c31284b5018a304ca7d8061a45a018491b88fa826b1a4ca548f7f18d210cc1e48f8482631554366861f205a3e4497a8f1325323d349de93e88253114c961412385aa017c103945c821f52a4a38410587563f0a080cdf1091e34e206cc9cb1212036499080d903a230cc153804f050e34a4a8c40d9850e50640e88955054e37b2050d0b32071021e9668ab8808b011406c8087098e100c080850d09b6050414381c728320a9c0508104820310140438045050e0364263810109c2051433a86e70e2e1c4c3a981c7054e5064082ce53197636846a1890f1af50406485840307ba101402280d9010e1b44090810f0212137403a824f020202a443a905b0dc6379c7d481c7050e50641538ded12aa0f0c5d14101850e1a7c1c481c7054e033ca0c8e531976350c6d08e5b1caa01e4011814f082e4092022c0d9010e0b54032805f162e2564a45904107ba042426d935300ea52840ea81ad035641dc13582690e361a7c1c485e52562071c1538e31008a2b4206cc08702ee0364336867508ae040c4cf81050252040416a8b17228a135c26e8f091762048a094c66d0da21c7489b818d0806135c81341058da2410489b813126d9040e0548b708203021c0e5810081b305dc04386d1131e041406c869b0d3e2d440e38ad1020604a4161813b02662f4c8f6810082531a6c0bb871f0e0204042708c17090d040e34d82a70d3e199c0328f21162e45142f292b10dfe48bc8b693f081b304144c7807502ee021c36880a901b21b8c373871d2546267c081806500be2c5c8a2917112222f340a384db0247071c0328a1315aa1b6c3e48a33066e0c2416c827b032a1c6a082d041026247d2081c1cb010e4a8c0bb8101933e04040818a1328321b6c3e4830913d2248c2798a308207267ca5481032a2d04065b192df12522aeca5481030d56217c42e88690f521f2485889190d26114486e82b120dd0366043898f00ea02a4368812102021bac167813b05aa04f4099887517a64104201840509ea085c3b680d905b2071c0829419078624ba082c1c70866267c0bb810517fe2d8c091865d13ca0c1494341238a563c945114105933e284c96f852b1e4a289206cc4330792267c0bb81c701b2284c96f852b1385036638a862b133e05dc4978bff0986170c5b186bd01b2041469481230aea1964092c65d1095048e8648708820b2d8c0e88287020a252c52a852a820b35d46f28def21b6)) (q (ReplayFast.packedGroup 6 0x57c7498e9901fa360200ec0430026007446c8e8c803b41149b28043001e004c01583d5003a3a0c60582191d32101c74f80f10a5e379c0a086fd224605b4376811f09b6100a203c38f13350f566878a5701e2035c74f8d5111b2123c746401d8086004c203801d07023a3200ec0430056343c9b28e83003a003c0089045198a0ca420f8db700f20f546c0816d023246642638e9308222a5c1e743d5a08a3314021801126ca3a0c0158d0f083e36dc03c801d013a109474f80df07aa3542212c46b1949107e0788e9f292e4ae2203c42b08423a3410c8e9887a3122c74f80df0657124c6a84219a6ca0fdc741415f880e01cc7418cc5084a10b4215841f1d263a8c74c832b00fa30743a187cb07a217bc6b98219057a39e40af928904da002221ec3a91b9510ee82280eb198a3d2c4c88d0e8073320401c44398a16406c38c40398e42199c366843700721d444e544378d36276a21ad50b053910c64db84f71385107689882a288333a8c2cc8e8a882f1084a8144138b9241c2207c55d189904a60948917104e2e120bac6a129262bd40ba408991fa022217fc62107b60bfc306440d82de19121ffc69d0bb64dca1fcc69d23890fde1c6899a87eb2f041048299058a0bcc10643f3898204ca1f5c2090c463f9c36b87070c210f5e6ee800887a7017c82d9102875f522412243a9a19a09321d3c01b25f64c7a1bdd28f03a90de63738f0886b71ce414741c38a9617240e14353961a2c3c3774351891200bc9fd434f82ce3d4a099c2a502650cc60d58d32865f147c46742a185422362168c1e500e6462a150c42b1316177c424421780d643520d2c5830bcd05fe88481a482671c941a789a908a2214c4ee86c5065e04cc7a1817f05a60b2c16888b32a16242433281c11396085c150425d893e266a0bfc72502fe09740ce8c3d209505fe1a789a90e4a214c4ee817f02661af433a8331187227021a7c17f0e4a45f20bfc7251e86214c0bf419b96ce25e20bfcaff19ba066c57e817f04fd0d0e7698eeb0b3a38e2198c481133d0cbe75c89d084bb0674392854283372bfc66e8324826704cc0cd8231816e22ca0cdc19b135104ce05a813283371c9435e867523a904ce16987250266063c19280f704d2023c623948d0511043e197810f038e4a6c12e819b021e0cbc0e382d117d5066e087832f038e08c494d849b0f4a2fac82c8fbf0dda4d34240413983361124934410f89422a041a1832f09420cc409c8619021d0d0e19784a10662098c09c8a75021e1864a5e4341a9522372198c847008a2982131d4a90af21a4c19892030d4e219442e881d1e0652a42508a891502098c53e4331865e15e424d871f008a111458c93a50c4a0d84a56853f080a109c4388a0880c3304c3d183670c4a03145fd8060865f12944e0413986820cbc09c846706610d061a08578827307e41a1832f09420d3c2758a6309d604e454c434f91a204e44744343838e126c19783410af22fec22b8bd90d161b4439380bd21323e841f4850509ca32049454341865e0cde75d81c6865f0cbc449849b1de630244cf4331894e266a197c49b133e030c24484a518ee0d9c1a1432d8b4e236492d432784d62af218ec6db10d61ec499c4319969e275a18ac10b1c9a42d4397862114921c1c307430f8d3a2912185c2d50b890bc627882ed816e0ba60e282a3191611d43d7416f8c7605bc0b042e39062071433042bf8aae3c720b7c72102dd012e391804a827f054409f42799f0609e215dd16d15f5075e03881d685730114a4142b189d22b82157c555190d0aae2fb8314852b18e41bc41cba22e1b8436e8ac71c7a42bc0e581d484cb181c9ef42638d2a1542130c0e91151097607a8a7e84b70efca8442158ac608520ebc073283900ee01d81d684a302dc22980fb148e3edc3db424f8e460892124d317208a2f3a11bc1910e3e2c62118d3b7178d089661f84c124aa150c1e188af243e003c7af4217893e17844cd420389de088c112812c82670a94099418b850e396a058c6dd016105ce4cf918d14d905be16882eb1aa904a640088170251059631b93272896080c1164163859a2f520b0c0650c0104c61a29110814b18dc34f80a50261022e3108f8101164102099c7251fc104263448edc82070d7c2229031096605cc65784571fae3fbc42240cd8aae31340d6894d2522431c82040a99a161adc6904095838a09f482e879080971c743928984808b140c38f804b288e04240e3804b241e190c281871f1e4e3dc402291ed02d60252022c13302120114025920f0a061c7c7938f710d3e19b406680a926be3c349f58a951f3a21d40b584e307da325a054c04b241e190c281871f1e4e3dc4054926f012b0d2404a40a98cda02a408485030e3e012c793920f1ee21a7c36882d7152a3e7443a83410e65033602580f5289902a6022804b0d3e3dc40818ef12196042428180a907da1fca054c04b0a06138c022869f1ee2040c7788109121652aa022c5030096483c321871f1e4e51340738f9d008a02a42714045809651340738f9d096a0424281871f288e4b8c099920f0c863dc436883ed07d203343368449069249bc1a083eb008a392406482d700220a348f240cd8096483c32185030e3e3c9c8f680a982d60d2204aca951f39012e025809509825112025c04b012a3e740b28503015201bc3248769046d) (q (ReplayFast.packedGroup 6 0x39e00081c681c30b3c3aa40bd8af228f41d0899a8167170c8db8a3a814b013c4d1403d935210dc0278001038e00f44cf868d0c42029422980b30d52217c4338801102e208c2378345272a2aba059c99f007a10dc05284530002071c310868d0d52217c43387a91002205c411846f08e20d1405b93950165029600081c7014a26d2059c69b086e00040e386210d3e19cc3338677143a163c2f581bf05b622ac85a856707f61bfc46340a58ce619d465c870b176900f634d8258806f16740044033996e00f410e8cba803b047435540019d8e04247638d71014a00cc23694a902a6000460a810f0d56217c3d4899b2a164b3c0c640019d8e000439085550d0219fc01b80bd1ae20294019846d021e054c89c94a90c4a1a8c453869305de04fc87d85eb068a2e8c05986a501c2217c465801c81c3067482c80e080c34eac4b640379d8e35c405e80a5006611b436680010c4a107c9e5815329521a8c59b836101d6039c1109098806702947638d7100021a2401987a3006e11ec03040339f820294763862500021a2405e86cd168e073c1b580332459054e0528ec71ae2000434480bd0e420b2c17592eb25e2099438a40a5814a3b1c6b8819f05d6000405e872102a651ca052cec7033202940ac418d9272063444d42638d9246f20c6c4ad031906667638557014a12640df8693206e10d201ccb410d9a2d1c0e69050800300040ce80011d8e189434f86730d4600e42c48ebb0bd500e639086cd00023b1c60182cb0c4a19cc1b380390332126c131854707d2337a0cccec70e421b346018039059606fc34f868d0ce612640bac6a5023b217c3d4843480731a7c76383610ce61a8c2f594e280033b1c34f849102b22d040ba80bd007229648a694930ce61264386861f092a047433a86a303324c448839059011e024420280410b0a16b4000419983323b1c24880bd00721a7c0ac8a59229a05d4a49870d011e03d413f41999d8e1a7c2488159017a00e452c8199229905d6763869f092202f40ac803914b245340cc84911d8e02f401c869f02b229648a6910900d21c2c386849516820474351827f01ba05d224cc5c3236e21fa01ccec709221a7c33b872105960bac41a8159168238ec01c44959ae23b1a248c10f0d1a124424a92db16a5124608794a90ce63b1c4cf8491178602d48704495817a3c62248c6751d8e2f2c4cf44878d9a5234790816d0cce1c5a23bc721292620fc4e444758e2e10bc38a44398d26235c5a9434191d2063453b4283a07e0a0c2848cea81db3e9438a40bd9d8e02f402286a301da1314344872128ca35c4312836124064304a54813d05df043c1778341157647ac08786930d4a217c3d484391176186c446443985264b3c4ea889123ee2262073c10f05de267c35180e7037e2f241a2834115763ddc4954341821e267c69140e7821e039c177c6cb0d8e27c49dd865a85cf3fc42f5869f163d03b639086890c4a546c45980ed0b86011405e8eff031a26a2076c045017a1a8c12c94a90c4a03b42ab8109189a155c0ff90c522d503b6344946518c2189402280bd133e03b48868f61128e3b646918a5306ee24aa076cc61037e039e96d899f068102f622b86890e421b34843846d08ea11dc498858517a62fec07680e7017a4c8c21c82ef182e459c38782e6887316145e9810908ae0114390843904fe4cbc950842488ef1a2439082cb05d643042c388f688eb115c344951b0b0e4a8a0ecc48b1acd03860ec80e1193911ce32391ac836b0b3479d8e85237206d2233d06f278d07f60fe8fba83930b3c4e2417f839205fa232c15104aa1d3a01bc03708ab1b34962444383fe43120a3c9190c362842058c0b1028d110683794a285f70bec553443b832e0b4c6ea8143158e38f2212c6251dcd0cd636685570d0a0cd46ab8460883f1a24a434413895e29b2208c42f0e2231ca204ce7f0b0a37fa00ec801003902ee28380ba880713ac3d9881501f613545ab43d59dd231ca1e8c3df183d0f3e2f0836126aa19cc35f4241897604ca110c0911f7e0b845e4421f8d761b94919417f8c3a15d20b5c16b02da48920afc2a30db21eb4409841282a74bf40bf41258daa049209fc71f0d121b349e78c150d0219cc2ac93a526163d5a08fc4c3026503f65f78bbe81730b3c90c403d996e087c1108dec803b11bc4684005a08a331400e806900da01dc048808f011a3a6472e815f007a02e407580d301fa36dc6a88e9f0a4a331408f812103b21e3c3b384c71d26102400287f51e9100168ab8745079e00149e1411f829e2c1c011909d1d0502e600e803d02be02346db808f1cba024403b9045198a3d2c687811f14ae2c8c3a387490ebe1e1409f8e7902a6354407b809b029e3f3c21d80b90a360c0423189510f4213120a9ccc51a1e2c8c3a487851d32037c74f85250482054c75188db0ece3a0c1cc8ee482bf3a3400e80911d32057c74f82198726266a0afc01d007a024474c840b011a36dc0478e5d00ee411466280df01d63544687814f09263a8c08f843b16460c0418187431cf21f9c43682571d4d047e72e8cc501fb086c1119061218a381200ec01d1d4603f41e88e8c81fb007475180430056411407e8e9f023e035c2468d50823f343c74f8cc51b6e054c28f89b881fb007475180430056343c9b28e83002600448228cc501e2295c1c087671e52) (ReplayFast.packedGroup 6 0xe2c33586670dd61b8c00581651876086c1408153207e03b40c485930b7a49dc41d826d0c9600640d18bd11f4a1c5c2868c2102da0f9c5af8c49217a1f8493d41538142059414081230d0e19b40a981e524ee108c3208429085e533426f85cb18cd054e05081650502048c61d866b0cce1b8c34385bd17762b440a9859d062611d422594d718da1c444e181d71705002e05280a102460e2c344866b0cce1a1c33692b10b2616f493b800b08461904214842f299a137c2e58c45186e314c93d87d90f9e05d46ee8b9882eb1a24343868b276a30b41de8c5b038a4912005c1230d0e1a2495892770cce19ac2de80a50142002c140868b150e19bc37586e3207e192c83f826d1f4a536c38b850d136a285c128945d0419029605081990cd61ba405240a1811e048c33586e901423aec0e380a59b660a32050c689009e2abc0508345014a0874345803513321a240278ab70d52217c400899f02ea3e7a10ec3c701ea52a46054175816a1a2c01a89990d12013c55b86a910ce208c4cf86eb0cda10cc7be852d09ea05d427d817709be23ac1f68148814302943458689009e2adc01a89990d52217c400821d133e0282052c68b0d12029210ec68b133e3dd453641238cd61ba40918db3033e2942103c687142e08345238aa8833f1a243438ecc8323013c55741238246043ca5483b718bd048e0cf81911d76048a0c8c6890cce1a1c1bf82070321048e0cf808f00160a04333866f0dd61b8c343868b00ea06240768a8702463e9467594db0a1a285c4da8251090e083634388f282471a24343868b150e03b4005828100ea267c56a866b0cce19bc375864b15b216e47e6826d22d2285c1498feb19c202d4479868715b21a2c4cf868915aa1b6c3dc812283532d0c5af8bbb0636097c16f40ed8d12199c371868711864ac4076815280171a2433586670d0e442489f828902ca002c958419f811e066658590a50d1219ac33386e30d0e01d4134826b00161c540c8d2b102a504f6038806d00e619ac374876b0279063633586e92675060e33683e309bd05d63448687067d05ce344868718e9059634486871c81054e343864515b631b209fcac50c5a2b2a09ec7310c1904a627c81288263187494640b98da602e4147410d8da602e2085c1a91c0d041e1b6888880c30b54159405b8c46059201ac03501cd016616686551ab100d601a8058807305cc4714035806a00e4083805b14060184450405b806a016c083810b02b206fc14994bb21fd042e0ac81bf0261041e35180350d9a155c01e861f0d12267c0858969020e07fc2c49209068a4bec3498685089e4f6c2d686a910be200423789a8820f170c2ab80390002043460a85850c0206fc34986a710be1ea4344803d1682041a086c6a31441042e02d820901e608242ab91b70aae30540df80350d1200f42e185851dfe2d04355885f0f52041e14e813d05220cd2079c61f0aae1a8c0ac85eb0885016e01e805901ce18dc8168bbf00b64c92045c6a3053a1ec42d6912880b7187c2ee856080b300d401c899f03f2493202ac297285500e601a803900a60b3c07380010d460364143868900aa3fc428a854922460164085810700b60c5410782bd218a358202dc61f03060dac6b2805b148252841ed934523f10166073854900021a8c06c8055059e01641bc8d6480b3000435180d901ce187c2ab8877182a0b9a02ac61f0aae1a24167916b03fe2fc486283151ecd014e16780e700021a8c311820b0412512c029824b0bca4ad49bb89d722e200b418a83a680a70b3c029805907ea042c083820c8073000401a804f027e00e4073803d0c420f84a29810d24da2adc3548867104603cc27a850b00aa022c306867f0d0219aca28805b06c63fb2045c50b0a1a18fc03a4055809e2adc1f08621133e1a8c02a808b08020d1421984470a4e266c2e38f7714d903ce1f08621007a2ed4a16876908ba18fc43a94930dce015404584011fd2111c079413f80721a8c07385570c3e01941f0945319be4d3a01cc03900ca0472098ca6b134a04c435340398d46000406c8039006a3bfa098c85f0f52532c16d4039a95226a435589b510be20048a380e7068a1ddc01e86890aae00e205ec4ad082500d60008035017a04c438f80e70616194c3668de90d4608dc2f1937682631c7c07380010ca61b346f486a3046e171a05ec0bd01c301144da40bd81ce011401e80bd135252a408e86890aae00e43498045027e1ddc2bc8130817b1b240738035017a0294274803501ce02f405282cf16d2185c070866f0cd62e842b38191016a0d540a48055292502f6344861f01c102ce49c91c7113500d60fc804502ea039c38f86cd180600040a982d70332063401e9449008a1a4c01a871709ea14241a489b50af21aa442f88171002229c2ab8621254e0f241fe8345228e02cc05e403581ce1c7c3668c030002054c16b803d289200d417982b700ea0d248a68711219d06668b282b71031063600081530e3e1b3460182d7008a00f49e783611d7a498c7fc415382a607e402281758bfe0ad20a9c00101ce194c0ac81bf02121ec443493d513a1042683782a302de4efa01ec109135200f438f869f0d361a34333843702a6063485a84a102ea06fc9a74175a95205d20c6c4371352128401e8045135210dc453823123f9054e21b811d809e272a084c69b13b6))))) (q (q (q (ReplayFast.packedGroup 6 0xac05280f501de050c5cb8af901062dea052c6e900161bac12686890dc630045c6835315de03c45b7808382924cd2038c6890d0e02940418071024600e43448687076e30ec0a5d2772561020e052803900161b8c33387130cda318c5f38b3b0a7e316c6278c3504ae106c0ae80831266137c3b3838b1f5502960a980a502460ef407a80390016303c5968c0717fa302c5f98bd704ae0574041839082471b8c343868b098a03c42a240a58d121a1c0a98071878a17b201cc071014a037407a814b00720ee459a812302a7066459d412380e203d406e814b014a00e41dc8b3f166900e601c814b00e203d406e8c5f16861234633403980e2048c34481d101d2002c0778ddd00721a1c3458a87211a083405b8b0503da2c220a5c07101d203bc0c180a4824701c407a818d014a00e434486870d16052c091815307720eb45ce8c2f08d64cf20a9c123014a01c437180ef01ba2c948268a688247052c01c818d016a0294038800b0d121bac34386e9172e317c1e183b9186a25541268245010a03bc06e827116f62cec0a7849318b627ac09185a91f95052e01c800b0d121bac34386e90b8606440eb8b970296054c4aa41d783220634052803900e207741dd80dd164a075c613848f166507760c885c3014a01c41e386e324ca29a406e8b24832306340528039075a06440ef8a8b03b9077e343868b08d62a1a0eec00b175e07b45ee41d78d121a1c345846b0ade29e20c8c6890d0e06445cb418d80e206340a14191985615bc564414b976e317c33586670d0e30d42de814a828703d40a1418d814a01c40c683c301de03a40b28a6916050636038800b0dd61b8c37480e916062c240f7822a814b002c37586e92666197c822807101d203d4052899b00721bac343868b029206340c881d716ca2b945cb812b2295075e01c86890d0e25520c8c00b16062c241118006831b266c343868b1276227424f8b14814b03bc038403980e203bc01c80a5016a06340c1c04100e2037407a800b0dd61b8c3438182831b266c2eb899b094e01c400586890d0e03d45f38c5f0bd24ccc2d48b9703d22eda052c0710d121bac37186870dd202944cd80f501d22c54256818d0bda08aa0c6c6890d16174453b40a580e203a4052803900161bac371868701ba01040c1c9eb06424f32052c0f500e100e60388183007203d434580350d121a1c0748b15032202920a1c0e9162900e601c86eb016a0524822807101ea00e437580b50286060c0c686890d160ecc0278c47156e2cec59a81998926316a01cc18300e200e4074819907860f040eb807101d21a2c01a862b00161a2437586e30d0e07e406e8ab711d64f348d286f883af1a2437586e30d0e1a2c3748b150456174c052419980e203d40c1818c83234d64538418d831a2ddc3458efc831b1a246278b7f032100e60c1868b006a01c4344899b017a066407a8c5b189e00e45bf8c2b14da2b7c8cf8b15016e23d201cc68b017a1a246278b7f073629b41a58038830701c437180f50a8501c6038818d033e06a41db8c0b00162f5c344866b0cce1a1c95881830b7906a60cf8c0b00162f5c6008a6903da0f5c5c6419f877e2fcc1e28c0107722fd41e18bfd0dd61b8c34586e901422dbc2928a6d08d60d4c069848f16590636038818d181606640cf8b7d17e9067e5fe899b033e0e345f9419f8d121a2c374802f06de0ccc4144199812249ca0c6c0710d0e266c345819917ea0e5c0c6419980e21a1c4cd868b03122fcc1ce818d898a30020c4c6890d162162038c6890d1601c45fe8189133606341cd839517e621645fa418d83121a24343951e831301c4371818918160f1405085468313002c5eb86890d0e06241de8bf303da00246ee8b8d0ade52a4564418980162f5c03886e30a8e14fc046834f04ea05d60f6800880e31a2433586670d0e05d41e183b3181601c40ba83c31816002c5eb81839bba07bc5c641758d121a1c76841738d0e1a24955416d8732266a0b2c6e311d9054e136824482971664568400b82a6002c0ee800b0cd6199c0a581652596004c79a414b82da002c34486670d0e3d542f48c3b208a1d940a5876b08464cc48529109050614f20b6c00b13361a24343816d0bd2171c0479367008630bc009838518760e3c3488c5e82db0594005866b0cce16e493b808f0086004c0ef416580164cda0a9c00b0d121a1c527414b93361a2434586e918ae0e346178adf1e6600bc48e400b833e002a09ecc8903e1048e59d8b7b189e2edc60d8c35162a020412f840b270103b6343868b04b1029655b92448017002c13386870d121bac37480d90bea018a005ca5104d6199c335800b0d121a1c2f283b90b81028606b83b9078a2cb45fa848f1801002e047800a80e316f4958400b8cd61ba40058db3051201c433586e9001636cc05280a102461a24333866f0d0e4ac498e85bd2a4241fc136840f0d0e1a2c5438a6501da517410680b7040d03b675d817280e3002c05280a1024619ac33380ed00e2063409e8c670306533423b817281db059461d866b0dd236cc333866f207e03b4a90814b0b7a41fc1368b9d17a2054c0ba8c21055a2d7c0b68c4718ce124c5a14175861a302a0a9c6890d0e0714505414b8d0e2b440f2853d1776167463640ed82960c0433386e30de23e9498e8717184207940b681710351002e05280a10246) (ReplayFast.packedGroup 6 0xc425b935b010201040748852810300c425b90bb0cea4d6c391857d14cd0106018835f255a0102038c2f7164226144ba84f71c6d010601884b7026642ec22c8675089e4d6c9c68bad06be01048bf86bd25761b9c038821329ea054a038c0b51266143c4da82f70d9239dc4c489752a161992020c03101d24d6a018c071262e4f8c4da93e5016a00c430b86250c52188402088df0d921b6c3d88955054501064da86c9021d00c69f280b500e200c4020808110561a4ca54911e810301c402093e5006202d4040804127c604d44da404182ae03449f1931700e2237c1af93e5018a028447d83c90972120422780b5136a255402091df099d0106005835f262e4f9406280a111f612e424086830cf619d403893e309ea172c390920d0e2e4c2c31e80411f49055e1af931727ca031405088fb079200c425c84810cfe113c05a807127c626d4a7f8bc3037e23cc15187a7102a100c77a8a0281a3002c050835f0972120433f867b27ca0314038931700624f8c16b86ef0e520344a7f8bc3218a453421887050311034606c80a1806201c49f280b506ae0d7c2ad89db0103013c34989731376129481e4071a62e0d7c2598b930e060574040855b00e102061af9031089e2e4c05a8031088a12cc98b8aad0a364f8c4da846307165334381807105ee028415385931dde39cc7378e7502c212c440688110fae1e0c4398e7101a2038c6a381571b56285c2468081148e05f20b0c1f9139500c698b93e306be05840c184b3172601c4818940d29f2116c0184183a7c626d436481830c2e1894310818b021f013c087843883174f8c0b085cb11be134c0c186ed0c2e26d4364835f09724f9406284811826113c3f48fb910363c0c26880f925fe0b643d589de83074f8c0b089b50d920d7c0c188df0b96062c25c93e5018a0d5c24094f9089e23ec1e484cf103625943f4418ba7c6062c165835f0972084ca7b418b80164f8c0b081830b96143c0c4872916e5062615394190315060e005835f02c24f8c02781832182071c0c48777295222140df885f0f525304151418991ae2a6c45689bb130e05e4a1c418382c2266402793e3136a1b240c4810f29521a9443094f711ae4f941ab94f916c61ef20b0c9db0002013c073818302c2272a0c1c9db01ce060c0c4c6e700aa0d5a0c1c9db01ce12e4310835f090219d4341944920b23ffc9a282f30e2a1c5c3048b11059105966ca8d690996363a0aecc1326c1054e25c8c1306be52cc96c94fc8107019c6ee80090eca02fc01a811d1336057407880df01d6266435288650fc605940a9843301061d8c1d1832b1d45059635288650fc60d142c283a5074235446db8e5d1a1e102c0a7808104a64e020a9c15302390576033811d1d3e16143b18153a08a510a05fc11d06ce18944218067823a054c05f815d023a054c03294a91336019c4cf828f017a039c50a92db1a4503fe55d87da80cf002c0e382d301ce1894a548f2b1baa065ca74867b0ce219e433e89b51dee0d145b080ff02ca0fc452e8f9900ce31fc8c88a5f29a23b54a0f85c082bb05744da811d0eee0d142ab8bc32952266c0b289a882e700d483c89aa82cb12b439f94e682bb04742ab8bc3006a2664a5486a7023a155c5e1803502a60aac65c862b295205740b2894314da3f145444165806a52e417c89aa82bb217c400811d0aae2f0c01a916b189a0f840a98065055608440dc815d089e3c4c3bb8345133612b4237899f128600d417b885f0f521a8c14382a72a164b3c47c94f082bb002c65c86cf0b4222920a9c11d02a64dc4a828a7a82a7266c4d484ad23d622ca0a5c9b5006a451c536910b1355050e27e896682470d2c4cd4103a9524f9c7d787e481db002c9af403d807a3d62052c1790ef902862f286fa80e3040c5c940558aca0054107829700aa313492040398aca00540088d2f110e0b5a015c55d052a45645a68f2c801701c4077800b09361b8c015854701da002a015c1230056002c01c86890d0e0f0c1d99277256230ec2478b4280e300ac01c86890d0e01c41e183b324ee0292038c6e30dd201c4015800b09361a2437586870d1606a45f98165079602840718c0b06a646ec23594b0824700ac005849b0dc6048c1e180dd01ae151c0cf4123807200ac005849b0d1219ac333868701ba035c60581a925621cdc0b240718056002c24d80390d121b8c343868b077e0eb493b92b11816499412c402b80563efc3448687266e293c4cd800b0dd230bc1c78c3b208a2402015c99b00161a24343802b03124cdc5278c2f0732315a015c0391336002c3448687266e49dc2e38c3b0726315a005c6890d0e002c2f6800b00560f1406e8c00801700ac00580df17ce317c038802b01be317c01c86890cd6199c3438ddd203900ae34486870056048c0a18a4f18bd050e99b8123807200ac00586890cd6199c37586870dd2048c1dc85e50b8237745cb826d038207141228952824700ac3438c5f0d124ac401c800b17ce317c33586670b723774038c1ef172d00ae038802b007249dc344868701ea02969588c0a810702442978ae280e30f1499b402b80561ba41db913b23221d9c29783fc805700ac371807101ea03bc59d8c5b0a861dbc2498b34805700e401580710d121a1c04183c10766052c62f408382e600ae038809107861d8c00586890dd61ba48228043049a)) (q (ReplayFast.packedGroup 6 0xf744da40f38a0a26d2073c1151369036622f89b4812700c404940cd82ee0cba05ec49d017902ee36680ba818f003c0fb40c189da05ea05ec4ed120d028e05b8bda812f12d4a4b4067812e028c033874a81471654696409783b21d2c2468eda80cf32d424685971db100de5fb8037182101764a5891f19b6225a029cdaf0d6e3722027c3c7073e266a024c2cd00aa01741f8801b201e028c024403582f204b2000c001237500ae00089da803b04fc561400b88ae26d2000c11d00ce019400580bd009e27340058001003a013c4b992b7138e1734334400b801600742ab8499110a217c3d48159037e0004837950b259e2462000c0670056014c04b8067005600d400086a3293a036204bc1350057019c005802b023a4f3c060820b012e250c30f82cf06c211145698a41218e06e2060c00b0056047435180670aae187c0c683d106c20bfc1fd8729069a03040e4402b823a019c167801d00161a8c30f8557041600ac07985eb127e45340ff82771491019e00581610aae019c31180c7279e46dc0188361037e170c0b78035171e26d4066888510be1ea48378a0301fe04ec4f940cd8016058406393cf00ce00c401a8361171e155c0b791b70b8606fca068233110a453442f862b0f5241bc23382a30f2e265405b88b8818f007435185eb0016058415f916b037e266c2eb8067110a217c3d48108817b031c01a40b380fe1192058d0450eca10f2033c01d009e02c403385cd138d019e05981c1017a02c40e8801d009e1a8c2f280d911d2019c53b8341173e3aec31793f8816702cc05ec0b10062019e0e88066816352a400e80bd0382002c2ab86a3110a22cc42f87a901620a8c05fc0b7135102f60058557003a1a8c0ac895b113602c40df93d5008a479a058c0310bd63c72045c95b04fa28aa041c27d1319007600e811c80573f046eb401d8d46480c4cd80bf0bae02c405e8083003a002c50e83450162480c4cd85d7017e02f4355885d1e06217c400861f01ce00ac315808b019a052a045c00b240602c44cd85d7017e02f4355885f0f52187c07381bf0115007605892031336175c05f80bd0d56217c3d4800b0c3e039c0df801d011705bc21a401d8016187c0739203017e1b3c066801d018243140e7914d0b4a06a200ec00b0c3e039c2dd92030016187c07380cd168202c44cd85d7037e0b840348119133602fc05e801d05963d9c148808a81630484058800b0c3e039c2dd800b0c3e039c90180bf0242051c8a685a50c3e157436780cd03062d040e681a9053601020a3c19d0e4e002c50e8147016224941f480f50a8d051e4cd85d70009048690180bf1336002c30f85d7028e12b40b988650f26217c3d480e7037e157409081f3208a2cc400588570869048630f8120828f480c4cd85d70d46020e1538082824336cc528400b818e002a081cf7511a1039e9e980668017047407380650016543a073c00b01ce52a4442885f133e040c96d87da82071ea4362810281ff22fc9d589f4817701b436982fa80170cdc05d8203023a18940e380670e4e0b4c130800a8177031c07380bb04064b942a680ff10be1ea43ed81038cba1b1c967896281ff52a4a8640bb838e080c05d94a920f2217c3d486c5023a053409091b5028e253c081920b01fe02dc44d41218176080ca54907910be1ea408e8121136a0664278820724ea4f8449c42078382253c15193e113e5048636c94a920f2217c3d484e904c604820a6c14d0239080e08e80b1038d048645e810311a102ee090811d033226d406380e704064e9490184450792251405d4203823a019431294a920f2217c3d481c700ce060c00581bf2a16419a05dd4a920f2217c40b80bb05623b520ccc11d0da218940e38199116504d605f8034820741bc0df8102818f00c405f4097859e3c2443b4093a86a18a416686d328ba08140638093220604d404b83d281270d6404941f989be26d20e5d167136905ae6e68ee2828b05ac169818f00be1b7c36786d324462b1c0a2416b85a6063c0b586dd031e1b4436982d30642017c18b416b8472072c0a2412d82d608a4096416b8db2089c8f987790ef63e543e382a304060c2206dcef1136902eea54879681270da406d400f8982003c391926510a5011605b8938801f3e3c429869b0e46003c1dc80ef15620cb400988af0a8d003e42980ef10a63e3c0229255078622bc074809113364114007801303f205ac0a081330126011434d8723178a4dbc03a80bb0dda0b5ca24922c81773e3c2e180450d361b343918bc5010201d431094ad1fc602ea0b5c0450d3605ac15c938b023107e609089b302d6046209bc88b04fa231205dc8e92a163d444784093812613044298f8f0e4603bc3b185468127130405d8137012e024c92a413781760c9c2608133051902ee34d8137048607e405d84c11ed502ee0228509017507e639184c1159d04de26081371336214c0778a668017002c21d41f1801611520efc00b18f1077600583ae83af002c57641b980160c520d8c00b061506a60058b46833f002c8724199801637520cbc00b28d106460059464831b002c85a418b8016448a0c4c00b21cd060e0058f2a82fb002c2d0415d80164aca0abc00b1e41054e0058992826b002c29c40038016000a087c00b1ef50346005823e818b002c0d840a180163cda040c00b0ddd010600586848063) (q (ReplayFast.packedGroup 6 0x9e015800101be4aec261800d004a45b400486bf0cee3a644298287242e08bc8528e9b058e42dc2cb89751ce5009601580df001a3a6495d8dff03de07ac01d8e56801b00ac00080df0bc200946ff800d050e247c72b81c514850036015802501be4aec0068e4303ce00240008dff03d2324472b400d8002086c0128dff01be35fc0d3809f001207a472b83bf0772294404e8e7f1d0e09a401383291ce600343cc90bc813f00ac06f84c31d2a4aec0f1820d03ca00646a580730712501a01fc1c500390096000802b01be17848b889d7007e006c0d68e43034607441d3821b0986214c6bf83bf077239fc7438329013a00940068799217a0bdc73940258056037c2618e95004a342c069848f1a95027604f809d1a96034c685403f807e037e0c48227042608840e38211070e3a1c00480df01d6411407881931a96342c6618eed1b62395c04d801f029e094c118818d045508c610980df1a9603c46d880eb1a1641146618189005a068c0e7821b165108ae0c19008838f00ac0c482130976227c4eb81d11cfe0e0410d8e870652037c075904501e200b46a58d0b198636c40ea809b004a2c8c0d181c6844337740c4c1891cae064e0008221050d062601580010326087c6ff81ef03d208ac74c8009011616bc0c4422b8056064c10f8dff04f607a400481e72021064e6ff82210056000410984c1097603ac82280f11b62064c114d39f029200bc56f92490dda2472110c221208a330a110c21b0426037c07580f11a96342c5948db0842700ac00082130d3a362435e86e50dce41140588c990056084c6c4869d0d7a1b9437380b11bfe36f474a814b129502c605881d08427084c62e8009045208846ff422984260e1c113c06d05c10886110808f03d2395a110c2131a22010a10ac42d0c99084e743904500563a540bd840710a639fc661936500023a6473f8aff1cae01ac76485e71d3610242c2822303d200240f3825b14de259c49a895e832b0b3436994ae831f00640a2d2fb040a506a099c4bb0055047e00081d1032a259c1438b8881b300040e8819512ce0a1c6f940bfa46241d48bd403d9662000601582a5000100ee8ba8008800300ac1f989c1007a02fc015811f000200ec099849b185211443ff880913ba274434b84fb01b102fe10989a8807b084c05f8220800300ac0a28213272225c483585c300020fcc4cf8a6d11ca2abc09182ec800300ac0008971031e00f20c8c12305d1063e20e8103838a272a01ec02b0426146c4cf800120d6170c4b8803b151229dc1e6818e800300ac83585c312e24e441098001133e051401e86c5020629dc0bf818f922a24e46f58a80820700ac36282130002267c099849b016e114447481c502fe048c44d80bd0206411c315880711e21ec48968440807b00ec0a28213278900ee10a802b0322084c3d0818f127200f44d68a3d044e18940e08dfd0076210a113c02b28b200f60158213031e00f44f986cb032224e43d085c3001e267c4b8817f14ed063e109803d2a16088405b818f22620a7a110c1451165063e0158145031e003c472418f8056003c109803d140629b44cf8133093602dc7f987af100a11442384145831e051210ec04d15690516015872505a605141929109063e09a489f8c30828b00ac392814502ad085608f802a8427090401540038056000c897421180561a742ed86bb293e4772106c1e503c601bc4be420b9aa63a942468ea0840f0024a1f90f7091a5052101c9bd09f6274a0fece4721ee07f20fbc4f7093a3b5475241f3a3f626320f0c645042a4dea0ecc5c91311050e1438df70286386a03ac87500ea091c57841cd8ce605ae33b80a082cb00ac42981331b7625ac0a58e88819b0594066816b1c2a132c6bb41ab830232120c4c14d1d0d06060378fa682c745bc049412d823a1002090c11d0c4204d4096867f0b6903864cf84e901c104261e485ab0239039e08e917281b3053424b407595e211d47354057a90a06aca6a4051859a09340c2805701ce036403a8121025901261048623059a058c34082990c2606041628189009201a4028929502124bea0c4c2970d060dec64741818412058c340943d1ada188c309895110f6060402490a510ad058e104862302c62d645c8806b0f3e09dc42b861100930f7c0244187823a0ff2097c015052e3dcc0d69169252904a675b834312e9024e0498542818f449c235831c81272f140a3407d89ce1274094405f806218a404982d500ca017c0ea837d025e061c574405f818e0624392862900be0b5414b820507524bbc8b4879e80f701f403d8d0282c305840e3c72b0e8500060e381cd07e600020e6c0b5039a3e2c25f9044839b3e6422290451f15071e05a8aa51f7e4a6a001c1cd06ba0d942e181c70d3a170ca4f8003070225bc15740038b860e043b392c9293e01cc89f941f0005073623e847903c1071e34e90eb23e2155467282790dbe1b9496880408373002c24141a993a217244e5419d82e627420ccc4fb029614a209ac11d026906361b9899a83070dd44cd417b872e266a0b9c5cf133505be2ea899a82c30d1c4cd4159873a266a0a6c3771335052e251899a828f131c28c413f898e118208dc4c7023504ee27089b4826b138c4da412d89ca26d2090c3d9136904761f089b48227044c4da411989ba26d208ac4d7136904261f289b481ff) (ReplayFast.packedGroup 6 0xab400181b900ba145c02981cb022e03a497d806704d2098415381e5004a1b9c0a282f51add019e00c8011002a01a400181b900ba014c0368091011a0ab428b81cb022e4bec074800b09020d9c00a80110bce2d2c050405d81d20aaa029c003018606e201ccb21057a019c71b403385563f440b281f280070214048842500da024404682ad00d22bc436480190702021400883370006185c37286ed0c520fbc0198483029219d4853819303a2037401c92ff05b2014c02e8c9480a7074444b80cd11c900e6036806915e2014c7e8809280670cdc00186e508fa00cc07481cd032500ce00186e501d20982001c03301d200cc036801901220cdc042840101960234156806915e20e0404784830cea40ac01c828d0dce0ea402a80030366055486b827f01ba01c2001c03904fe0cdc042808d00d2004400c848300da024420080cb051a1b9c04783a9055a19d400a872f15e20e040358b81172a23846ee92b7000601d201cc069010a02340088019090640ac048840102d200cc03680cb055a2bc41c080bb04b202042f3803901ba0ac489082a71996024e0498b208067004400a806d00320244042840101961cbc04682ad00d20e04047806b055605ac01984830cea40ac0c986e7075201540be8b81172a16a405887ea82fb006403683810366055491c416b8556004400a872f00da01a4578806b04d219345ca88870366033c0384033866e11f41558011002a01b400c8091010a1004065872f017601ac01992fb041e0b040be8b9480670cdc23e8091002200540368019010a1004065872f006605ac0c9403385563f4404880850176023c37382430752043c06292b700660ae46fc43378122021424084890cea03a4657819285830054008872f041e183a012c01900224bec00a872f041e009416040a988920ab2049c2cb0126051c0548ccf02960b9a19ac01500222d2c120806d00d201ac00c816907024b2c2db826d13c50cbe025849d05690cb603693a28657003c129823f00320054029813f25cd0ca63fe85fd157107ce11882e71641076615a8123057d000e0b780031395000600081f28107000404141438002076203ac0010285014e00080748057014c015432780021bca024c0010091017e02f802a80bb000402e4129800204a205dc0010175003e007802a826f000409b408b8002022a01cc001007101c60008070864b00044b54321800211ca086c10d005502e605c802a836b00040da431f87fe00aa092c12500550c761fc802a843f087c015431b879e00aa150c2a100550c5e00083ea861f0c3c0154315a6e600aa127c24f00550896112802a80b700ac000805a8097012c0154313a5c200aa188c0010f3d0c3690c802a8617000464643099b7a00aa180c0011a5108b6000822d0055035600080d485ff000451642fd80022c2a17dc95900550be600090a485ef000494242f58002472a179cd8900550bbe00094ee8113000404442ed80020ed2175c00112410ba60008ee885cf00044c242e58002460216fc0011d090b6e5d6802a85af509c01542d58002259a169c58d00550b2e0008fd8859317ec01542bf8002262215ec00112e90ae600088f8856f000452842b5800252e2159c001242d0ac6981802a855f472401542ada4aa00aa155c85300550a9e0008950854b299c015429b8002260214cc0010ead0a56541802a851b4b44015428980021aca143d2ad00550a0e7ee802a85034894015427f9f1e00aa13cc001188509de5f1802a84eb3e6c0154271909200aa135c6c1005509a63cd802a84cb130c0154263898200aa130cf430055096e35c802a84b31ad401542538e3a00aa128c7230055092e358802a848f1abc01542438d5a00aa120c69d005508fe34d802a846f000450d423380022312118c00105ed068600081a0845f0004513422b80020a32113c00105e9088600082fc842b00045174213800228aa0f8c5db005507be2ef802a83d700044c641d780020a1a0e4c5e10055071e35b802a834f1afc01541938d7a00aa0c4c0011445061e0008a3482f700044f3415d800227f2054c4fd09ee2afa003c02b001a05ec69280a9000e346c06e848f19ad01ee2c2889e802700ac57e806b005e0c440f285db2491001e0bd8d25000e2bf4036909c800f00ac006817b1a4a02a468a84071a3616bc67e80131a06094c822800700f61ac4589818701de010c06e8ced00d601b466b814f0312075c19e833b0672347c0ae8d270b4e19242f3821518e207c43bb415d96262d1420a874305ca008410d815d19e90626015817b1a4a02a468a804300da101c1c08d1a830f00ac0098d0302f634940548d15080e346c2d78cfd005a07a467a40138056000468a817b1a4a02a42038d1b2086004c585838082f706240068d1b02f6061a0c4c18926c634520c4c00d02b2061e07a8d2081cf517c01540df8056170c25e816e813f07241ad409d80020f5201dc62101cd009e3108186804b1bb45ca400d801a37fc0e2802b01be00942f089ca804b3a64000800d1bfe07bc0f58e5721360022006c02b01be4aec01580df22860034623802b01be009474c85e11a96275c2618e95004e3a5c4c59406804f12346a540258056000406f85c3106645b400481ed1cae485c8528b0b1d36145c2cb82031d2d003601580df2576003474c802522da002401381ed1cad)))) (q (q (ReplayFast.packedGroup 6 0x39c403dc1c5057e0724822401d80a60aac03d80871bf2071400e9044810f0af431689d480f7123c6a9407785f20bf48a7406384da0aec12082f303261b94373806300ad01d62928dad08d6339a038c24104d207bc0c98251000901a610c8407001a3efc729404b855607940c0820d1a9d00168228047055601a403880050432012c79e800c80e31d9c2f8404b880e122c740400580d2011c73e816d02b2003400288af0022012a034c04726ca000c025d4970125011e023804b0482064c37386e504d207bc1798e59208a02c4700824d00bb0714180404b808e09a40f7824103260bf40478765208a0c2a023c2ab00963a749848181005608ac750805d1c8a011c0c380711d2201a42fc8ad6808f0aac0258e9d26120604115802b1d420174722804700e23a4403a85f913a900760e4801c80bb39640f3800900ba4f440f6802d035a3a7c0e481d480eb2efc03481e727a200b48d0407185564c2421381ab253d01a630886150dca19cc0c940478556012c74e930900563a840348e6b0426011c3168e9f042a2bf4013406985564c240c0822b1cd62d7420b8b2f024226bc14c89dc80970aac025820280bb0b849e8404b8556012c322805d00d23a240f08f5480d30aac4ee804b0556191427a849309fa3534623813480bb13d415586e50c3e188c301819301b219d427e81f8809713d4025943f00a64e5c54f405385562772025c4f5008e3a7c155804b05d22a7c4ee404b87720e1a023c04700963a842ca85971d12462c004404b8b860984372817305563c440f0911a808f01cc17e81e502ea3962022c2510a8500e60a68e888067047418b402b83022fe2012ce8f0dea39c2011c2730441008613082ab00960af415a849d1d423a242ca8e9e803f08c401c4019811a0944135819319ba0b845ba400784a214fa001c0250006023c048808d0032008419680071ba2371c6d284071b8206bc2c280131b2207a46cd4007865a0244001802b006600840038045003e00440358069011a25f415682a900ee068c04c812b00463adc7338d6303f6392c0d682791c22360c4318046808b02440108085011a000c156809319990086034808d0122000c4be82ad065a024c0104033802a02340488011055a032402e82a70065008e0468091055a000c04940218042014c0468091055a021404780770346011403882a700ba01d41fb8d5d19923474011809b226a058465240759ab6331c7608e63029e102c68b809b003e124c765818d0822402412b8ece808b0084029801500d20234048802b0032004497d82ad004a000c042808f00ee01b403581af0b0a2e1c0f88013252606f43248205051e032403d807519920114707407b9a0a397c65f8d45025644d413c88631af901d603a8cad03d232ca03ac0451c32378c67b859d24cd011611181e91136011467f4053804a000c047808d0032014c6e48da707ee370c0d785850026364c0f48d9c80a700640b682191b7e368c0d785851b1a004c0f48d988043023404882ad0006014c049802500060214047808d00ee00646e48da71a6a329c1fb840b04aa056c6e187e7035e16143a180211b25014e00a8003002200ac16c808d01220ab401980c9004a024c047808500a60fdc0488077010e004c03a405399923474732812b060608ca019c0190022027a015c025000602140478091011a01dc03580190066003c155805d045a193c7c180dd00a60284015809300eb01ec66c8c931aba01d46a2407b80f6388467f8cb300ea38d203dc07b19922c9c68e407b84be05441fb840b010e4e0403d8cd503d23412015c0930056369c6778d35081609540ad93808143024404680a101263742050c085011e024404c8ccd197a0c0c11b849d031102660488007002204ac0498ed31cce060c059409384ba052c53640538066009400c806b045a193c129823f00d2089c0018085012201c40d7858103e20bdc195812c806701a40358227004a000c042808f012202340368019006603a402981f1035e0e0403882b503b20974043cec51a2e3b047318dc3198e01d6205812b016501c60388eb11d6e0fdc756407180e23abc2038eaa80a700cc06e80250006014c048808d00da00641c1854700cd01c60b682191d51019e03581e500da193403482270a2e07cc6dd82b5064a12740948ed70a4200aa019c01100a6000c048808d00da01a400c801503260e04067824101ee032407385170065014e0128003010a024400c825900a60bcc0d78cae80a7024401282590006023c042806900d6089c0f28caf00f64f4419794f0804b014c13f8003010a0244046806d00d201ac00c80dd054e009403383830c9a079402781af1e66189403885470a2e00e2038c015002206b45c0827f054e02ec0368019048e100406280cb022a00e2033c003012201b400c83810482096c372804f059206ba012c05300220054074827f0122021405d808d00d2006497d802504822d2c12d80410dca1b9c6f383350511009613f8011054e00640a292fb00060214048808d00da01a40358383004a013c0d78f330c4a0bd437385470802267c28b83c900ce067404c4067957e26f404386c506523ee2029c27f00060244046806d00d201ac00c801504d609a413081a70702145c37286e70cee013c06781af240e0b940194003811e0244046806d00d201ac00c80150022) (ReplayFast.packedGroup 6 0x41fc1934001800e07ac0048015000a000400c801b000204cc012801f0042075c95b801d1bd9009610f80651482414a00dc2110036000409980f1208a03ac114402185de27e488183331555007e9ba81d08037000400cc21701e241140758fbf003500260008133000a005413280eb01e241146f38141133e000424d801900d601b4047809103ca0e1c05d80090316055c0a4939f05fe1bb41a2840119060a04764950b138247bc01e808b05aa02f401b859b120500669b29045003201cc00dd09702910066226939e802b000409989a9000200144e080eb01e222cc05b8ce702f207aa009c1790145001e1328000800b098c000c005000209ac1e180068003001400383c3008e001c1558261034e1b9c33b801306e2122c00d8009002a108404e85b32a4605c40004015803201c400a84190116396a00dc0470026122c24780710095004e0d3867704c21b9c3728071002a014c15580130116006c0f281e3272e0b4478891050302508c0128eb302863a3200dc0130012006c0f68e8c803701c41428006802700640388007050a3952002c0130009006600a81d68027004c00a81d700e2006400d814d0115006e0348e588033001c03892bf1d163a2412881930cea014c24684fd1a92311c09d4013800e14d4127400780e200640028019002a001c006c2e11f822d0401680030035001e00c801503ae001c72c93d101160b4401c4007801a006400f821902da004c73e8977000d004e13582510032041466e89ed24d2004c004401f9c0208640b68dfd1f8637ea00cc01503ae006413581c903a2272c0e28ded03d6007613e89088033003418d801d003200540e881d70556272c0e28e031bda0604015808b03ca50ba00ec01503ae0b4400e83891f820ee46b7401d885a10ac15582e9003a072413081a70dca19cc6548588803b005402981d1256e042a00cc01503a2011c28e894b091637f200bc25101d9005600c82ab003a0be417e808f0622455400a8017003e0004a0d8677052e064c0d3830b0392372a00fc01d00320bf40388bbd07720a14027400180a600046a38e71091e39d200bc015003a023c17e82f905560c4403882b300c600240698c4701ae033c0a08c97002e044416583891cf623ba00ac01d011e006417e82f922aa0aac18882b700e20acc0318053005208ec11e8021153e0a0c00f80d3015a035c62380cf1a120b1400a8017071200fc1e183bf1cda12142358a6d056a36e201fc0530556013415e91e30275007e00e82f905fa0adc11d823d0042023c8aa82ab062201c41598063007e2bfc65481a7003e19dca0d403f80320074047802905f20bf415b823b047a008414182ab0622014c03882b3153e08e48aa80630012086c169803f034e0ee40c983c300624e6c36e800d0342281406481df022217bc0f9851d03f900fe00e823900e20aac15982f90622014c17e82b7047608f4010810b011e4554339943d007e082a010c2ab030209441618308803b006403182ab004202341e183bf003a09440c986710cee19cc14182a50c520c342b9840501ae038c0b383fd046a403421381bd1f1a051c07f801a803b006404683bf078601ec00c808d273618a40428099133e011c1e1800d077e0ee4010806300e20aac014804100de08d403a801d0402415404380510102081c4de4081855607da028c6d30c5204ec1fe8081022603fc02840879cd602741fe8c8301fe4bfa00ec047001a0aac11880871cd6009c00e40878556011c0f9851d1d16123c6a74075808e01c4155802b0c8a457404482df03e6149428e8db480df18a4023807100a60aaca6a824503260b3459c8673079201d43228759085200ec037811b013d01d6155823129aa064c3398071287a007600e8086808300a40428099008e006404683c3001a0efc0e4802100c6014c15580d301ae311c02086770486024c163823129e20b9c03a829a813f18ac01580bf0275024e3388629046a0202020c62900e20aac0c986dd29aa0ff408791210126010430592468127011c02982ab01564ec400d80cf08fe03fc0b88e6d1a1211ac0fb8a6c810b02640238019011a0f0c1df802100a60aac33a867b0cfe1a0c0c986e50dce5354126808500520ff49cd819f2242027c11880a1014e49e404940a7855608c40238053140a06ac04940a182a6032204fd4d50dce1b943418201030a08140da8321014e281204cc0310031023601080631add008600c807100c60aac0468261034e09ac37286e70cea19dc339809f050a3efc240925f035a0ea483b83ed087e287c04c80af0c8a08c401081f9043a39da04fc08d04c21b9c0d386730cee19d4372826b005a0064031800900e20aac0278ca900620d840ea81ad075241dc1f88a1f0c8a026411880211cf207b47284099835a506c097809d03f1013e038804f245e0c8a046c02d003201c402982ab03920f0c1df89d722e207540d6808d0dca1b74373825104860774023803107fa4e6ca00813f0232045408e83a70c8a08c4049c0931cd9023600c83c3077e0232049cd0908d626a2046c1930ce2034403dc62908090066038800504a209ac2f386270032089203bc2e1005a000c0ea406380c609b403b807b04820bcc0c9833129a901ee031807704da0aac0f1939722da0b44788820d002234bca6a818f04c2021c00e8e0100f639d2043c2ab1bfa)) (q (ReplayFast.packedGroup 6 0x7040078005004a075c00c80831352272c4e0800b093a003416b401d93ba07ac00e800103d606ec013801b1d7e47ea013c9cb00330064011401b8056001200cc019016e22cc0138005005607ac4ee801b032e25e2013c003003202dc2e4854b01c200b401281c5024a22cc0bf82fb121100660e28019001e10744e04019803217240e285bf0a960a8c3d7880513ba220441e869500021bdc2cf8451184500660e2815e802b179c0024013800a00ac0cb401183de0012005c1c90009002624e8be8800b000c4d48011000a002c00485691382098c02380768023002c004803900320302005c003000a07440eb80390d8a07ac4d4890904fa002c4599107016e13c468380351382541c00a400b800600140e88625037e07ac01c890904fa31044bc89a90172043450e8925138212741a281088013007c00489cb000a0c64016801313820944131831f054a2f14076827113a206740a6823100663ad2004c065139500160018011001205bc01b8295005a001404e82650072071400582370312127427d8e148017000c0168009002200dc0028231055205bc14a899f0ad2009c01c86c5026226a44e0800b018100de2b481a8800b000c008800902de09942b4802700721b141878295133e00ec0e28def1c1200dc002803d018e127485c403b802200240b78295005a0bf417c8517002200240b78295003e099401381c51b163824705851f138100de6f781ed1bc100be1318044804f07ac008856900720b74013861d0015009e0018009007200442b481a904820c5401389c0802300244e580111ec20672008c0030072272c4d4910d063e185c06089c0801300240168033007e09440768041007e000c131801f006e0a940548043005e00444d4402f859e1bf2008c1d7062a0904131801f006e0a9405480430022078c01780b71a0233e40f48d06805f04dc01740098006010401f83150d1a19cc120826304a200e4016800904620a9c0ae82e901da007c01b82a5008a058c82284f51b8a00ec06d8a2916c626a43a084f11135002618a867104a2383402481570046002405b80371a2501260eb8e0d00ba3982020c03f04a2098c3128276807f00fc01681eb0082272c8b58065051e2424a85803306090106001803f133e00e4362891502fe27541768908807f2704009c003135207ac4598013007300b44ee403383d647ec4ee403182de0642017c89701a900b6019827e804726a4001c0310266008c01b936500060d42011c0370911001e000862b000e27440f589cb12f209040e28293036e46cc39e8c4103ea007499689d522024f0439d892d01be0d14093899f050e22ca003c0010c561b144e889cb003e0714016816f004600bc4ea923f221e20e43d882a3016a001c01c89a9026606540158bb8807313a427880db1165001e4e581c503ae074400389091352267c041846904c637ca017c9cb02de0714120912d0aba075c0e88007121216e44d4808302fe0b5c09184692239008e378826d0046361c4ea402383b6071409e8f5101060a444848b910046506a016c24113961b1413281ef04b61b94016826d000a4cac0038909017226a4a3688b2805b099414a89c1063a15742af9101004f03044d4401b838a4aa462080190039000600d85c30c5a164c3158001005a00bc1d883ab13aa272c0f586c5038a02544848d2f06ae26a4013801909d215d2017c62b0b2618b400d8001118200b60e480fd13a9000601c802d003618b42c986f10bce000400f8037037e00944ea877703823efc017936715fa242482a8003055a4fec0334039805a006c0e48102805b006c316862b007200fc0e489d5005a18840e98d2f03a900fe31585930c5a006c01286f105c201dc01681a500d6000c2bf81eb13aa2e540fa80488073006c2e1862d0c6218cc378862b007e07240f589d5139602544848039046225e462091b30e7a0b74000807f171634ea01fc5930bce27543bb8cdd006e0004822814d19e6363469e8cab013601e40a79006803700fc0208173009626a44e58123038a50dc2bb8c0d016e20dc41c8979116620143d88197053a0944331899f00362702025c1eb0c5a18ac025404183d618b43158041009727548a6861f0aae45ac0fa920703fe01260df81cf036e066a020c9cb0b920104023c251003e2c62020c03f0d8a267c0e18909003241ca01fc0070c5a27543158d2f0266525a01cd05521122d9c10483110d022e42000c0dd000100de0748000806703d4000402b84b20002014c24b000100960e3800080430394000401f81de000200dc49d08dd00662b49101003222cc0f586170de2071400d897905ba1cf40db884102ee05e40fa80f901f6270408e813504c602a4308812101e625fa00dc5692202006445986cf03d6185c37886c500920b34104805513520c34a428ca3138209ec05240198d9e07ac1578157138201844bc803300be01f44d4400b92124404044897880130714474400783d6002412489c11212007428d813300122dac00580c303ae001c27b81c11cd637d473481d105b6052a004c909001200640f588b313ba05e485887c9006220bc0cc40199382094404b80310272312a00ac5c3033a090418a4009801e270400080e91212001e0e083130266122442d848308b206e412981d709ee020c6fa82d724f20a8408040058dce1b94136805704ce) (q (ReplayFast.packedGroup 4 0x260068023000a000c00f80070b8605fc00c8908800f00142e1812305c622040e2802500121b6400b857b008a20e427a87b1053a277432b80070ded002600285c3006252448394003802a00142e18023001a000c00489cb0026003c8394013800a170c839863704ea185c995801304de08b2007c2fb16c500260078015000a0094011800b00360074a63805b1486075c004894a803b0014012801b0d8e007402d8ac4803b002c52181d103ae2e2200dc659038a0492001c00301c1006600d81b0802f000c4cf400d939600142e1802302460bc4459400b845e002c00280030036071411b85c303de048c1788233032e05ec9e0828b042a06c4175400b842600060f580011166002c03280268003000c0028025135202dc0058593004e00344ee8001003a103400c8017138100764ee80010066041c4bc4019800626a40bc849d1bb20084695400d8006003c4d480b709e2164c00c82d9003a003414f401d800626a42788663138205e4183849d0f890066001801b000a00a44d480b700320a7c79c829100b225e200cc003001e26a405b84f1001b11443d7880508e212744e0400b80160034459400b800624240e089a9016e0a8c3d487c30f4e3c0c27881eb001627743628695000200d485886f7138205dc27a802e801b0074484800b8006) (ReplayFast.packedGroup 2 0x180110001000e001800503e2000600089d08007003400180070d8a047c00c8acc800f272c0018005004a170c011801f001a002c09181c505c6220400380090db2005c2bd8019008a20e40e881d709ea1ec414e82a313ba195c23492f70f55)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35080 : (runProg 6 (evenMask 217) (s35080,get4 s35080 0) p35080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h56 h64 h68 h76 h84 h90 h91 h102 h107 h110 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35080 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1051,Z5568,Z1051,Z1051⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6554 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2744,(R Z7527 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R Z5783 u56 56) u120 120),Z1210,Z1210⟩,⟨(R Z2183 u110 110),Z6892,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2962 121),(R Z7745 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5215 u27 27) u91 91),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1606,Z6112,Z1606,Z1606⟩,⟨Z2429,Z7105,Z2429,Z2429⟩,Z3243⟩,⟨⟨(R Z783 u12 12),(R (R Z5433 u27 27) u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6340,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2598,(R Z7360 u28 28),Z2598,Z2598⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z5631,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6594,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7584,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4952 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5831,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u43 Z2245 43),(R Z6936 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7765 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z652,(R (R Z5244 u56 56) u120 120),Z652,Z652⟩,⟨Z1656,Z6172,Z1656,Z1656⟩,⟨Z2463,Z7163,Z2463,Z2463⟩,(R u126 Z3294 126)⟩,⟨⟨Z808,(R (R Z5466 u27 27) u91 91),Z808,Z808⟩,⟨(R Z1842 u4 4),Z6400,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2640,(R Z7434 u28 28),Z2640,Z2640⟩,Z3531⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3795,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1121,Z5671,Z1121,Z1121⟩,⟨(R u102 Z2058 102),Z6656,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2868,Z7641,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z477 76),Z4983,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1495,Z5852,Z1495,Z1495⟩,⟨(R u76 Z2287 76),Z6990,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3123,Z7799,Z3123,Z3123⟩⟩,⟨⟨(R Z700 u110 110),Z5286,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1704 65),Z6224,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2502 u110 110),Z7220,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3341⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u68 Z1862 68),Z6452,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z7463,Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3860,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1148 7),Z5764,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),Z6695,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2946 57),Z7703,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z582 76),Z5035,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1574 u27 27),Z6040,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2344 u110 110),Z7061,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u126 Z3199 126),Z7832,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z733 71),Z5308,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1750 102),Z6288,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2548 121),Z7277,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3420⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5513,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1905 102),Z6508,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2706,Z7492,Z2706,Z2706⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1058,(R (R Z5574 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R Z6560 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,Z7535,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z3886,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5787 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2188 u110 110),Z6896,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7750 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z629,(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6126,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R Z7128 u28 28),Z2437,Z2437⟩,Z3247⟩,⟨⟨(R u76 Z790 76),(R (R Z5438 u27 27) u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6359,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2607,Z7396,Z2607,Z2607⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3760,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,Z5643,Z1095,Z1095⟩,⟨(R u71 Z2019 71),Z6608,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7591 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4958 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5835 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2253,(R Z6949 u28 28),Z2253,Z2253⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7769,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z5254,Z657,Z657⟩,⟨(R u1 Z1663 1),Z6188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),Z7168,(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R Z6411 u28 28),Z1846,Z1846⟩,⟨Z2646,Z7442,Z2646,Z2646⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z3806,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1126,Z5691,Z1126,Z1126⟩,⟨(R u102 Z2071 102),Z6666,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2874 u120 120),(R Z7650 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),Z4992,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1499,(R (R Z5860 u56 56) u120 120),Z1499,Z1499⟩,⟨Z2304,Z7018,Z2304,Z2304⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7810,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z704 u110 110),Z5291,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1720,Z6240,Z1720,Z1720⟩,⟨Z2507,(R Z7250 u28 28),Z2507,Z2507⟩,Z3376⟩,⟨⟨(R u26 Z882 26),(R (R Z5495 u27 27) u91 91),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,⟨(R u20 Z2670 20),Z7470,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3864,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5768,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z6704,Z2149,Z2149⟩,⟨(R u121 Z2950 121),Z7727,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5044 u56 56) u120 120),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1582,Z6052,Z1582,Z1582⟩,⟨(R u62 Z2354 62),Z7074,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3204 126),Z7844,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5418 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1756 102),Z6300,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2560,Z7293,Z2560,Z2560⟩,Z3428⟩,⟨⟨(R u20 Z971 20),Z5519,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1951 102),Z6519,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2716 u84 84),Z7509,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u69 69),(R (R Z5581 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),(R Z6567 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2769,Z7557,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4927,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1235,(R (R Z5820 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u43 Z2204 43),Z6900,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u57 Z3020 57),(R Z7755 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z637,Z5225,Z637,Z637⟩,⟨Z1639,Z6148,Z1639,Z1639⟩,⟨(R Z2449 u107 107),(R Z7136 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3257⟩,⟨⟨(R u76 Z797 76),(R (R Z5442 u27 27) u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1821,Z6374,Z1821,Z1821⟩,⟨Z2612,Z7406,Z2612,Z2612⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5648,Z1105,Z1105⟩,⟨Z2024,Z6632,Z2024,Z2024⟩,⟨Z2842,(R Z7595 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4962 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z5841,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2268 u12 12),(R Z6961 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3106,Z7778,Z3106,Z3106⟩⟩,⟨⟨Z680,Z5269,Z680,Z680⟩,⟨(R u65 Z1689 65),Z6200,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2486,Z7179,Z2486,Z2486⟩,Z3320⟩,⟨⟨(R u65 Z847 65),(R (R Z5483 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,Z6424,Z1850,Z1850⟩,⟨Z2651,(R Z7448 u28 28),Z2651,Z2651⟩,Z3570⟩⟩,⟨⟨⟨Z285,Z3830,Z285,Z285⟩,⟨(R u7 Z1132 7),Z5696,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6676,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2938 57),(R Z7688 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5018 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1541 126),(R (R Z5866 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2318,Z7032,Z2318,Z2318⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7816,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z5299,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u38 38),(R Z6256 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2518 57),(R Z7255 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3384⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1894 u5 5) u38 38),Z6486,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨Z2680,Z7479,Z2680,Z2680⟩,Z3635⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5773,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u58 58),Z6884,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2954 121),(R Z7734 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z5051 u56 56) u120 120),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1594,(R Z6064 u28 28),Z1594,Z1594⟩,⟨(R u62 Z2367 62),Z7079,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3211,Z7852,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5424 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z6316,Z1765,Z1765⟩,⟨Z2579,Z7300,Z2579,Z2579⟩,Z3445⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5547,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z1957 102),(R Z6536 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2722,Z7515,Z2722,Z2722⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u69 69),Z5610,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1996 7),Z6584,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),Z7563,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z387,Z4932,Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5825 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2212 43),Z6924,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7761 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5232 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1651,Z6160,Z1651,Z1651⟩,⟨(R Z2453 u107 107),Z7150,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3261⟩,⟨⟨(R u76 Z801 76),(R (R Z5450 u27 27) u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1829,Z6390,Z1829,Z1829⟩,⟨Z2623,Z7416,Z2623,Z2623⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5666,Z1114,Z1114⟩,⟨(R (R Z2054 u38 38) u56 56),Z6644,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2863,Z7623,Z2863,Z2863⟩⟩,⟨⟨(R Z462 u12 12),Z4971,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1476,(R (R Z5847 u56 56) u120 120),Z1476,Z1476⟩,⟨(R u76 Z2283 76),Z6980,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3118,Z7788,Z3118,Z3118⟩⟩,⟨⟨Z689,(R (R Z5274 u56 56) u120 120),Z689,Z689⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2497,Z7204,Z2497,Z2497⟩,Z3328⟩,⟨⟨(R u65 Z854 65),(R (R Z5487 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z6440,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,Z7456,Z2661,Z2661⟩,Z3596⟩⟩,⟨⟨⟨Z290,Z3841,Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5706 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6688,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2942 57),(R Z7693 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z578 76),Z5031,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,Z5871,Z1553,Z1553⟩,⟨Z2334,Z7049,Z2334,Z2334⟩,⟨(R u62 Z3191 62),Z7828,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z720 7),Z5303,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1743 102),Z6276,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2541 121),Z7262,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3390⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5505 u27 27) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z6496 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2687 u56 56),Z7485,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,Z5777,Z1177,Z1177⟩,⟨Z2164,Z6888,Z2164,Z2164⟩,⟨(R u121 Z2958 121),(R Z7739 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z599,(R (R Z5209 u27 27) u91 91),Z599,Z599⟩,⟨(R Z1602 u91 91),Z6086,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2404,Z7093,Z2404,Z2404⟩,(R Z3233 u64 64)⟩,⟨⟨Z774,(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120),Z774,Z774⟩,⟨(R Z1788 u3 3),Z6332,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2585 u58 58),(R Z7322 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3454⟩,⟨⟨Z1038,Z5561,Z1038,Z1038⟩,⟨(R u102 Z1966 102),(R Z6544 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2735,(R Z7522 u28 28),Z2735,Z2735⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1053,(R (R Z5569 u56 56) u120 120),Z1053,Z1053⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6555 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2748,(R Z7528 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5784,Z1222,Z1222⟩,⟨(R Z2185 u110 110),Z6893,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7746 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z5216 u27 27) u91 91),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1614,Z6114,Z1614,Z1614⟩,⟨Z2430,Z7123,Z2430,Z2430⟩,Z3244⟩,⟨⟨(R u76 Z785 76),(R (R Z5435 u27 27) u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1814 u67 67),Z6342,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2599,Z7388,Z2599,Z2599⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R Z5635 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6596,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2807 126),(R Z7588 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4953 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5832 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2247 43),Z6938,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3071,(R Z7766 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z653,Z5245,Z653,Z653⟩,⟨Z1657,Z6176,Z1657,Z1657⟩,⟨Z2469,Z7164,Z2469,Z2469⟩,(R u126 Z3302 126)⟩,⟨⟨Z811,(R (R Z5467 u27 27) u91 91),Z811,Z811⟩,⟨(R Z1843 u4 4),Z6404,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2642,Z7437,Z2642,Z2642⟩,Z3534⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3801,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1123,(R (R Z5684 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2061,Z6660,Z2061,Z2061⟩,⟨Z2869,(R Z7647 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z479 76),Z4987,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1496,(R (R Z5854 u56 56) u120 120),Z1496,Z1496⟩,⟨(R u76 Z2288 76),(R Z6996 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3124,Z7801,Z3124,Z3124⟩⟩,⟨⟨(R Z701 u110 110),Z5287,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1706,Z6226,Z1706,Z1706⟩,⟨(R Z2503 u110 110),(R Z7238 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3372⟩,⟨⟨(R u20 Z877 20),(R (R Z5492 u27 27) u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u68 Z1863 68),(R Z6456 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z7464,Z2666,Z2666⟩,Z3615⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3861,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6698,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7708,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z5036,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1578 u27 27),Z6044,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2345 u110 110),Z7064,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u126 Z3200 126),Z7833,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z736 71),Z5309,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1751 102),Z6292,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2550 121),Z7283,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3422⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5516,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1911,Z6512,Z1911,Z1911⟩,⟨(R Z2713 u120 120),Z7497,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1060,Z5575,Z1060,Z1060⟩,⟨(R u7 Z1984 7),(R Z6562 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,Z7536,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4922 u27 27) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),Z5788,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u43 Z2194 43),Z6897,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7751 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z631,(R (R Z5220 u27 27) u91 91),Z631,Z631⟩,⟨Z1633,Z6128,Z1633,Z1633⟩,⟨Z2441,(R Z7132 u28 28),Z2441,Z2441⟩,Z3254⟩,⟨⟨(R u76 Z791 76),(R (R Z5439 u27 27) u91 91),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1818,Z6360,Z1818,Z1818⟩,⟨Z2608,Z7402,Z2608,Z2608⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),(R (R Z5644 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),Z6614,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,(R Z7592 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4959 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R (R Z5836 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2254,Z6952,Z2254,Z2254⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7771,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R (R Z5255 u56 56) u120 120),Z663,Z663⟩,⟨(R u1 Z1666 1),Z6192,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2478 u64 64),Z7169,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3317⟩,⟨⟨(R u65 Z840 65),(R (R Z5472 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R Z6412 u28 28),Z1847,Z1847⟩,⟨Z2647,(R Z7444 u28 28),Z2647,Z2647⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z3809,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1127,Z5692,Z1127,Z1127⟩,⟨Z2074,Z6668,Z2074,Z2074⟩,⟨(R Z2875 u120 120),Z7678,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z493,Z5013,Z493,Z493⟩,⟨(R u126 Z1530 126),(R (R Z5861 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z7020,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7812,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,Z5292,Z705,Z705⟩,⟨Z1726,Z6244,Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z7252 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3378⟩,⟨⟨Z897,(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120),Z897,Z897⟩,⟨Z1885,Z6476,Z1885,Z1885⟩,⟨Z2674,Z7472,Z2674,Z2674⟩,Z3620⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5769,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6708,Z2151,Z2151⟩,⟨(R u121 Z2951 121),Z7728,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5046,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1583,Z6056,Z1583,Z1583⟩,⟨(R u62 Z2358 62),Z7075,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3206 126),Z7845,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5419 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1757 102),Z6304,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2567,(R Z7297 u28 28),Z2567,Z2567⟩,Z3430⟩,⟨⟨(R u20 Z974 20),Z5520,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1953 102),Z6520,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7510,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u69 69),Z5582,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1992 7),(R Z6568 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2770,Z7558,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z368 71),Z4929,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5821,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u43 Z2207 43),Z6913,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7757 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z641,Z5227,Z641,Z641⟩,⟨Z1640,Z6152,Z1640,Z1640⟩,⟨(R Z2450 u107 107),Z7143,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3258⟩,⟨⟨Z798,(R (R Z5444 u27 27) u91 91),Z798,Z798⟩,⟨Z1823,Z6380,Z1823,Z1823⟩,⟨Z2613,Z7407,Z2613,Z2613⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5650 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2030,Z6636,Z2030,Z2030⟩,⟨Z2843,(R Z7596 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z436,(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),Z436,Z436⟩,⟨(R Z1470 u30 30),Z5842,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2279,Z6967,Z2279,Z2279⟩,⟨Z3114,Z7779,Z3114,Z3114⟩⟩,⟨⟨Z681,Z5270,Z681,Z681⟩,⟨(R u65 Z1692 65),Z6202,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z7193,Z2488,Z2488⟩,Z3321⟩,⟨⟨(R u65 Z849 65),(R (R Z5484 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z6428,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2656,(R Z7449 u28 28),Z2656,Z2656⟩,Z3589⟩⟩,⟨⟨⟨Z287,Z3833,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6678,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z7689 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z5019,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1542 126),(R (R Z5867 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2319,Z7036,Z2319,Z2319⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7823,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5300 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1738 u38 38),Z6260,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2525 57),(R Z7256 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3385⟩,⟨⟨(R Z913 u84 84),(R (R Z5502 u27 27) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1895 u5 5) u38 38),Z6488,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨(R u20 Z2681 20),Z7481,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3637⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5774,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),Z6885,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2955 121),(R Z7736 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5054 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1595,Z6068,Z1595,Z1595⟩,⟨(R Z2370 u38 38),Z7088,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3229⟩,⟨⟨(R u71 Z751 71),(R (R Z5425 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1767 43),Z6324,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2581 u58 58),Z7303,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3446⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z5548 u56 56) u120 120),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u102 Z1960 102),(R Z6538 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2723,Z7518,Z2723,Z2723⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3739,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R (R Z5614 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6586,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),Z7564,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4934 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5827,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2242,Z6925,Z2242,Z2242⟩,⟨(R u121 Z3045 121),(R Z7762 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z649 u69 69),Z5234,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1653,Z6162,Z1653,Z1653⟩,⟨Z2454,Z7153,Z2454,Z2454⟩,Z3263⟩,⟨⟨(R u76 Z802 76),(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1830,Z6392,Z1830,Z1830⟩,⟨Z2626,Z7418,Z2626,Z2626⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,Z5667,Z1116,Z1116⟩,⟨(R Z2055 u56 56),Z6646,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2864,Z7630,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z467 76),Z4975,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1484,Z5849,Z1484,Z1484⟩,⟨(R u76 Z2284 76),(R Z6982 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3119,Z7791,Z3119,Z3119⟩⟩,⟨⟨Z690,Z5275,Z690,Z690⟩,⟨(R u65 Z1700 65),Z6218,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z7206,Z2498,Z2498⟩,Z3331⟩,⟨⟨(R u65 Z856 65),(R (R Z5488 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1857 68),Z6442,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2662,Z7457,Z2662,Z2662⟩,Z3609⟩⟩,⟨⟨⟨(R u102 Z291 102),Z3854,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1143 7),Z5707,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6690,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2943 57),(R Z7694 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z579 76),Z5032,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1556,(R (R Z5872 u56 56) u120 120),Z1556,Z1556⟩,⟨Z2336,Z7054,Z2336,Z2336⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7829,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5304 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1744 102),Z6280,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2542 121),Z7268,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3412⟩,⟨⟨Z917,(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120),Z917,Z917⟩,⟨(R u102 Z1900 102),Z6500,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2694,Z7486,Z2694,Z2694⟩,Z3645⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5778,Z1182,Z1182⟩,⟨Z2166,Z6889,Z2166,Z2166⟩,⟨(R u121 Z2959 121),(R Z7740 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z609,(R (R Z5210 u27 27) u91 91),Z609,Z609⟩,⟨Z1603,Z6092,Z1603,Z1603⟩,⟨(R u43 Z2407 43),(R Z7097 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z779 u12 12),(R (R Z5429 u27 27) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1792,Z6334,Z1792,Z1792⟩,⟨(R Z2586 u58 58),(R Z7343 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3456⟩,⟨⟨(R Z1044 u5 5),Z5562,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u102 Z1969 102),(R Z6548 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2738,(R Z7523 u28 28),Z2738,Z2738⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,Z5571,Z1054,Z1054⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6556 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2757,(R Z7529 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3884,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1229 u84 84),Z5785,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,Z6894,Z2186,Z2186⟩,⟨(R u121 Z2964 121),(R Z7747 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5217 u27 27) u91 91),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6118,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z7124,Z2431,Z2431⟩,Z3245⟩,⟨⟨Z787,(R (R Z5436 u27 27) u91 91),Z787,Z787⟩,⟨(R (R Z1815 u67 67) u107 107),Z6348,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2602,Z7392,Z2602,Z2602⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,Z5636,Z1089,Z1089⟩,⟨(R u71 Z2016 71),Z6600,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7589 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4954 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),Z5833,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u43 Z2248 43),Z6939,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7767 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z654,Z5248,Z654,Z654⟩,⟨Z1658,Z6178,Z1658,Z1658⟩,⟨Z2472,Z7165,Z2472,Z2472⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z814 1),(R (R Z5468 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u4 4),Z6408,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2644,Z7439,Z2644,Z2644⟩,Z3550⟩⟩,⟨⟨⟨Z247,Z3803,Z247,Z247⟩,⟨Z1124,Z5687,Z1124,Z1124⟩,⟨(R u102 Z2067 102),Z6662,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2872 u120 120),(R Z7648 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4988 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1497,(R (R Z5857 u56 56) u120 120),Z1497,Z1497⟩,⟨(R Z2289 u107 107),(R Z6999 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7808,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z702 u110 110),Z5288,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1712,Z6232,Z1712,Z1712⟩,⟨(R Z2504 u110 110),Z7244,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3373⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5493 u27 27) u91 91),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u68 Z1864 68),Z6460,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,Z7465,Z2668,Z2668⟩,Z3616⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5766,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2141,Z6700,Z2141,Z2141⟩,⟨(R (R u57 Z2948 57) u58 58),Z7714,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5039 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1579 u27 27),Z6046,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2346 u110 110),Z7068,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u126 Z3201 126),Z7837,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5310 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,Z6294,Z1752,Z1752⟩,⟨(R u121 Z2551 121),Z7288,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3425⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5517,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1914,Z6516,Z1914,Z1914⟩,⟨(R (R Z2714 u84 84) u120 120),Z7501,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3725,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1064,Z5577,Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R Z6563 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2766,Z7537,Z2766,Z2766⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4923,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5817,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u43 Z2196 43),Z6898,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3018,(R Z7752 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z632,(R (R Z5221 u27 27) u91 91),Z632,Z632⟩,⟨Z1637,(R Z6130 u28 28),Z1637,Z1637⟩,⟨Z2443,(R Z7134 u28 28),Z2443,Z2443⟩,Z3255⟩,⟨⟨(R u76 Z795 76),(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1819,(R Z6362 u28 28),Z1819,Z1819⟩,⟨Z2610,Z7404,Z2610,Z2610⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1101 u30 30),Z5646,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z6618,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,(R Z7593 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4960 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z5837,Z1461,Z1461⟩,⟨Z2256,Z6955,Z2256,Z2256⟩,⟨Z3102,Z7772,Z3102,Z3102⟩⟩,⟨⟨(R Z678 u30 30),Z5256,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1668 1),(R Z6194 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2480 u64 64),Z7171,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3318⟩,⟨⟨(R u65 Z843 65),(R (R Z5481 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z6416,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,(R Z7445 u28 28),Z2648,Z2648⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z3823,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1128,Z5693,Z1128,Z1128⟩,⟨(R Z2081 u120 120),Z6672,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2876 u120 120),Z7683,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5014,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u126 Z1535 126),(R (R Z5863 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2313,Z7027,Z2313,Z2313⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7813,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5295 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,Z6248,Z1732,Z1732⟩,⟨(R u57 Z2512 57),(R Z7253 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3380⟩,⟨⟨Z909,(R (R Z5498 u27 27) u91 91),Z909,Z909⟩,⟨Z1888,Z6480,Z1888,Z1888⟩,⟨(R u20 Z2675 20),Z7475,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5771 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2154,Z6710,Z2154,Z2154⟩,⟨(R u121 Z2952 121),Z7729,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z588 76),Z5047,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1588,Z6060,Z1588,Z1588⟩,⟨(R u62 Z2360 62),Z7077,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3208 126),Z7846,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5421 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z6308,Z1758,Z1758⟩,⟨Z2572,Z7298,Z2572,Z2572⟩,Z3441⟩,⟨⟨(R u20 Z977 20),Z5543,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1954 102),Z6524,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u69 69),Z5583,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1993 7),Z6576,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2771,Z7561,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z369 71),Z4930,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5822,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u43 Z2209 43),Z6918,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u57 Z3029 57),(R Z7759 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z644,Z5228,Z644,Z644⟩,⟨Z1641,Z6154,Z1641,Z1641⟩,⟨Z2451,Z7147,Z2451,Z2451⟩,Z3259⟩,⟨⟨Z799,(R (R Z5446 u27 27) u91 91),Z799,Z799⟩,⟨Z1824,Z6384,Z1824,Z1824⟩,⟨Z2619,Z7408,Z2619,Z2619⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1110,(R (R Z5651 u56 56) u120 120),Z1110,Z1110⟩,⟨(R Z2052 u38 38),Z6638,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2848 u56 56),Z7614,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z440,(R (R Z4965 u27 27) u91 91),Z440,Z440⟩,⟨(R Z1472 u30 30),(R (R Z5844 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u76 Z2281 76),Z6969,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3115,Z7780,Z3115,Z3115⟩⟩,⟨⟨Z683,Z5271,Z683,Z683⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z7198,Z2489,Z2489⟩,Z3324⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1852,Z6432,Z1852,Z1852⟩,⟨Z2658,(R Z7450 u28 28),Z2658,Z2658⟩,Z3591⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3835,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1137 7),(R (R Z5702 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6680,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2940 57),(R Z7690 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z575 76),Z5029,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1546 126),(R (R Z5869 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2320,Z7039,Z2320,Z2320⟩,⟨(R u62 Z3181 62),Z7825,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1739 102),Z6268,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2535 121),Z7258,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3386⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1897 u5 5),Z6492,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u20 Z2682 20),Z7483,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3876,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1174 71),Z5775,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u58 58),Z6886,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2956 121),(R Z7737 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5055 u56 56) u120 120),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R Z1600 u91 91),Z6080,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,Z7090,Z2401,Z2401⟩,Z3231⟩,⟨⟨Z754,(R (R Z5426 u27 27) u91 91),Z754,Z754⟩,⟨(R u43 Z1770 43),Z6328,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2582 u58 58),Z7309,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3447⟩,⟨⟨Z1023,Z5550,Z1023,Z1023⟩,⟨(R u102 Z1962 102),(R Z6542 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2729,Z7519,Z2729,Z2729⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨Z1077,Z5625,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6588,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2790 62),(R Z7568 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4935,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5828,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2243 43),Z6928,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u121 Z3046 121),(R Z7763 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u69 69),Z5239,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1654,Z6164,Z1654,Z1654⟩,⟨Z2459,Z7154,Z2459,Z2459⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z803 76),(R (R Z5453 u27 27) u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1832,Z6394,Z1832,Z1832⟩,⟨Z2632,Z7419,Z2632,Z2632⟩,Z3525⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3786,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1118,(R (R Z5669 u56 56) u120 120),Z1118,Z1118⟩,⟨(R (R Z2056 u38 38) u56 56),Z6648,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2865,Z7631,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4976 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1487,(R (R Z5850 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2285,Z6987,Z2285,Z2285⟩,⟨Z3120,Z7792,Z3120,Z3120⟩⟩,⟨⟨Z692,Z5276,Z692,Z692⟩,⟨(R u65 Z1701 65),Z6220,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2500,Z7208,Z2500,Z2500⟩,Z3333⟩,⟨⟨Z859,(R (R Z5489 u27 27) u91 91),Z859,Z859⟩,⟨(R u68 Z1859 68),Z6444,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2663,Z7458,Z2663,Z2663⟩,Z3610⟩⟩,⟨⟨⟨(R u102 Z292 102),Z3858,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),Z5761,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2944 57),(R Z7695 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5033 u56 56) u120 120),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1557,Z6030,Z1557,Z1557⟩,⟨Z2339,(R Z7058 u28 28),Z2339,Z2339⟩,⟨(R u126 Z3195 126),Z7830,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z723 7),Z5306,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z6284,Z1746,Z1746⟩,⟨(R u121 Z2544 121),Z7274,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3413⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u102 Z1902 102),Z6502,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2695,Z7488,Z2695,Z2695⟩,Z3647⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1193 20),(R (R Z5780 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2171,Z6890,Z2171,Z2171⟩,⟨(R u121 Z2960 121),(R Z7741 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z615,(R (R Z5212 u27 27) u91 91),Z615,Z615⟩,⟨(R Z1604 u91 91),Z6100,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u43 Z2413 43),Z7102,(R u43 Z2413 43),(R u43 Z2413 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z780 u12 12),(R (R Z5430 u27 27) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1794,Z6336,Z1794,Z1794⟩,⟨Z2589,Z7349,Z2589,Z2589⟩,Z3458⟩,⟨⟨(R Z1046 u5 5),(R (R Z5563 u56 56) u120 120),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6550 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2740,(R Z7524 u28 28),Z2740,Z2740⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,Z5573,Z1056,Z1056⟩,⟨Z1977,(R Z6558 u28 28),Z1977,Z1977⟩,⟨Z2758,(R Z7530 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),Z3885,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5786 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),Z6895,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7749 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z628,(R (R Z5218 u27 27) u91 91),Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6124,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z7126,Z2435,Z2435⟩,Z3246⟩,⟨⟨Z788,(R (R Z5437 u27 27) u91 91),Z788,Z788⟩,⟨(R (R Z1816 u67 67) u107 107),Z6356,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2605,Z7393,Z2605,Z2605⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1092,(R (R Z5640 u56 56) u120 120),Z1092,Z1092⟩,⟨(R u71 Z2018 71),Z6602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),(R Z7590 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4956 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5834,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2250 43),Z6942,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7768 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z656,Z5251,Z656,Z656⟩,⟨Z1659,Z6180,Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z7166,(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z817 1),(R (R Z5469 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R Z6410 u28 28),Z1845,Z1845⟩,⟨Z2645,Z7440,Z2645,Z2645⟩,Z3563⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3805,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1125,(R (R Z5690 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u102 Z2069 102),Z6664,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2873 u120 120),(R Z7649 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z484,Z4990,Z484,Z484⟩,⟨Z1498,Z5859,Z1498,Z1498⟩,⟨Z2295,Z7012,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7809,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5289 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1714,Z6236,Z1714,Z1714⟩,⟨(R Z2506 u110 110),(R Z7248 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3375⟩,⟨⟨(R u26 Z881 26),(R (R Z5494 u27 27) u91 91),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1865,Z6468,Z1865,Z1865⟩,⟨Z2669,Z7469,Z2669,Z2669⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3863,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1161 71),Z5767,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,Z6702,Z2147,Z2147⟩,⟨(R u121 Z2949 121),Z7723,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z585 76),Z5040,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1581,Z6048,Z1581,Z1581⟩,⟨(R u62 Z2351 62),(R Z7072 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3203 126),Z7839,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5311 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1755 102),Z6296,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2556,Z7289,Z2556,Z2556⟩,Z3427⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5518 u56 56) u120 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1923 u69 69),Z6518,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7502 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z5580,Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z6566 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2767,Z7548,Z2767,Z2767⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4924,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5819,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u43 Z2198 43),Z6899,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u57 Z3019 57),(R Z7753 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z635,Z5222,Z635,Z635⟩,⟨Z1638,(R Z6132 u28 28),Z1638,Z1638⟩,⟨(R Z2448 u107 107),(R Z7135 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3256⟩,⟨⟨(R u76 Z796 76),(R (R Z5441 u27 27) u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1820,Z6368,Z1820,Z1820⟩,⟨Z2611,Z7405,Z2611,Z2611⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3764,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R (R Z5647 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6622,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2839,(R Z7594 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4961 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R (R Z5840 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2259,Z6957,Z2259,Z2259⟩,⟨Z3104,Z7777,Z3104,Z3104⟩⟩,⟨⟨Z679,Z5257,Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z6196 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z7173,Z2485,Z2485⟩,Z3319⟩,⟨⟨(R u65 Z845 65),(R (R Z5482 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1849,Z6418,Z1849,Z1849⟩,⟨Z2649,(R Z7446 u28 28),Z2649,Z2649⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3824,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1129,(R (R Z5695 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,⟨Z2877,Z7686,Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z5015,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1536 126),Z5865,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2316,Z7031,Z2316,Z2316⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7814,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5296,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u38 38),Z6252,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2516 57),(R Z7254 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3382⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5499 u27 27) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6484,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R u20 Z2676 20),Z7476,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5772,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u58 58),Z6712,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2953 121),(R Z7733 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z5048 u56 56) u120 120),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1589,(R Z6062 u28 28),Z1589,Z1589⟩,⟨(R u62 Z2364 62),Z7078,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7849,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5423 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z6310 u28 28),Z1762,Z1762⟩,⟨Z2576,Z7299,Z2576,Z2576⟩,Z3443⟩,⟨⟨(R u20 Z983 20),Z5544,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u102 Z1956 102),Z6532,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2719,Z7513,Z2719,Z2719⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),(R (R Z5584 u56 56) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),Z6580,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2772,Z7562,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z370 71),Z4931,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z5824,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2210 43),(R Z6922 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7760 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R Z646 u69 69),Z5231,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1643,Z6156,Z1643,Z1643⟩,⟨(R Z2452 u107 107),Z7148,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3260⟩,⟨⟨Z800,(R (R Z5447 u27 27) u91 91),Z800,Z800⟩,⟨Z1826,Z6386,Z1826,Z1826⟩,⟨Z2620,(R Z7413 u28 28),Z2620,Z2620⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,Z5665,Z1113,Z1113⟩,⟨(R (R Z2053 u38 38) u56 56),Z6642,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2862,Z7615,Z2862,Z2862⟩⟩,⟨⟨(R u26 Z459 26),Z4966,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1475,Z5846,Z1475,Z1475⟩,⟨Z2282,(R Z6972 u28 28),Z2282,Z2282⟩,⟨Z3117,Z7787,Z3117,Z3117⟩⟩,⟨⟨Z686,Z5272,Z686,Z686⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2490,Z7200,Z2490,Z2490⟩,Z3326⟩,⟨⟨(R u65 Z853 65),(R (R Z5486 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1853 68),Z6434,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,(R Z7451 u28 28),Z2660,Z2660⟩,Z3593⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3840,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1139 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6682,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),(R Z7692 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z5030,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1547 u90 90),(R (R Z5870 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2332,Z7048,Z2332,Z2332⟩,⟨(R u62 Z3182 62),Z7827,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z719 7),Z5302,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z6272,Z1740,Z1740⟩,⟨(R u121 Z2538 121),Z7261,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3388⟩,⟨⟨(R Z915 u90 90),(R (R Z5504 u27 27) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1898 102),(R Z6494 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u20 Z2686 20),Z7484,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3642⟩⟩,⟨⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R u71 Z1175 71),(R (R Z5776 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u58 58),Z6887,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z2957 121),(R Z7738 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5208 u27 27) u91 91),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1601 u91 91),Z6084,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u43 Z2402 43),Z7091,(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z758,(R (R Z5427 u27 27) u91 91),Z758,Z758⟩,⟨(R u43 Z1773 43),Z6330,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2584 u58 58),Z7316,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3449⟩,⟨⟨Z1032,Z5559,Z1032,Z1032⟩,⟨(R u102 Z1963 102),(R Z6543 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2731,Z7520,Z2731,Z2731⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3752,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5629 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6592,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2803 126),(R Z7578 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4936,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5829 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2244 43),Z6932,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u121 Z3055 121),(R Z7764 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z651 u69 69),Z5241,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1655,Z6168,Z1655,Z1655⟩,⟨Z2461,Z7158,Z2461,Z2461⟩,(R u126 Z3293 126)⟩,⟨⟨Z804,(R (R Z5465 u27 27) u91 91),Z804,Z804⟩,⟨Z1835,Z6395,Z1835,Z1835⟩,⟨Z2634,Z7421,Z2634,Z2634⟩,Z3528⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3789,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1119,Z5670,Z1119,Z1119⟩,⟨(R u102 Z2057 102),Z6652,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2866,(R Z7633 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z473,Z4978,Z473,Z473⟩,⟨Z1490,(R (R Z5851 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u76 Z2286 76),Z6988,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3121,Z7798,Z3121,Z3121⟩⟩,⟨⟨Z695,Z5285,Z695,Z695⟩,⟨(R u65 Z1703 65),Z6222,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u110 110),(R Z7217 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3337⟩,⟨⟨Z864,(R (R Z5490 u27 27) u91 91),Z864,Z864⟩,⟨(R u68 Z1860 68),Z6448,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2664,Z7461,Z2664,Z2664⟩,Z3611⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3859,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1146 7),Z5762,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z7701,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z5034,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1568,Z6032,Z1568,Z1568⟩,⟨(R Z2342 u110 110),Z7060,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u126 Z3197 126),Z7831,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5307 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1749 102),Z6286,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2547 121),Z7276,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3415⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5508 u27 27) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1903 102),Z6504,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2700,(R Z7491 u28 28),Z2700,Z2700⟩,Z3649⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),Z5782,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2177,(R Z6891 u28 28),Z2177,Z2177⟩,⟨(R u121 Z2961 121),(R Z7743 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5214 u27 27) u91 91),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1605 u91 91),Z6108,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2425,Z7103,Z2425,Z2425⟩,Z3242⟩,⟨⟨Z782,(R (R Z5431 u27 27) u91 91),Z782,Z782⟩,⟨Z1797,Z6338,Z1797,Z1797⟩,⟨Z2590,(R Z7357 u28 28),Z2590,Z2590⟩,Z3469⟩,⟨⟨(R Z1049 u5 5),Z5565,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6552 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2741,(R Z7526 u28 28),Z2741,Z2741⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35080 ok35080)
