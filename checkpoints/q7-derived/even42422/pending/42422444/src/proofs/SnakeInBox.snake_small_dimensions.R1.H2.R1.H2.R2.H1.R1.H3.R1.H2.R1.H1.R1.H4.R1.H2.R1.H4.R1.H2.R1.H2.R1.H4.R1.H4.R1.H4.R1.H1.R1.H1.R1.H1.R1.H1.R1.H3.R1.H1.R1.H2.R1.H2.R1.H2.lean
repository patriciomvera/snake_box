import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s17111 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12483231802) (lf 286739) (lf 286739)) (node (lf 846773498580074636) (lf 828753601236353050) (lf 846773498580074636) (lf 846773498580074636)) (lf 6241820749) (lf 3473789)) (node (node (lf 1302667) (lf 864793388808405050) (lf 1302667) (lf 1302667)) (lf 1515702) (lf 2089199) (lf 1138808)) (node (node (lf 85232590831888008332066826) (lf 1008926171352268890) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1597507) (lf 14093884496544902529118) (lf 6711509016)) (node (node (lf 123708011454621) (lf 101165137199126) (lf 123708011454621) (lf 123708011454621)) (lf 15101206673) (lf 3408193) (lf 8053768232))) (node (node (node (lf 1597603) (lf 835660) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 1071957877390688292) (lf 12819226795) (lf 12819226795)) (lf 53332690051161) (lf 10470088732)) (node (node (lf 10805715085) (lf 981890277923455040) (lf 10805715085) (lf 10805715085)) (lf 12685107357) (lf 1007699) (lf 9328836684)) (node (node (lf 15944730714125) (lf 16443179144) (lf 15944730714125) (lf 15944730714125)) (lf 1777863) (lf 3326221) (lf 94568469331996)) (node (node (lf 15235063971) (lf 936856483760046148) (lf 15235063971) (lf 15235063971)) (lf 9003002018649834406084) (lf 3211601) (lf 7084369473998944649260))) (node (node (node (lf 319495) (lf 123159932829786) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 972878686393663536) (lf 11879686289) (lf 11879686289)) (lf 123709555343520) (lf 11543085067)) (node (node (lf 12013723795) (lf 123151745466444) (lf 12013723795) (lf 12013723795)) (lf 106115691372719) (lf 991349) (lf 9060679782)) (node (node (lf 8117414157133615890572) (lf 101165137092630) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14698537163) (lf 3277083) (lf 837755299309240348)) (node (node (lf 56628540137507) (lf 7969660049559096819724) (lf 56628540137507) (lf 56628540137507)) (lf 53332287348761) (lf 3440993) (lf 954857684640301100))) (node (node (node (lf 42334217805837) (lf 837769592960401462) (lf 42334217805837) (lf 42334217805837)) (lf 11437512784544503578662) (lf 16040878283) (lf 14228217940)) (node (node (lf 1237015) (lf 8265123246295321624660) (lf 1237015) (lf 1237015)) (lf 35738356162593) (lf 1693419988264583256) (lf 14227767320)) (node (node (lf 1318945) (lf 134704134553680) (lf 1318945) (lf 1318945)) (lf 6375989319) (lf 3326251) (lf 15033172008)) (node (node (lf 12550758563) (lf 8781388850795878055956) (lf 12550758563) (lf 12550758563)) (lf 121510733439179) (lf 3391859) (lf 12214435894)))) (node (node (node (node (lf 1138821) (lf 12885606464) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 7010501426313609642016) (lf 4228259887) (lf 4228259887)) (lf 14832853205) (lf 3383707)) (node (node (lf 1433735) (lf 981886979388571706) (lf 1433735) (lf 1433735)) (lf 34638576050203) (lf 17114718383) (lf 100064886882358)) (node (node (lf 102814874558611) (lf 123152148234336) (lf 102814874558611) (lf 102814874558611)) (lf 13624713411) (lf 17114775790) (lf 116554944118808)) (node (node (lf 1008911880453079196) (lf 101166076723236) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5839151123) (lf 3195205) (lf 100067101294636))) (node (node (node (lf 4630618117) (lf 119860995244116) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 8781587017975575740452) (lf 16040583343) (lf 16040583343)) (lf 53332689952801) (lf 85771235721244)) (node (node (lf 11879456905) (lf 1144019866924712000) (lf 11879456905) (lf 11879456905)) (lf 1564735) (lf 111830139851395718072385586) (lf 116557561380948)) (node (node (lf 10478164982626875768844) (lf 134704671031384) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1777861) (lf 3260687) (lf 774704904525938716)) (node (node (lf 1351717) (lf 5682263784414951669772) (lf 1351717) (lf 1351717)) (lf 9003002018649834291348) (lf 3424597) (lf 837764093791649836))) (node (node (node (lf 1368199) (lf 139652607492186) (lf 1368199) (lf 1368199)) (lf 3959873587) (lf 1859779) (lf 12214919222)) (node (node (lf 7748434236364146507923) (lf 119853479051340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200686117023) (lf 2023543) (lf 8053391384)) (node (node (lf 2080595991) (lf 1103500666699710496) (lf 2080595991) (lf 2080595991)) (lf 44535388921869) (lf 3178785) (lf 85769960734748)) (node (node (lf 100066766635142) (lf 6125012663782550487052) (lf 100066766635142) (lf 100066766635142)) (lf 66526426865689) (lf 3391845) (lf 94566053675052))) (node (node (node (lf 95118293049477) (lf 100062269636662) (lf 95118293049477) (lf 95118293049477)) (lf 105015777091763) (lf 15973761226) (lf 14630469643)) (node (node (lf 86871553228934) (lf 1008922872817385556) (lf 86871553228934) (lf 86871553228934)) (lf 175926222913568) (lf 1040507) (lf 819224)) (node (node (lf 35736342732817) (lf 1103500669920936016) (lf 35736342732817) (lf 35736342732817)) (lf 16040730831) (lf 3211569) (lf 116553870311464)) (node (node (lf 24741897609229) (lf 7969876226739257507860) (lf 24741897609229) (lf 24741897609229)) (lf 120960977617050) (lf 3408249) (lf 123157516910646)))) (node (node (node (node (lf 1138823) (lf 12885737536) (lf 1138823) (lf 1138823)) (node (lf 7449468971) (lf 891813892027105312) (lf 7449468971) (lf 7449468971)) (lf 14832803997) (lf 85771235328024)) (node (node (lf 7600842271574581133446) (lf 954865382295502906) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 105015911276699) (lf 16040730801) (lf 100062269456395)) (node (node (lf 120409073868947) (lf 134700107628564) (lf 120409073868947) (lf 120409073868947)) (lf 11953868503918561476612) (lf 3195139) (lf 119854821228568)) (node (node (lf 1335331) (lf 972868788104658982) (lf 1335331) (lf 1335331)) (lf 14698569923) (lf 3211591) (lf 116559775957036))) (node (node (node (lf 11074084997) (lf 14228062292) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 855785095410728998) (lf 35737416605737) (lf 35737416605737)) (lf 12986944728738600452128) (lf 85771235917852)) (node (node (lf 7674638256168252833928) (lf 8265123235300205346880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823216705591) (lf 2007219) (lf 119856096297046)) (node (node (lf 103914654638221) (lf 1103464382010146836) (lf 103914654638221) (lf 103914654638221)) (lf 14564335753) (lf 3195157) (lf 10469605404)) (node (node (lf 11544076450) (lf 6272559594774731063308) (lf 11544076450) (lf 11544076450)) (lf 47834326425623) (lf 3227993) (lf 837764095536480300))) (node (node (node (lf 221195) (lf 139653010145376) (lf 221195) (lf 221195)) (lf 12550856883) (lf 13134604253569890156580) (lf 12482723851)) (node (node (lf 83418980732527781374738436) (lf 123153356161100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 140200551866527) (lf 8121147447) (lf 954857684640038936)) (node (node (lf 6375596055) (lf 1103486373316771876) (lf 6375596055) (lf 6375596055)) (lf 100344827939107644646129676) (lf 3195173) (lf 94566053412904)) (node (node (lf 1333091880732508196) (lf 828753600296828940) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 15034163412) (lf 3539301) (lf 94564711579692))) (node (node (node (lf 647185) (lf 954863183272247350) (lf 647185) (lf 647185)) (lf 101717107859607) (lf 7315693645) (lf 15033171979)) (node (node (lf 18143619768341) (lf 119854821228630) (lf 18143619768341) (lf 18143619768341)) (lf 106115691323553) (lf 893021) (lf 100061329932312)) (node (node (lf 53330676293649) (lf 882782501905924108) (lf 53330676293649) (lf 53330676293649)) (lf 1712209) (lf 3359035) (lf 8053686312)) (node (node (lf 97318390292645) (lf 828752501456273430) (lf 97318390292645) (lf 97318390292645)) (lf 1810525) (lf 3506553) (lf 105565599039546)))) (node (node (node (node (lf 1335435) (lf 704588) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 855785095276511268) (lf 11879702695) (lf 11879702695)) (lf 69825498701915) (lf 1138712)) (node (node (lf 3288604689) (lf 1144016568390025274) (lf 3288604689) (lf 3288604689)) (lf 855787295844155546) (lf 974947) (lf 102263910350906)) (node (node (lf 8043618172539877081226) (lf 134701181370404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12027736546106338197510) (lf 3547567) (lf 10469310492)) (node (node (lf 3422904355) (lf 104465953783870) (lf 3422904355) (lf 3422904355)) (lf 102762974726248130400632900) (lf 3342663) (lf 11543543852))) (node (node (node (lf 11074183301) (lf 819286) (lf 11074183301) (lf 11074183301)) (node (lf 11879702701) (lf 936849888703545382) (lf 11879702701) (lf 11879702701)) (lf 123709890896033) (lf 1138728)) (node (node (lf 10134659219) (lf 1144019866924908608) (lf 10134659219) (lf 10134659219)) (lf 106115691405495) (lf 1859795) (lf 1144034161448697946)) (node (node (lf 8117288054694580748428) (lf 1103500665894404116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1663051) (lf 3227927) (lf 10469802012)) (node (node (lf 11544076420) (lf 7231790286609372577804) (lf 11544076420) (lf 11544076420)) (lf 53332287348821) (lf 3490139) (lf 8043645201829859950636))) (node (node (node (lf 1269899) (lf 983142) (lf 1269899) (lf 1269899)) (lf 12550824083) (lf 13208400242012121219142) (lf 622603)) (node (node (lf 116558702747794) (lf 139646433280076) (lf 116558702747794) (lf 116558702747794)) (lf 9371810785588751483038) (lf 7986798679) (lf 12214255640)) (node (node (lf 12819112095) (lf 134702523793446) (lf 12819112095) (lf 12819112095)) (lf 6376005711) (lf 3522857) (lf 622632)) (node (node (lf 11745468587) (lf 7969714097152671875092) (lf 11745468587) (lf 11745468587)) (lf 104576584825608357357961290) (lf 3309935) (lf 94566053871660))) (node (node (node (lf 1187975) (lf 981884781036519478) (lf 1187975) (lf 1187975)) (lf 9076653869361651826838) (lf 69826438291535) (lf 1138788)) (node (node (lf 1261056276323049494) (lf 139646433263702) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 869299194305118384) (lf 1810621) (lf 1008911876090232856)) (node (node (lf 123705863954589) (lf 747678911131074580) (lf 123705863954589) (lf 123705863954589)) (lf 1712335) (lf 3309887) (lf 116555078336552)) (node (node (lf 97318390243469) (lf 7305658333195195957270) (lf 97318390243469) (lf 97318390243469)) (lf 6241869853) (lf 3375485) (lf 119859250413626))))) (node (node (node (node (node (lf 548883) (lf 139650460008506) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 828755800259641370) (lf 1433647) (lf 1433647)) (lf 6241820701) (lf 3506557)) (node (node (lf 1433739) (lf 8043645209526441345082) (lf 1433739) (lf 1433739)) (lf 12886417590) (lf 1958095) (lf 17046757502)) (node (node (lf 87421711769747) (lf 119853613351002) (lf 87421711769747) (lf 87421711769747)) (lf 4765294659) (lf 14093884496544902529086) (lf 8053686296)) (node (node (lf 123708011454609) (lf 101165808287776) (lf 123708011454609) (lf 123708011454609)) (lf 5839167571) (lf 3440961) (lf 119853479051304))) (node (node (node (lf 7158066364012550996100) (lf 983116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 7674701308757696561188) (lf 16040452267) (lf 16040452267)) (lf 53332690051105) (lf 10469212171)) (node (node (lf 11879456909) (lf 1008911876090331200) (lf 11879456909) (lf 11879456909)) (lf 12953559213) (lf 811091) (lf 119856096297036)) (node (node (lf 18143888187405) (lf 134702926200894) (lf 18143888187405) (lf 18143888187405)) (lf 14564253833) (lf 3162383) (lf 6862963500321660567580)) (node (node (lf 11476983971) (lf 108860778725446) (lf 11476983971) (lf 11476983971)) (lf 9003002018649834406036) (lf 3244369) (lf 819749695282135084))) (node (node (node (lf 581639) (lf 14630551642) (lf 581639) (lf 581639)) (node (lf 12953460881) (lf 891817192172601406) (lf 12953460881) (lf 12953460881)) (lf 1013430876934635680) (lf 11543863340)) (node (node (lf 14161207443) (lf 8053768268) (lf 14161207443) (lf 14161207443)) (lf 106115691372703) (lf 958565) (lf 139647037456504)) (node (node (lf 2214846487) (lf 134702523744288) (lf 2214846487) (lf 2214846487)) (lf 14698504387) (lf 3293467) (lf 85768618475548)) (node (node (lf 88858040197222780681601030) (lf 666609716973174796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 66526426882073) (lf 3490145) (lf 94563771973676))) (node (node (node (lf 81000833945388945089052676) (lf 864791189785149494) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 11437512784544503578646) (lf 16040878251) (lf 1106006)) (node (node (lf 47832447000599) (lf 981901273710936148) (lf 47832447000599) (lf 47832447000599)) (lf 175926223028272) (lf 206716307161204) (lf 704536)) (node (node (lf 35736342749213) (lf 134704671424600) (lf 35736342749213) (lf 35736342749213)) (lf 7449731143) (lf 3391789) (lf 819240)) (node (node (lf 6862972516324592599178) (lf 828753600833699860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 121510733373595) (lf 3424627) (lf 116560447045686)))) (node (node (node (node (lf 1204357) (lf 119859653066816) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 738678306127511584) (lf 7449485359) (lf 7449485359)) (lf 14832853149) (lf 3408255)) (node (node (lf 1433759) (lf 102261292892218) (lf 1433759) (lf 1433759)) (lf 11585104751532957909034) (lf 17114718415) (lf 954863185889493046)) (node (node (lf 120407060603027) (lf 1144037459110953056) (lf 120407060603027) (lf 120407060603027)) (lf 13624729795) (lf 140204243271870) (lf 116556286296088)) (node (node (lf 8265006124671624773776) (lf 972867688593031204) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14698586323) (lf 3227973) (lf 102266124582956))) (node (node (node (lf 4630683653) (lf 123159530176596) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1071946878650400804) (lf 1450033) (lf 1450033)) (lf 53332287299617) (lf 954848892238331932)) (node (node (lf 14026940553) (lf 981890277923536960) (lf 14026940553) (lf 14026940553)) (lf 35738356244535) (lf 2023669) (lf 981901276328181844)) (node (node (lf 88521223397525) (lf 16442785886) (lf 88521223397525) (lf 88521223397525)) (lf 14564237449) (lf 3293455) (lf 100066027552796)) (node (node (lf 55528357437477) (lf 5903624713299868942348) (lf 55528357437477) (lf 55528357437477)) (lf 52232775721031) (lf 3490133) (lf 837764094462738476))) (node (node (node (lf 1630343) (lf 15033204832) (lf 1630343) (lf 1630343)) (lf 3691405331) (lf 1859747) (lf 12214255627)) (node (node (lf 1220629) (lf 119854821228620) (lf 1220629) (lf 1220629)) (lf 105015911309487) (lf 8523817079) (lf 11543085080)) (node (node (lf 4228112411) (lf 134700912590880) (lf 4228112411) (lf 4228112411)) (lf 59928551710789) (lf 3244321) (lf 1008892085149630492)) (node (node (lf 100067236438150) (lf 828747003226963980) (lf 100067236438150) (lf 100067236438150)) (lf 66526963769369) (lf 3424613) (lf 1144008871808434220))) (node (node (node (lf 702640716170477700) (lf 100062403854390) (lf 702640716170477700) (lf 702640716170477700)) (lf 105015777091751) (lf 15973761194) (lf 14630871130)) (node (node (lf 100065692762246) (lf 116555078467668) (lf 100065692762246) (lf 100065692762246)) (lf 106115691421873) (lf 1007707) (lf 835608)) (node (node (lf 53330676293661) (lf 134704133816400) (lf 53330676293661) (lf 53330676293661)) (lf 13893198023) (lf 3359031) (lf 5771984936)) (node (node (lf 59926403964941) (lf 7674755343157132083220) (lf 59926403964941) (lf 59926403964941)) (lf 120960977551514) (lf 3424633) (lf 12214632502)))) (node (node (node (node (lf 1204359) (lf 12885884992) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 101165807943712) (lf 7449468967) (lf 7449468967)) (lf 1008927827197329564) (lf 196615)) (node (node (lf 1187857) (lf 102261292974138) (lf 1187857) (lf 1187857)) (lf 105015911211163) (lf 1712305) (lf 100064887078966)) (node (node (lf 6862900449933387776138) (lf 134700241846294) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14295801989) (lf 3318163) (lf 123152013983768)) (node (node (lf 2617548835) (lf 91268592680998) (lf 2617548835) (lf 2617548835)) (lf 14698569875) (lf 3227975) (lf 11543429164))) (node (node (node (lf 10000375941) (lf 139652204838996) (lf 10000375941) (lf 10000375941)) (node (lf 35737416572945) (lf 882806693175001126) (lf 35737416572945) (lf 35737416572945)) (lf 12986944728738332016672) (lf 85770967646236)) (node (node (lf 1543675923) (lf 981890278594658368) (lf 1543675923) (lf 1543675923)) (lf 96111964126363120197550110) (lf 2023651) (lf 9328951382)) (node (node (lf 121506840682637) (lf 1103469879568367636) (lf 121506840682637) (lf 121506840682637)) (lf 1712265) (lf 3227925) (lf 116558702215196)) (node (node (lf 94569074278532) (lf 6493920523659648335884) (lf 94569074278532) (lf 94569074278532)) (lf 52232641372183) (lf 3359067) (lf 9371783753541599313964))) (node (node (node (lf 352267) (lf 835684) (lf 352267) (lf 352267)) (lf 12282388643) (lf 107598678076771388835266596) (lf 12886007872)) (node (node (lf 117108525670547) (lf 6845923404) (lf 117108525670547) (lf 117108525670547)) (lf 7084410014100092207262) (lf 8523800679) (lf 94563771711512)) (node (node (lf 6375858207) (lf 1103490771363348516) (lf 6375858207) (lf 6375858207)) (lf 100344827939109294114897932) (lf 3260711) (lf 12214255656)) (node (node (lf 162730942472230) (lf 882806691430170636) (lf 162730942472230) (lf 162730942472230)) (lf 1794139) (lf 3457383) (lf 981879283478380588))) (node (node (node (lf 647199) (lf 1008906378532274230) (lf 647199) (lf 647199)) (lf 7010591510958326464662) (lf 7315693613) (lf 15033524320)) (node (node (lf 48929945346069) (lf 123152013983830) (lf 48929945346069) (lf 48929945346069)) (lf 106115557171377) (lf 1711434936395595868) (lf 102261292744728)) (node (node (lf 87045020344130017658339344) (lf 909804099670196236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12396644407632502292496) (lf 3391803) (lf 139646433067048)) (node (node (lf 97318390292621) (lf 7010501420816051503126) (lf 97318390292621) (lf 97318390292621)) (lf 6510321755) (lf 3539321) (lf 12482871354)))) (node (node (node (node (lf 1597579) (lf 14630469708) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 936849888569327652) (lf 12819243183) (lf 12819243183)) (lf 69825498701911) (lf 116557561364504)) (node (node (lf 5436088337) (lf 1144016568390041658) (lf 5436088337) (lf 5436088337)) (lf 846779546229620890) (lf 974931) (lf 1144016568389681163)) (node (node (lf 1286173) (lf 134701315588134) (lf 1286173) (lf 1286173)) (lf 113263053914246) (lf 3383707) (lf 85767007567900)) (node (node (lf 11208532131) (lf 118759604944984) (lf 11208532131) (lf 11208532131)) (lf 102762974726248130400632852) (lf 3195211) (lf 11543560236))) (node (node (node (lf 13221666949) (lf 835670) (lf 13221666949) (lf 13221666949)) (node (lf 12953460911) (lf 972878685722574886) (lf 12953460911) (lf 12953460911)) (lf 123709823844560) (lf 102263909990440)) (node (node (lf 10403094675) (lf 981901273039798348) (lf 10403094675) (lf 10403094675)) (lf 106115691405487) (lf 1859763) (lf 123152013983751)) (node (node (lf 8117414157133615939732) (lf 972858891627593748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 99739700883462732043010058) (lf 3490073) (lf 10469818396)) (node (node (lf 1368103) (lf 7305577262904345001996) (lf 1368103) (lf 1368103)) (lf 66526426882133) (lf 3318163) (lf 8265006130714777223212))) (node (node (node (lf 1400971) (lf 17046683750) (lf 1400971) (lf 1400971)) (lf 1499191) (lf 13208400242012121219110) (lf 1138764)) (node (node (lf 116558232961156) (lf 139646433427532) (lf 116558232961156) (lf 116558232961156)) (lf 9371810785588483047582) (lf 7986798647) (lf 12482723864)) (node (node (lf 10671579287) (lf 101166210834470) (lf 10671579287) (lf 10671579287)) (lf 7449747535) (lf 3162411) (lf 14227767336)) (node (node (lf 11611234467) (lf 7010501419716539875348) (lf 11611234467) (lf 11611234467)) (lf 104576584825608357357961242) (lf 3342703) (lf 1144008871808630828))) (node (node (node (lf 1302673) (lf 1008906378800791606) (lf 1302673) (lf 1302673)) (lf 9076653868811560468630) (lf 69826438291503) (lf 1106022)) (node (node (lf 1269787) (lf 139646433280086) (lf 1269787) (lf 1269787)) (lf 869299194305118368) (lf 16376365244) (lf 116553870311448)) (node (node (lf 123708011454623) (lf 792714907404861460) (lf 123708011454623) (lf 123708011454623)) (lf 15101206735) (lf 3326271) (lf 116556286296104)) (node (node (lf 846773498580123812) (lf 855785094336987158) (lf 846773498580123812) (lf 846773498580123812)) (lf 6510321749) (lf 3391869) (lf 123157785346106))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885524544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 882806692369694746) (lf 3288719403) (lf 3288719403)) (lf 6241755165) (lf 3539325)) (node (node (lf 1695883) (lf 864793389747929146) (lf 1695883) (lf 1695883)) (lf 1573049) (lf 1958063) (lf 17046683659)) (node (node (lf 102815008792731) (lf 1144034160576069722) (lf 102815008792731) (lf 102815008792731)) (lf 5033730115) (lf 14093884496544902398014) (lf 116554004594712)) (node (node (lf 864779649745649808) (lf 891800696276959264) (lf 864779649745649808) (lf 864779649745649808)) (lf 6107603027) (lf 3522881) (lf 123152013983784))) (node (node (node (lf 1089541) (lf 17046683724) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 855774095462613028) (lf 12819226791) (lf 12819226791)) (lf 53332690018385) (lf 10470121500)) (node (node (lf 14026940557) (lf 105559827775552) (lf 14026940557) (lf 14026940557)) (lf 12953559197) (lf 811059) (lf 123154631229516)) (node (node (lf 10478164982626875818004) (lf 134703463071814) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1630345) (lf 3211535) (lf 774704902915325980)) (node (node (lf 12013854883) (lf 936859782294929482) (lf 12013854883) (lf 12013854883)) (lf 9002984002601856041108) (lf 3342673) (lf 819749696892747820))) (node (node (node (lf 1122439) (lf 14630568026) (lf 1122439) (lf 1122439)) (node (lf 864788446912544912) (lf 909834889216999492) (lf 864788446912544912) (lf 864788446912544912)) (lf 1859683) (lf 837764098019508268)) (node (node (lf 12013756563) (lf 139646433149004) (lf 12013756563) (lf 12013756563)) (lf 140200686117047) (lf 958549) (lf 10469212184)) (node (node (lf 4228128799) (lf 101165808181280) (lf 4228128799) (lf 4228128799)) (lf 981897982089117834) (lf 3391773) (lf 85769960652828)) (node (node (lf 88859811120685952352403462) (lf 8781316788803793485836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526963769429) (lf 3514795) (lf 981879282807177260))) (node (node (node (lf 95117487743109) (lf 8043645207327418089526) (lf 95117487743109) (lf 95117487743109)) (lf 11437512780695877238806) (lf 16040681643) (lf 704523)) (node (node (lf 84023517438318590189256710) (lf 981901275053113428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 175926223028256) (lf 1693419988264583256) (lf 14630469656)) (node (node (lf 35736342732825) (lf 16443179102) (lf 35736342732825) (lf 35736342732825)) (lf 7449862223) (lf 3457325) (lf 983080)) (node (node (lf 1417261) (lf 7453367392674450538516) (lf 1417261) (lf 1417261)) (lf 120410684874907) (lf 3252619) (lf 12214517814)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 8781388857392947822624) (lf 3154468903) (lf 3154468903)) (lf 15101305045) (lf 3441023)) (node (node (lf 1695903) (lf 102261427109946) (lf 1695903) (lf 1695903)) (lf 11585104751532957909018) (lf 1958097) (lf 100064886964278)) (node (node (lf 120409073885339) (lf 1144037459110969440) (lf 120409073885339) (lf 120409073885339)) (lf 1613893) (lf 17114775742) (lf 6711590936)) (node (node (lf 1008911880453079184) (lf 90169081053220) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14295916739) (lf 3342661) (lf 105564659515436))) (node (node (node (lf 9463472261) (lf 14227898452) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 828755801064947750) (lf 35737416622125) (lf 35737416622125)) (lf 12986944728738600517712) (lf 981870490002604060)) (node (node (lf 11879587985) (lf 1008911876090413120) (lf 11879587985) (lf 11879587985)) (lf 69823350956091) (lf 2007267) (lf 1008922874092453972)) (node (node (lf 88521223397517) (lf 1103463281961631756) (lf 88521223397517) (lf 88521223397517)) (lf 1613961) (lf 3326223) (lf 102265050841116)) (node (node (lf 10773096719422698307588) (lf 6051198665889813790732) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 52232775720983) (lf 3359063) (lf 8043618180232095678508))) (node (node (node (lf 79174032212100) (lf 15033221216) (lf 79174032212100) (lf 79174032212100)) (lf 3959840803) (lf 13134604257418382426180) (lf 12214951990)) (node (node (lf 46731190542357) (lf 123152013983820) (lf 46731190542357) (lf 46731190542357)) (lf 105015911309471) (lf 8121147495) (lf 864785690750451736)) (node (node (lf 6375596059) (lf 134702523777060) (lf 6375596059) (lf 6375596059)) (lf 42336231399437) (lf 3277089) (lf 94563100622888)) (node (node (lf 819750800901554310) (lf 7010456379322219577356) (lf 819750800901554310) (lf 819750800901554310)) (lf 12691792317210438565912) (lf 3457381) (lf 954857684774584364))) (node (node (node (lf 774698310208405636) (lf 954863182332723254) (lf 774698310208405636) (lf 774698310208405636)) (lf 105015777091735) (lf 15973564586) (lf 15033171975)) (node (node (lf 100066162565254) (lf 1144030862041186388) (lf 100066162565254) (lf 100066162565254)) (lf 106115691389105) (lf 1007675) (lf 983064)) (node (node (lf 35736342700049) (lf 134704670687320) (lf 35736342700049) (lf 35736342700049)) (lf 16040714443) (lf 3408183) (lf 123151745384488)) (node (node (lf 11068532857727317475340) (lf 828747003898052630) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 990912328639266970) (lf 3449251) (lf 12214796342)))) (node (node (node (node (lf 1335431) (lf 139650862661696) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 828753601907441700) (lf 7449600047) (lf 7449600047)) (lf 53332690034775) (lf 1105944)) (node (node (lf 2214731789) (lf 981886980059775034) (lf 2214731789) (lf 2214731789)) (lf 855787295844221098) (lf 15973613744) (lf 100064618807350)) (node (node (lf 8043492070650799079562) (lf 134700510281754) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 116561454579844) (lf 3449251) (lf 123153356161048)) (node (node (lf 2885984291) (lf 101166882029616) (lf 2885984291) (lf 2885984291)) (lf 1744981) (lf 3260743) (lf 119858310889516))) (node (node (node (lf 11074117765) (lf 14630469718) (lf 11074117765) (lf 11074117765)) (node (lf 11215841098488869093392) (lf 891813892429758502) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12986944727638820388896) (lf 1105960)) (node (node (lf 1812111379) (lf 981890278728876096) (lf 1812111379) (lf 1812111379)) (lf 96114251527134608588390430) (lf 2023635) (lf 9060679766)) (node (node (lf 121506572181645) (lf 1103472078591655956) (lf 121506572181645) (lf 121506572181645)) (lf 1777801) (lf 3162391) (lf 119857237147676)) (node (node (lf 11074289796) (lf 828743704692031500) (lf 11074289796) (lf 11074289796)) (lf 103367511432038939215151126) (lf 3391835) (lf 864785691555921964))) (node (node (node (lf 614411) (lf 983140) (lf 614411) (lf 614411)) (lf 12282388627) (lf 13134604257418382180388) (lf 12885426187)) (node (node (lf 117108525670533) (lf 8053882956) (lf 117108525670533) (lf 117108525670533)) (lf 9371810785588751548590) (lf 8523800663) (lf 94564711235608)) (node (node (lf 10805829787) (lf 1103500666968145956) (lf 10805829787) (lf 10805829787)) (lf 1695823) (lf 3309863) (lf 12482723880)) (node (node (lf 1400875) (lf 7674737324360576057356) (lf 1400875) (lf 1400875)) (lf 52233044189211) (lf 3260783) (lf 1008900881242652716))) (node (node (node (lf 81605370723245044590002182) (lf 100062269718582) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 9076653869361651925158) (lf 7315497005) (lf 1106020)) (node (node (lf 48930482233367) (lf 123153356161110) (lf 48930482233367) (lf 48930482233367)) (lf 106115557171361) (lf 2007261) (lf 105558888153112)) (node (node (lf 87046200935750735069642768) (lf 936825697434468364) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1513254010252525584) (lf 3522875) (lf 116554004594728)) (node (node (lf 103915460059301) (lf 738672808569372694) (lf 103915460059301) (lf 103915460059301)) (lf 6241869909) (lf 3187075) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 15033172044) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 972878685588357156) (lf 16040468655) (lf 16040468655)) (lf 69825364451415) (lf 9060401176)) (node (node (lf 5436219409) (lf 1144016568390189114) (lf 5436219409) (lf 5436219409)) (lf 12953559227) (lf 974899) (lf 105562176946240)) (node (node (lf 18143888236565) (lf 134701584023594) (lf 18143888236565) (lf 18143888236565)) (lf 13356277897) (lf 3195149) (lf 954848888546983964)) (node (node (lf 11476967587) (lf 12349145182) (lf 11476967587) (lf 11476967587)) (lf 102762974726246480931749908) (lf 3391821) (lf 11543707692))) (node (node (node (lf 13221798021) (lf 983126) (lf 13221798021) (lf 13221798021)) (node (lf 106114751766673) (lf 101166210596902) (lf 106114751766673) (lf 106114751766673)) (lf 123709823844512) (lf 9060679720)) (node (node (lf 14161191059) (lf 1008922871206674508) (lf 14161191059) (lf 14161191059)) (lf 106115691405471) (lf 1728691) (lf 123154631262304)) (node (node (lf 8117414157133615939724) (lf 1103472078725873686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12175202411205714526218) (lf 3162395) (lf 10469965852)) (node (node (lf 30239321546787) (lf 7453151215494289850380) (lf 30239321546787) (lf 30239321546787)) (lf 48934106603545) (lf 3375457) (lf 864785693166534700))) (node (node (node (lf 1663115) (lf 17046683768) (lf 1663115) (lf 1663115)) (lf 34638307581975) (lf 13208400238163494748198) (lf 14228185172)) (node (node (lf 954848892909928580) (lf 1008922871206690900) (lf 954848892909928580) (lf 954848892909928580)) (lf 9371806279240076607646) (lf 7986667575) (lf 12885426200)) (node (node (lf 12819095707) (lf 134703329247300) (lf 12819095707) (lf 12819095707)) (lf 5302214727) (lf 3195179) (lf 704552)) (node (node (lf 12550774955) (lf 7453223277486374420500) (lf 12550774955) (lf 12550774955)) (lf 104576584825608357357895706) (lf 3482023) (lf 102266795671606))) (node (node (node (lf 1433745) (lf 100062404050998) (lf 1433745) (lf 1433745)) (lf 12886417590) (lf 1648378493358686254) (lf 1106040)) (node (node (lf 50031738724379) (lf 139646433427542) (lf 50031738724379) (lf 50031738724379)) (lf 869299194305052832) (lf 2089087) (lf 5771984920)) (node (node (lf 106113677893777) (lf 101165002981396) (lf 106113677893777) (lf 106113677893777)) (lf 1843409) (lf 3350935) (lf 1144030862041055272)) (node (node (lf 846773498580123788) (lf 891813891356016662) (lf 846773498580123788) (lf 846773498580123788)) (lf 6510321741) (lf 3416479) (lf 12483067962))))) (node (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 828752502127362080) (lf 3288719399) (lf 3288719399)) (lf 15101305051) (lf 3359103)) (node (node (lf 1302663) (lf 102260353368122) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 17114718415) (lf 837769595577647158)) (node (node (lf 120407194837147) (lf 1144034160576233562) (lf 120407194837147) (lf 120407194837147)) (lf 5033746499) (lf 140204310388927) (lf 1008922871206674456)) (node (node (lf 1008894837821505680) (lf 87970057797664) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6107619411) (lf 3547567) (lf 139646433263656))) (node (node (node (lf 1409392645) (lf 14227783764) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 891802892481642532) (lf 16040452263) (lf 16040452263)) (lf 53332690018337) (lf 819740903416971292)) (node (node (lf 10805715081) (lf 105561169952832) (lf 10805715081) (lf 10805715081)) (lf 12684992669) (lf 679987) (lf 9328951372)) (node (node (lf 10478164982626875817996) (lf 134704134160464) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 14027366537) (lf 3244303) (lf 7822194192156302082076)) (node (node (lf 15235080355) (lf 5534689831825006821388) (lf 15235080355) (lf 15235080355)) (lf 9003002017000365523092) (lf 3391829) (lf 7084387488397454164012))) (node (node (node (lf 1237127) (lf 14630715482) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 107764488323140) (lf 1466419) (lf 1466419)) (lf 6913040483) (lf 981879282806915079)) (node (node (lf 14161240211) (lf 1008926169741606988) (lf 14161240211) (lf 14161240211)) (lf 140200686117039) (lf 2007253) (lf 327704)) (node (node (lf 6375612447) (lf 1103496268653133856) (lf 6375612447) (lf 6375612447)) (lf 44535388921925) (lf 3522845) (lf 954848890963263516)) (node (node (lf 95668720124038) (lf 5682272791614206427148) (lf 95668720124038) (lf 95668720124038)) (lf 53332287332377) (lf 3375461) (lf 1008900880974053420))) (node (node (node (lf 95118293082253) (lf 100061330112566) (lf 95118293082253) (lf 95118293082253)) (lf 11437512784544503480342) (lf 15235375275) (lf 14630838362)) (node (node (lf 819742003734659206) (lf 1008922871475208276) (lf 819742003734659206) (lf 819742003734659206)) (lf 1441187619047604256) (lf 206716307144792) (lf 15033171992)) (node (node (lf 53328528777241) (lf 1103500669115629636) (lf 53328528777241) (lf 53328528777241)) (lf 14027448523) (lf 3178801) (lf 17046683688)) (node (node (lf 26941055131685) (lf 7674728321559367811092) (lf 26941055131685) (lf 26941055131685)) (lf 120960977617098) (lf 3375481) (lf 119858981978166)))) (node (node (node (node (lf 1597573) (lf 12885721152) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 828753601639006240) (lf 4228243499) (lf 4228243499)) (lf 15101304989) (lf 3539327)) (node (node (lf 1695919) (lf 8043735281518988918842) (lf 1695919) (lf 1695919)) (lf 11585104751532957843482) (lf 1958065) (lf 981884783653765174)) (node (node (lf 120409073901723) (lf 1144037459111116896) (lf 120409073901723) (lf 120409073901723)) (lf 55531042086981) (lf 17114710206) (lf 8053768216)) (node (node (lf 1008911880453062800) (lf 101166210940966) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14295916691) (lf 3162439) (lf 11543347244))) (node (node (node (lf 10000343173) (lf 14227914836) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622121) (lf 828759099599880230) (lf 35737416622121) (lf 35737416622121)) (lf 12986944728738600517664) (lf 1008892087766876188)) (node (node (lf 14027071633) (lf 105559827857472) (lf 14027071633) (lf 14027071633)) (lf 69823350956087) (lf 2007251) (lf 116557561495636)) (node (node (lf 121506840682651) (lf 134702523580428) (lf 121506840682651) (lf 121506840682651)) (lf 1777873) (lf 3178773) (lf 105563585773596)) (node (node (lf 94569074278532) (lf 6124985642184786214924) (lf 94569074278532) (lf 94569074278532)) (lf 48934106488855) (lf 3178841) (lf 837764095402262572))) (node (node (node (lf 106507) (lf 15033368672) (lf 106507) (lf 106507)) (lf 3959840787) (lf 13134604257418382426148) (lf 12483354682)) (node (node (lf 10182728842672787832836) (lf 123152148201548) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 140200551866551) (lf 8121147479) (lf 94563100622872)) (node (node (lf 4228112407) (lf 101166076616740) (lf 4228112407) (lf 4228112407)) (lf 44535388872717) (lf 3326241) (lf 94564711235624)) (node (node (lf 26940786663461) (lf 828752500785184780) (lf 26940786663461) (lf 26940786663461)) (lf 15101272277) (lf 3506533) (lf 954857685714108460))) (node (node (node (lf 774704907479523466) (lf 8265096208204882935862) (lf 774704907479523466) (lf 774704907479523466)) (lf 135802505339063) (lf 15168258218) (lf 15033491552)) (node (node (lf 819742003734659206) (lf 119853479051350) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115691389089) (lf 1007725) (lf 17046683672)) (node (node (lf 53330676293657) (lf 666609719791747084) (lf 53330676293657) (lf 53330676293657)) (lf 16040714439) (lf 3522871) (lf 6711509032)) (node (node (lf 11068532859376786243596) (lf 828750302432985110) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 120410617757850) (lf 3473785) (lf 139650191573046)))) (node (node (node (node (lf 1204363) (lf 14227767372) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 747687704405524516) (lf 11879702699) (lf 11879702699)) (lf 53332690034767) (lf 196619)) (node (node (lf 5435957261) (lf 1008908577824047162) (lf 5435957261) (lf 5435957261)) (lf 855787295844221082) (lf 1007735) (lf 981886979388424203)) (node (node (lf 8043618172539944263818) (lf 134700912934944) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12027664488512300269574) (lf 3514795) (lf 139646433427480)) (node (node (lf 2886000675) (lf 972874285662797872) (lf 2886000675) (lf 2886000675)) (lf 48933972254741) (lf 3293511) (lf 123156845821996))) (node (node (node (lf 13221601413) (lf 15033172054) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783085) (lf 909828290939273254) (lf 106114751783085) (lf 106114751783085)) (lf 123709890961569) (lf 327691)) (node (node (lf 1812127763) (lf 1008911876358930496) (lf 1812127763) (lf 1812127763)) (lf 96114251522628260181950494) (lf 2023603) (lf 119855828107354)) (node (node (lf 6936696433977169445004) (lf 134702523645972) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 972891882010476680) (lf 3211543) (lf 123155772080156)) (node (node (lf 94569074278532) (lf 7010429357724455305228) (lf 94569074278532) (lf 94569074278532)) (lf 1777753) (lf 3440987) (lf 864785692227010604))) (node (node (node (lf 1155211) (lf 17046683748) (lf 1155211) (lf 1155211)) (lf 12550824099) (lf 61029808136231) (lf 622599)) (node (node (lf 85771907383428) (lf 139646433263692) (lf 85771907383428) (lf 85771907383428)) (lf 9371810785588751548574) (lf 8523800631) (lf 1144008871808172056)) (node (node (lf 10805829783) (lf 134701181026340) (lf 10805829783) (lf 10805829783)) (lf 5436465223) (lf 3457321) (lf 12885426216)) (node (node (lf 10994466657705893576714) (lf 6051225691885624573972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 52232909840411) (lf 3285391) (lf 9371954890327439704108))) (node (node (node (lf 1187979) (lf 100063611895862) (lf 1187979) (lf 1187979)) (lf 9076653869361651925142) (lf 1957999) (lf 819211)) (node (node (lf 10330573015638421454868) (lf 6845923414) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106115288670369) (lf 2007229) (lf 981890277923356696)) (node (node (lf 106113677910173) (lf 738671711876317204) (lf 106113677910173) (lf 106113677910173)) (lf 1513262256791076880) (lf 3277119) (lf 116554944118824)) (node (node (lf 95119232770189) (lf 828753600967917590) (lf 95119232770189) (lf 95119232770189)) (lf 6241869901) (lf 3219847) (lf 12482953274)))) (node (node (node (node (lf 1597587) (lf 819276) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 101166076379172) (lf 11745452199) (lf 11745452199)) (lf 1843297) (lf 9060679704)) (node (node (lf 9731940489) (lf 105558888251456) (lf 9731940489) (lf 9731940489)) (lf 12685107373) (lf 1007715) (lf 116557561364556)) (node (node (lf 51129505521691) (lf 134701986676784) (lf 51129505521691) (lf 51129505521691)) (lf 14027382921) (lf 3244301) (lf 85769960357916)) (node (node (lf 12013838499) (lf 909834885995774020) (lf 12013838499) (lf 12013838499)) (lf 102762974726248130400518164) (lf 3178833) (lf 139649520484396))) (node (node (node (lf 188423) (lf 17046683734) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 1071957877524906022) (lf 12953460909) (lf 12953460909)) (lf 123709823778976) (lf 11543830572)) (node (node (lf 10403111059) (lf 116554944118860) (lf 10403111059) (lf 10403111059)) (lf 140200686117051) (lf 1108019663920054450) (lf 139647305891940)) (node (node (lf 8117414155484147122316) (lf 134702523662358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13893198019) (lf 3195163) (lf 139648446742556)) (node (node (lf 56628540153895) (lf 7674512144379207122956) (lf 56628540153895) (lf 56628540153895)) (lf 66526963769431) (lf 3408225) (lf 9371810775139363586092))) (node (node (node (lf 1155085) (lf 7084387493895012302902) (lf 1155085) (lf 1155085)) (lf 11437260579116744491030) (lf 13208400242012120989734) (lf 14227767307)) (node (node (lf 116558702747780) (lf 116556286312532) (lf 116558702747780) (lf 116558702747780)) (lf 1581121) (lf 17114783927) (lf 622616)) (node (node (lf 12819095703) (lf 134703463465030) (lf 12819095703) (lf 12819095703)) (lf 6375989323) (lf 3260715) (lf 14630469672)) (node (node (lf 12550791339) (lf 738671709057744916) (lf 12550791339) (lf 12550791339)) (lf 104576584816600607743361050) (lf 3359091) (lf 105565330604086))) (node (node (node (lf 1695889) (lf 1144014369366933558) (lf 1695889) (lf 1695889)) (lf 12886417590) (lf 1648386740299874350) (lf 983051)) (node (node (lf 85231410240267290920763402) (lf 1008926170010091610) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 869298094524989600) (lf 69826438225983) (lf 123151745384472)) (node (node (lf 123705863938193) (lf 720658412878430230) (lf 123705863938193) (lf 123705863938193)) (lf 1712273) (lf 3375425) (lf 6711590952)) (node (node (lf 846771849111306380) (lf 972878684648833046) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510321693) (lf 3441021) (lf 12483084346))))))
set_option maxRecDepth 524288 in
private def p17111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bde20884fa95eb036c208813c95e729a40ab800b01d12bc610d80ad05e20912577c03300d92bb62458508837306e4005818e95d712042364ae585b20b6c1508ae48a53011c2944ae982b20612573c2db15cb094414d4ae3854e07fa570c2bd01212b7e18183169543120c0484a9b869e018a54bc42b02e92a2e052813500d529ce2918aa094b70e5c0684609806a01aa302c031031d180e016806a88a729b422941b7803a06da2fec1970ad308142b445fb806a029403545f789e6161417245f5829a148a098c131026613ea2f6c20503ce06542b4c56903ad1796017818e84f318042e1842c84e709cc25b82788aab155418c451b89d2146a2a9c2130aa514461ac85108bc7010c54d42d789d20b5a2eec03914e5176e2748a968bb313a454543dd89d60f721ecc4eb07b11146261845088a7130c22941c38082070a0ebc05303ad040602881008633010c18c433d80aa0cf218bc043062d071602081c481cb00fc072433b80aa0cea031c04f00c50e7e262839e873b13141ce439b898a0e6a271c4c109c514062748500851713b414543df89d60f7a1edc4eb07b5175e2758a5a851f13b4147428d89da0a32273c4c109cd0e6626283988a0713a4281445589861152226c4c30899113e261844e8b9717b42f145c58bda172a2d8c5fd0bf516762fe859c8ac717f42b145458bfa15122c3c5e50b6114ce2f285328a4717d429145858b0e16122bac5870ae915662c385588a8f161c2a345c38b8a170a2dcc5c50b7116ae2e285aa8ba717742e945cd8bba1732254c609095115f62be85da8b4b15f42d2458d8afa16322ddc5bb0bb115362eb854c8b1317dc2c445518bee1542279c60509e5180630184f28bf717ec27945ff8c0213ca2efc5ff09e512a62ef84a8958f13ac563450589d214121a2c05d0689073602481cc839301240e441cb8092072a0f1c05b03c50e8e26383a281df011c077406f80ae01ba074c04701d10ea626383a8874b131c1d243a1898e0e821d3c4c7074d045602c81148227016408941738a9605ca54ec04715392b7622480228acb17742b24139854607ea09bc13909f204da073c04702ae039a11ac1cf04690c6e025831a8abf120428745418abe15022bcc5bb0af114f62fa853c95b7007c18a4ad983362b5e11381c78092071a294c157012101d62948074809b00b4022804c95ab00c45344a59806229d2073c0e700162962170c2e102e52b4e2cf83768b3717dc2cd4ad180b6085c0484acf84820242553c075154e0392566c04904320242296c52d00e92a8e27f82b694cf10a453345238a4601d22f0c5fd0bc212a22bbc23f05f914462148376856b13fc15a414b8bae15da002c00500ea2a8c28840eb808e03aa07fc14b00a203fa2c5c5e50b152b2e0ce81fc9593011c0ab80e88b3315f42cc40ff856603fc2bc85bb0a851496292807494cf01d41bb8a670a452b1e1f98387082a0f6a562c41512152b0e55881d10aae17ba558c4c115612b0611882e8957f0ab417145738bfa15ca2afc5d70abd2af61db843c957701140178a58957316942be85208b0717ac2c14ab789c62ad627985e90bfa17ea2abc5dd0aad02e602380b901d5145e28b85aa956717042174ab18996138a2dac5fd0b6917ae2f685ea8a5714ac03a4aaf86fa110a2d3c5fd0b4d141626a841b0a09181e3048607151d06e6023815f0371154e02085290aa601d423c81c48abb075c03a8aa30ab9156e2fa855a9537065c22b81c484db057c13680ed808e03b22b8c6090ae101b602b806c8ad315742b482348a3b17dc28e4a5f895213cc52f85de8a37146c28245c789522a6c2e34aad805a00bc09f45278a4e01d22c9c5e50b2515562aa85bb0b2d15a62fb856895570174554c367012114e62f28538954f14e42f285268a6b17d429a4aa58bae1502035c05700d514fe2fb853e8b1f17d42c74aa38bee1492550c54902e9045e02c8116953f01ec122404d813e013254ec0b901cd14c62fb8530953718242ef45138a2615520dcc26d01cd06c60d8800d0371046602c80bf02312a6603d807d05b92a5e265850314af295c2704a958a06146e303851b0bf317e42794a59814e01322b7c05902310b5e2658a5885ab0b5c04582d48a3314642b741a5834a069c25f45178a2e17c2549c4c709f52a461ff8167085d2a3e2658a8294ff29fc2b845158bd614542c182e2951b08ac1714a8b89ae1412544c2e504c62a1e2bf856b8c1215aa542c16b05c92a0e27485049503038c13145e38bc612a22d4c5ed0b5114ee28b853a8b6718242d94a7f8c12179a2d6c6090b5908ee121823b012129f626e83c101c60ed253dc2a509f529e6270842d0b8317ac2f685c094ef135c1578260833f067c0ce829a94eb0114054804c94cb0c2c5324a7381ae00740da4a71853e0a6a537c2a309f529b627985cb0bda17fa218c419086129ae0538157030d29a6053818f808a01320c5c079010e062a0c4c18f00f60622533c5f50b3d299602e836b068910e621c84fa94c713cc17185fb0bfa1602272c4d107961392530c2a709f5297e30485f894bb1304271844f0bd217262fe85c894b70fcc1ed4a5989c6140c52bc5e714ab18243034a538982133c1e184e494a3130426884e4949f0e341c78022949b13b412482ab0515292e1f984eb082a0e1c1ec4a49837e0742270c4c109c1) (ReplayFast.packedGroup 6 0x1602880b702920012543c3bd07820f0c4744a5788e2113231cc4cd088e18e4271450194ae140252fc51509cd280e25a84bd04f527b60a883b301c90f561ea810093a7103c27d49cb8246025403149a581b624424cbc12d00d525d626784e08d7f181c55846bd8026001c26380da8d7326941a689748d67043412882968d630fd45b844a989c212a42f346af8026001c27d82a501ad18f60df863c8c6718cc0b5869c8d5b111c22646ab89961402354c2ad151d1a4e0438079031a1a4a2bac4730ae91a9e151823f05fd1a4e02286928d4b0e0c1cc46a3839e265a34fc99b01ea2602349c69312fa011c022869981e22602349c045130516f65a085bc8c870afc14e82fc8c7f190c30a463b8c7618fa347c40b09f51a361f183448d172a1c172468982b603a2343c41107411a0618483448cf3054c10a8aa28ceb00fc0a8852a8ac3075c2b0857d08f919ce0b7817f09cd19ae07d828c8c9b0a745a146458dd21ce4066882c8c871884066865c8c7719d40d586348c7317a42e4844c8c630a7427d462f881e10fa316c4df058a1432315c159168d18a6577813a8c4f0fcc20c83d88c4b002c56d41ef88e606ac11881ee83d30abc17240ef9392006614080ef0d0e020c00c81cd0c7607a40df869883d3191402b800900b6006451689d103d206cc50a4611880603345b740ef81de1a022bac1ab08a9139602e805908160faa0f5cb49085d03be27682810982190c272861101de2d7c31381eb0d16100c34684cf162113ce2f484e083d72dac34780fd00ae016434489ca81df03bc140864309ca1844312862903d62dac33541eb8982020c02b805b003201641fc80fd049213b450189cb13da07ac2798575051a09740e68a008c532dac316863109a21304276862907ee2ada312c64309ca0a04308862b0c4a017402b80590c5e1a7c03089cb01fa1a4a317c64309ca0a04308862b0c4a100c12484d1098213b402e805700b60164236846f08ee12e422283ed0c9a11d403089cb090217e407e8b670d722954281462b8c861394308862f080e0fc412484d1098213b431584c10502017402b800900b600642378445036619340308639139d18ae02e805b0c6218ac316838508de111452f464d8d4e1a7c52f83850d4518be140862f0d4a018435680570036002435e8315061e274a30dc5ab073118464e3867289cb190c33c864d0c362dac26084ed0d4218b430883f309ca17a42d8863188e618c2350c411054a2a4a30dc64d00ba016430d83f107f60fcc349c3eb0d55186e20f84ed0c360f14349461b8c3611cc3574693898213b452885e90d7e16c233cc643098213b41ff86930cf22d7c34585f916d616cc34780fd158e1a3233cc69307fe190c26084ed0d6611cc2d885e90cf229441df86a88cf3190c26083ff09da1acc23985b10bd213cc2ba824916d619e414680fd14a20efc358467996d60aa433c80fd0d4119e61548b6b0cf21a862af8b668cf30aa4077864307fe130427686b308e617e42d9808300ae006402c8ac7039a19e403086a08d6713441ff84c109da1afc2d885e909c20efc35946bf88ea1a9a349c3ff0c861304276805d00b60f145bc84d109c217a42f385b114aa11cc575846d0d7e1a4c5bdc4770a052de61e283ff09822d7c2d885e909c2133c346468980c21a225bbc40716e92dce02b800900b600640da81fe939b0f3c1d049c98546015c02d823f03f9271e152805700b22dca349c69305621afa33cc9c7139209744e64187880e061a31cc639035619e25bac05d00b20faa5b9c40f030204f230dc4c10c361a2c3568ab509c91a9e23986a696e30e141cd4b6b80ba01642048b6a8cc3189430c80cd0cc12a0626e8a8096df0e0c1de839a96db0ff42ef4af580ae005c004805915ea04da5b5c38b07d903be040801701dd2da62ff85cd08992d9e35c82b10d1d2d96004801903692d8e131851909c52d8627685b095d7017402d8aea8a3314642f94b5f88e61a4a544c4d104920aac54445cb8b9618322d4c5a90bbd2cde59b839896bb13e417f4b5b890212525acc21f16af068c0e3419b8336071a5aac0ad05ee09125a9c0a303e601b25a8c19d03c52d3e0ac821b05e20b4a303c6070bcd099e1a483471371097e12f849d04cd2d361eb833a969700e406d4b498b86180252dc02b14b52d1e02d822101212a9e01f8aa6968b0574149822105a52d0e15c825105292d0652a8500967f111c2274b3d87060ee41cd4b3b881a13ea06fc40d0741036606f800b01b12ce61c583a0966f16ac3004b3588320fcc2174b3388120e2c1d144a38b4e172422684a307310d46200830f06a12cc61c583a6965f0ab41474b2d88360efc2174b2b83ba29c2594c3b708752c9e15084fa964b12c427d4b2385520a5a590c40b021a0fa258fc5c109c12c7620c83dc8b5316a41cd4b1b8996138258cc5890b412c5e0b78434960f0ffc5834acf84722b3a58ac29f09f50f7e1fa83de82f31224243809102f20e0421f4b13891202420bfc58305c905e60bf817901212c461dd8b08961f07742354b0d83ba0a52585c23f0929142e15484810a152c2655a84e0960f01440278b0582d6049a581cac70b6e2c062f584e087bf0e141ef4aff80ae02840484afd801606ba57dc03700d52be62078140822f02ec0aa812b0225031e0898117018e0f9a56ec44b15b9)) (q (ReplayFast.packedGroup 6 0x2f4a11bc23d046e0242625c3f70bbd3126203843e988f0f3c21e4c45870e03f41ed4c4383063102589c17f09c5121e2438b129747086c5d144898912143a620c2c9058e02425c2c06717092b9613784be80230a8402c805b0102020c5728010980f027c0364841980e210261fc2ad0a352cde1fa8b3695f30a940c08af8932b09644ca4c0587fa2dc24cac411132a008a5e5c1550add2d2e0a0813d01762d2a4c1c0230212301245ec3cb1179085e2428217092921de5e5887710511a664c1869912f930f615089d29877079c1714c398f2210043c74c3787fa2142615c1591856063261ac05900b60a6a619c2ad181d30c6156828c886b0fec21a4c25850a2622085c10b184909160478244842f085c10e846a985f085c0f148b5837e22d254fc08b153d091603f8244953700a454d4c2d891e11aa5fec15d0add2bf600e8afc97db11fc2be857a920302cc07248f1847e0802144c2810d4d083e5f688f10836240207fc20f01fd040e11281c681ff0a2407f40c9820604ec0ab80c8979f0ab417248e597aa2f3c472499581a604245fe4989932a2622615c07d00f60b6212ac46f090a078a129c25304a92656615899484ab09540114c2b839e263a083c10707d130a6156828a89af132c26b4c2788160f9a53bc1bf14ed30961c983e898170a146054c2389c62ac45c1455b855a0b5a2a4c55b0a912b8615d8ae08f9b103c53746d3854e019c11e81fc8da31b441dd83c90da51b463e683c30da130860c0840f087927fe07189fe983f086c16d4c1d855e0b8a43bc3f7102d16ce2d985f889af135426b887682f3103c0bc850897ab0e145ea48f38e260f0c479470d877e0f2c3864b7189822dc2591c0e3128103fe05a80fe96030e142f485e70b6a295459183da8c0f132c303460d8a0a2c0430649ef82de038c4f74b03877e2c0a60dcab906e53066200881c982f0c3c41145bd8b7a10ba60ac1bf08b52c0e2678b028187030c0754ab589822ad2298c5310b2116ce2d983da98270e1c20a8a7c84d709ac14a4c11883a2302470c3fd07f6205a463c16f05d122ee46388e107fa0fcc45d48e1917a0fdc4704c0f84620b8a008c05900223012606c2590529302e07482728fcb134426787e49813302437383c3106d30261e583bf0dc52ff61508bfd052e056409d496d898225b2603c3fd07e6206a602c2970532016c12c4c0380b2016c14c4af580ee02040c68af484b3095c12c80229803016402b813e97ff1384431c4d1099e218a5fec13b027e02840c64bfb857e14325fcc17d05f92fde20d83bf0a012cde2758b3697eb106c548412587fe04925f9c4730c712e6620c8b9897e30abc2824bef814612525f6c41d083223d2420c81d07ee21025f5c84307e6212a584c4c116112fa65a08ae697cf12ec14a4be597ca0ff41ff874297cb2334202874a97c7242c1fe88d697c305ac0f44bdf97be2074202873697bf0ff41ff873097bb207c202873897b710241c5803d00720e9a591ca8f01f62c8a5ecc22b0a2b14542714bd788ee08ac24a4bd5870e237a5e9c4730b61186e30d85ce97a313e4207811505352f3e1c188f0979b0fd420088c897970fd4200881a966f0e1459b4bc9861e128a5e3c41d11e5231e1fa840107f6231a573c11515ce0a625e2c3b313850e7e1cf85ce9787111c2668a5c97830aa45464b37898a2cda5dfc16b02ca1b9a5dec4cd09c52eee20084030e612ee61b88bb788ee12525dac30f14ad17162ef85c514ad2ece202881697630a8408683e9095e13ea5d7c29d04a20ae414b45f782d617da582c22b03f5151e1dd883685cf151c2c2816b053e29c414a80fb05522c14173805f045607f21cfc5ab073d2e1e1b38b86975b11c431c4bab859e2ea626f850c83d7106c0f54ae7822a2b9a5b3cb670a192e9e12882cd05292e96536844e974708a424a4ba1830a10fa5cfc4d5083a146a5cec08d05b52e6e24d8a82963f2c7c2174b99883623ba580c4cb16012e5e26084c310a9045e08b843c972b0aac5bf4b93855e2dfa5b8c4cf16e1140e26b82af0a050e761ce8b918b56173a5c7c15b017e04524a5c4e912952e3620c86be9717003c0da4b89895613ea5c3c36d09292e1611e82008b83170427346078c0e13825c1c4cf107d2e0626584d510792dfe0bf8a5096fb1304262883096f30554048494b8b6217a4558412582d60492362c16f0d891c161df870492932524212842b12952ad627484cb161125b655a84e68fdf132c26887ee92932524214896c96e30efc5844b6b878a0f1c3764673879619ca0c3c155030d2a6e04b8a9a963b0fcc58e4511813614422f1c2110bc50b5e26082d688630fcc21849cd881a27325a4c4091691272e01389ca8d1302fc34445d9855e176259ec3fb167906e605481b8951700cc5454b67896e0a5228bc51714a52d7e1e7843a8c5f06043174b49821a2bba5a3c5c5089d037e1e780de8c6f06ac31b40df8716037a5a1c1ab08e62cfa10cc21903952d0600e800b036910ce0b08432963302940374b11881a0e8a301c09f0c0506ce0ce81b295df0e2c1f445018996140256dc7190e4206ac39c4187825e061c08a4ac7815a06140c682451547103c5304a9383ba07ea2c4c219038d0ef61a78029012e0d5c18183bd15be16442c985890b460c441e38372877b0d3c0148097077a0f041888b1906e5) (ReplayFast.packedGroup 6 0xcb44e089b9060626d456a8a69135a00941998193039e26fc1ab809d0c6600142c885971352154428981c304b609744db819505de2d144d841c5835a271411381c7001a29a20d6c477035a269c0e283191365071619689b906c608d456f85970a26029c52c818f135a00342c4892d135e084c22b8193038a26d412e82f7136e086c0ac8ac686330cb44dc823506c60cd44e0833315be26fc2c9809d0b4615520d6c319138a029c0ab892d0ac226cc5348009035a023c56382f7136906b60228acd15a226bc0d689b08ac327141b18235065a26e418183170b26168c19a809d138215561bb8425138508d65e28af3134d079e0f38234842308442b04319866626fa0dcc3ab138506b619689b9064a0ccc4dd858d08ae0c0c2aa832d1372014c109804108ae178c1b1830304b6039c4d589b5037226dc19983190b3226fa0cac19503ce06b24f3caed01211b5636a870188ea1c024dec47308e21f2a4b2c4710d9d239e1e483cb11cd218615782ad10c1257614f8a70820f102c083426784ce279a4a1c94313d60d344df4943869e0d1c4de4837847e30d411f8285106e0cd44b14837906e250c6008947159224fc1d68964927b255449e895d12a520de11f8c35066a058411f883686df0dbc56b8021063520de27a828512c62abc41b4c5987a2258a4aec3af128d24be142892e867b0a144ae43158b360cf206ec03d062900ee01d80dc95730edc27a843b106f2ae441b4c018016090411f8c589573131c55c83b9077e20c255ccab91801257e4af83b312c9316e1b7831a98b3063c61a4ab98776213a1bacab906e930d6142892094ff000c18b4a7194e2057414a40c5818a044a1cdc38307760e6a528ca5114fe2932571c05700b62b8a588c3cf162117de14e8c3487b70ffc2fb42d3870e0f6a041c2511869020602d805904a229c200cc0830102006416949fb80ba016c23745998b3227ea62bc0ef0533016c02c829d053107ce14f81f304360a6c0ae809098ab077414f8a9303fe028c0354c17899a1baa5b5cc17106120de263882716d620da629c761109606ac3cb41f983f206c2628c58f0b5d25864b083bd12bd3006263882a92d7077432645c78b8e11324a3c4c70dc620f41e4882688570edc4a48947084e10ac4b54b1389a22c4a330c0cb09ea13dc2638c010cc1305626d8c14960b0aac52682e303aa2c12603c06704012e1e2638aef854e2bda554c2bf05f1128e25184f2952f0ac426884a70a322ac2253c1bf094d29f6263840909f51aae20c86aa9487101c2078114942713e40fe4a11805a301a4fec2b104920a2a1d3c411074d27ee0a2809b0a59275626d81bf18992676620850c932706ac42a49878fd606ac3c440b7816e04024c2c2a5027925fe17584fa851b0924146458d86b60d8c4ea45218b1a148210fc09b152d068e0d1821f039900be01780da8d870dac185831a8d83101c1f446b7844e072a306c3bf0c191ad6206837d16bd172e2e58a828d3b2e1c24184688d2b0d0c1f3468387f216c233dc4c1080a252a2bbc2a30aed19be0aa8059015e2aa2333c155022506960d281c88c7b0d8456f463386ae0ebc56f462186ba0c1c18b461f872e0c4222dc0a506ce01ac007834484cb1204235426388122bba025c04b0cc5022616282808097185402584dd1326022407182650cfa294c2f3856b0a1a2fec154864f0492098a132c25b0cde021c03c818d0cf5012e4c9804b0c5a1922025c2650c2a19bc0438079031a011c022865302de25fc0b7804b008a0ecc4c242658c2a264c337808700f20114324862d0ca606340b789868113022422d80890d6a19bc1e0861e831712d4590408984ca188404480870d3a19bc03c861f031a05bc1428a128113188435a86210cde1b0c26f82650d8212d413e86950cde105435b8089010e012c02480470c7a27f451a825d13f60b4c59086330316284231ec049008e0ecc31e89f68c430994329899d0cde12d453e864914a217a42f985730b0a31443418663082a199c310866b8552157a310c6211642102c32783e9049219aa310ca850c4127ee025804713f60ecc5214c518cde106c3314a7d89be314433149f987fa16c2174c09d05d10e26059838907692676132804513f209fc4ce49f993f2021c13280490026181c1548c0a93f3198c4fc84df0d0527e6337826500f2021c0c686150cf709fc33d49ef821a268e15082968cf7011c32989ef0c911876525845f867211a222dc66f077e0f2c30e43b189da2dc2132c6630cde0ec44c9867d077e132427085ef0bce174c2b5845f18a6137c324867b0992099412f84a50552143c23b845a88bf132433d84df0c920ecc4d183bf09c2179c2b585ef0ba6117c15482bf0c9e129e124826088bf143c23b845e8763264c26f86490cc6012c024804718a60ec44fc80e30c290ec6337867d1326314c26f86490cc60efc26484e10bce15ac53e84a70762099253ec663099219f433783bf1326137c32484e10bce16b453e861498a7137c324867b134706fc31a49938cde198c02580450d06106c4d1866f0cc61a0c20d867d077e314c33786630d06106c02480451325314e33d84570a01314620d86828d871b0c20d86b4963f0fec1e28b1e989f0ca41d34c4d84920aac1304b0d853e2c325f3cb0f03ba2f9a549c29f1525042e205810a9673102459c4bd38986))) (q (q (ReplayFast.packedGroup 6 0x1c4ca4693800e2b8212cc00704b118ae003862a8cfb001c5674653800e2bfa11dc0070475024600380908047001c011463f800e293a31dc481161e12cc284461b835e2c3a24dcb1917de01ba1f5c2a5081612041f54179854a102c0bc84fa87d312042af8509096a12cc26f83e9168a09920bcc00716ee12bc255810702f10fae27d84ab0a110e0e24085090706157c25a84df04ca2d1436040c7818e0faa1cac401061e0e5424c849b0c36295a279c83509e518d60ea8264876b001c28682c9133a08dc1da44c585460bfa230c29f136d0f3600389af0d2a008a1c1c407097212cc1f384610a11089e3358a84835f001c56e40f7976a2e4411340db857e157a03ccbfb096a0afc287829d16ce101c23283e680972f2c0a04049879a25c2023c3c301ed01161c184c4800f001c31a401588e2128a009c1cf1235001e025804706fa004c151823f0e0a001c32986a5002a18bc31f4007808e0a8c03c8007081e01ac0a140158092011433e8979039e25ea009c0070026036c06b8015035e0df431d867d138218fa06dc04700f2004c00381811376036c0368af8873f0f24066839e8cfb01144bb4663880e13ea32ec4091661194e00a80070369193e15086b28c930d5c18b461587a60d122e2c2ab18762932023c285008d128e2758c4a82e70efc0b9439588e2128a0bfc471088e1712043c4710bc1011e30a8653010e01e402380450026001c324839501b61a6434981850cfa193c0228047000e004c1ca80db0d320584024817e8c9f011c022800700260e5406d80f30d3210dc0b0866301c624fc5448b270c9d192632e867d0ca6011c4e186490e0e198a324c047008a1a7c024804702ff1924331827314a60aa40bf49c3879e012a254c383095127062068b5e937f103421d49bb881a311a4dcc4bd135e078414d49b7964a2caa02cc05916f126d627a843a9367142416e4319879e10341d4430386320c0a4d8c4bf135f0e4c1c8802286b70d6c1bb49ad84360db458749ab806a06d244ec4e909da22724d4c197041a075a4d3c44b03b611aa2fac29f03ba07f2148c0510be903160ae8291018926865e3890a91ab1d9c3ecc1ab0f3d094e1298ae4826f04dc0a0840b17f90e7e200830f073e2ed23e4c7c911aa11d43ec47c988e611c43e4499f88e611c43c7499b890214224cbc4eb09da1fe24c1c0fd12952606156858292fb287452081cf1475181e20c860692eb0db41a242d997460b622c1c2e50b062ac24b7c6ed0e7a0334418449d8ae21274618494b85560a32496c16b179d22f61e488bc921f212c39c816b101d181e1568606920f03ec1f4487f8562141226ec4d709ba21fa478c20f120d20d62388834844b054c112442d82de10b231ec2a517f10f560a683d482b70a945c24139847e04e200dc3ab0c79004600d80108233056c08c46fb814a2bea35ec2a113051abe2038bd08d4b1af4357401180120042300c4cb170516e615188f08b4b102c5d84533836206d40ce8a1289b7028457d44a78142265a15ac2a1054e30ba112c2150569072e11281ca89470ff418783c509450f661e585c1152109e63008b370b7209e41ec442d979e160c37d40f781c603da1dac17d05fd0e2626d84a682e72acc4ba4143847e169447840cf8706133c1e283fb09c22c7c2f485e70be2169c2d685c307361a941da8389085a00ac0a180f1019e026c299817288672c2c2bb83710865237e1248a808b670fe407e85b291bb05945e7483588022f223e9c4c112951c562238c148e0f0f0c4ff44918a1e124417e45178806033428b839a8e0b131c59d425d85460972227c5c90b4e113c2788b6e8e072bb44ce46ff86fa0f422aec0530ab9073611281cc8b53111c5da44c5898a16a2319c4d10bc3130455b4521853a2aa2188c4ed04921782014c029062214840314445888a12645bd846a81f300fc07c4423855a2ad458d86070be6108c31946fb87962c6a319c585179d178e1df89748b7b0ab428245af8476070a2d2c1b1159606d22c3cadd08dd0f364d08349133d01ce050806e80e30f342d785870b1e152c18b807300e205d22ccc361084e0eac18b8c5107990d2e1b3834484f30d1c1a582788b2f0d7c5a6413b827a00cc09d4591807200d409f458d8bbe127c2264589854629f22b0c4190b79155623a84710fa51546107890e8a4f077414f81fe8a27210c3af879516862112288c48515410f1e24f8a5c8773133c41a40f789ce03dc29d85f08733007c00780d686332a1c18c83c90796237218cca8711ea2a1c1e388de86070c0c38a870b07721c3a079c99b130203cc4be43038606151c3834303878a1c1213ac6fb0dfe0f14381425d847e0be2068c53301a108d61dd822787060c3c20083988437077423742078542071e2638af6838b12ec2598274804b026401241c3854a0bf2002c00512dd00961058526800b0cb44dc8333137e00144d58325004a270a0dcc509096611a20d6c147038d00964dd83351382009428841938b4a1442073c0ad0a5100961ab85a30b2606e456f4005864a26ec0d689c5043606b44e2800506ae12344df4005865a26e40e289af035a2714012823515be00142cb89a70a26039c12d82070326070c0e7821b891e26ca103cad51359071e1ac8a66832b01140548090804b080c102820713622d5c4d74005838a26bc1038043066a) (ReplayFast.packedGroup 6 0x103453d896487831ddc4fe83c110df2ac42f488e109d22f4a1e0c9fd10de0f02417c821061e20ba437cab10bd217245a184e910de2f4a3bbc8570f321ddc3508ad48eef1e6426584e913d62f742f0476f97be2f4a38dc833104a0e5442843c1956217a42d3871b054a103c1e0875b0eb220d411a894709f50f063b7877708020f0238dc71b07812b5e1e78b390d6e2f4a4b2c99f12c92b5640f84750fa6207c200882c93fb267c4fe4a5f861e11524fecc390fa527ae23a881e92cb1f4c39084050f1d0af61528ab285770aa415e82bb0bb6295c5db470186fa18ba17dcc5705f605ec11d46d58daa1c044b2499d958a212a47bc2a50d1d23ce3e088f3078a2b1446648f388e223da469c2a90456297a14bc25113d60a5a22fc47708bd1d3e26f899a84e719345d78b5904e5012e208800b01aa012a036c06d0e9d18a60c0840f054a18a2139cb8f04e51d3e0c0840f11e6267234ac1e10d2912461bd84908e9b1f942f046a3830614421e4cc55006e149a1cfc40907d109ae5ac826a85632d643514261879213ca108c39f0792126427941bd85622ac42f3856b0bd215cc16b86bf06ca132c54b824913fa09840de821108ea234a10bc99f042d0f0626584e9156217842f4821717a611c43a6425587822fd210bc74f08ea1dba0f1c01f003a0954235834b042e078a44cc04d113125761be8494913329640fe475186d2143a38fc71f0ee201843a848978902295c24a488f92ba04522b6c5b10ada2752444c4d104922d8a24fc07d04720884538417f861e05fa0e4c2c70592069e52b8b0a834707240d181a704c9044e164811288a7130c229439d893e0e723a0c885112e05ac3a044a186da14221cec4eb09da128444c8889073a223a4f2c3130cb91126235846d08920d12019cc550066149a388c711052d26f64de89e48687008c1a1858695a311cc39249438902250c4cd8495096630bc132494393360d2c4a146b187361ac2567c49911e12b1623884730f8d279646b84750fb523262aa88c8932311c423987b4873b0c3c1ce8bb492f3041c04842db852a0b6c14a815d05350fb623a874287230434205839106860fb245fc08f17391f0645f847108e61f0245fc7cf08ea22fa4a1c4b304a91c0623987008c7f12e44fd863e920b231443382af113d23c62618ba484ab0954234448b8916143a44cc4eb09da22522a8cac5120910562768898841f083c2a888f1082a23f2133c94304ce27920e7c977039e25e24c5c13705f9124635984908e2f10145e947118d1209ca387c70f0e22107438b48f5881a29ba46fc46b08da01740d7451989c2146446f46a393221a8c4c547498e1e23d40b38748930b1b7c1fb86e48e4f1c9c20287c08d6f1adc202898490db21b44b6458d89c617a42f585c90b192b26276863294f313b42f041ff877613ca02bc05b00ae07fa483c3fd0bc11cd6571867d180e024235bc73107ee1cd2092c9070249151e2a38827077e20aa10cc2190d6e1252362c6c703561b2a2e5ca950bc103b653c885081d7301442540c9977e1b12060c0eb01da03040644019857e00621cac3c507290d6e04e835a89bb133c26e43c7892e0f1a062c4b701891636261858c8ac313a42e542e787fe0b9a277c3f30ac107ce02b81f2878f13bc1e341e7840a079a35ecc030d791b163628736930b0fe440d40c5897a03143604443876e110c18148f38302103c57c80bb13091ac635888ee8e1b1c34479486f9042100441745b3870e10742d9486d90da2b24437486d878a0efc4364acd86d226ca1d4c31300720ea24d0cb99134121f626884cd10f92b261dd88728427084c0d648e78c8a0e6a471cbcd117e0fdc471488b91221004445470991ce1c22470c8e1183220aa55bc8d7080223b2559c28105f11cce03e807b00fe05f416e85ae8e3b2eec5d987328e371c74201871a94e329c40fd4aaf898e2c52555c0a103f90316062850c9553225c1fe888a800b03640024aa1853e25740fd81fd09622a8c3044a95901a0ff44024a91899e133441d4a89899e209a3b4c0350072050238ec769080a1c7238dc4010e352a1e206808d17412a062708b1b170529e63fd82ad1019151e1e2854694e318240fe4713855a2e7a384c713078a1c224fcc47113f1066e5ac819b03f501b6005806c91ef11d43cc48eb91ee242459e88ea9343268447f46298c522612534c4b907cd050e151814294cf210455a4a5d986e209252bc37906fe0242529c2cb059a02424d5c1fb135607f2527c37b0121290641b8a9e943b132c1f9841914f1033e20d80ce942713b45e949ff86820f9a4f5c68904f50b3e167864e93cf0aa430649c589d22a524e1c2c3012126e60b5841b02e526de14f8be69363140c5eb8c1c935f11c43e9428d856215c414680fb04c525ce0c081c28d732d842f4450b88222c9a17fc50b0ce50b161548672822f10341c58b33022e1b02024c0490d720d1c1a7897280330b1400c86b28097012c09f40898386022417f499d8ade2612345c2ab02de1a2c46f49958486121c2874007800e26e202cc00700b125c600389b084a7001c1294703800e1c0a2c3c0070b0d16be00385ae8a23001c288493f800e2aaa48dc00713cd07ce00381f28e0f001c4ce46bd800e303211bc007046d1ace0038c408d4b001c621466f800e19ba243c007090d1a7e00386bc8d2b)) (q (ReplayFast.packedGroup 6 0x20143c78189961a2f045494129822e003439888050fe61b7c0b28980824b01840f74117822e03245d581250e3a11c45ef86b7071604a431c821682530c344e64125801a079c23887d30e7e20541c4830d025213ac24b884909c610241c5865d0bd227340658545024a214208bc189022e1c720c4c18908e20e24186830f04660884276822e84431cb416a849704410b562f084cf0fed08ce3fa84ed1512178208bcbdf0d6e0f3c08b422f95221782110c4e3132e17a4204838b0cba15144e680cb024a1fea0f3c4710e3a1f4c110838883130034238872f0fe2101427685e1099e2022064c0c903120cfc175800d0e3a2f7c35b87e109a2138c2f385f30b0a079c1c1882483cf0a3415787f3181e00cc3c74189867e0bac06481e70fc2134427185e90be616141178233152608ac247818905c508ce3c7899f06a508be2b9800d05f60e0c1ce41e785d6209400680c904fa0cfc17584cb15621f4c2f485e70be6267c2b98a550ad616143f082af0bb2140c60e82e50e62196432b8365045608cc11781631526148c3f982d50ace293462681e714310cfe175800d10090bae00682eb067e2f7c1c186b6867f0bac20280c9074a1c7435b872b0e7e2ac415785e70be60a342c2872d181e00cc39042eb88e203241c4830f0aea06ac3e9800d04fa0ed431982eb09da068c4ad81bf105e0cfc3cd42eb88e20bac3ec803310650ed64c387e300661f74276874c874b00341d284050e5d0e961d284d1019211c40068575071217840d5830f09da1e3440380330fe10e9600687de84ff075461440c98eb2003406484050e310326238875707120c3418787530eb618cc275875f071627340644189855226da064c18904fe03244a2439d900a1f8440e873109a205ac2718b130be60abc2c2822710490e6e1df8818871313042c68499092e2da219fc0330ffd0bee40287e10e621fcc4c1881a85d7130440187ef0e7e0bac27141c1838215a2179c4ed11e10a661f68728842f2084202873a84271c9c20084030e4907ce1fa8b0083c70a8c1da41b98986171a0d6c07b154104de03f8a86826b026c0d640eb96ea0f32051c0a303e5017e25a8c26801b017c316805f0532003411f89c902b60af416484870391003602f8481001900fe40f80eb1071003617d805f05322bac1f586a11176157c15482c9058e0afc0e5889705da2d3c24987e50a12003425580cb153a25fc1ce8135007e04dc10b85e0826f1f9409b81ab05e500fe5108a07139e27c450a8a1b143e026c027803f042504de3f2870909c217a42f385a70ad60e22006c2c915d608ec15f83eb054a06e4284833f0966250c13281e3001a2d4c09b43898e121ac447588710712224217dc05f0532271c0c082a50c5e0e04248429980be0a64158c48113920724287429980be18b402f829901b62f7c15882170eaa2b243a942b18532017c5ef82b101b6267c17d8353835615d217dc78909a20bea175c4050d710a6617582990eaa0d4c3a984d105521d7436383c30a310d4e2af805e85d71f9402f82b1133e0a6417582fa85e71e243c5879b0f261e44124844705e50bae240871d0e0a2574175855e85f717842ba84ed03561e2a14cc29900bd0ac602f862d0562017c06d8be50f32207c3f587fd08ea2b22179c4c1077612a214cc29d057e0a6431682f3132a023414082fa85e70a0429042b180be120424d8799103e1ce403082b10e0a18b43f587630902068c429895d037e0bcc4e842b180be18b43f2883917ba20b41dd84e10bd2169c4734289938e103c4ff8978846b238c2f0403383ba31541e480330016003c32e82110976223c5954211843626b41a2405f80be08d442b882504220a244288395106610442638a6e85131c041084221861e20ca108c05f10ae209411a873f04222144202847105120884401428989da2dc441f421180be08d439f882510ae1bbc10883c11065088611f8a9282532e0c2f040cf892a2a2c19783a480bf08d41cd81290442046c16f8b8700be205c40e80cf103109863558bb91439017e11a839b02522e1c09c823f152608842dc805f02b627242658289009a09841ca875b0dc20f2c158851102ee0b0c0e142b1892a0cbc158426190560984373428988e2238455885e714aa17a42ce82bd05520b5c23b849506e20d4c18788270fc620ac43f87f4844304e411f82a3051225cc11082c30e6a0dec3174129825216ac5ef8589135e1cc440e881b08320f6436f41298b562f7c55885e90a8a26bc3988817103a16e402f81290dbd16ae1e0871d156217a42d389af0e62205c36f861110310e6e11a839b098e16ac2088a6e8b570e6c39c83c110961624421841907b21ba21e0c4c711e90e6e16f882d0736046c1e0884b019e20e21e0c7010737207c4168401156217a42d38645073620e2094c0cd02ce04a2144c181051108d63bb83c1137a1d9c41287d9046a21441fe8575878e2b3c2f0423587821ddc11a89eb0eee0f043b387d9078e20944de84c10e7e10145368b3f10b508d63b388330f3e209418785750b9e16ac11a883e87830f043bb89650e2e1a8455885e909d21dba38bc3c1098e103453d871693d70a9438247178eee0f044b28ab10bd21724274871713d61d6238bcab10bd2172427487170e3227ae2ba830d15ad259655885eb09d213043c7847112ca2db43cb4965898e) (ReplayFast.packedGroup 6 0xb7c0d080f1020628ac0a78705041d053e06c896f13c103c64a88a1909f60f8c5c782f7141228941a2839901e21c3a0a5c4950cde0bf2081c28704b6040c10a83650cf213fc5f64103842a0a1c12d895709f60f8c5c789f5029e0acc2bd857d02060d8c5328a26820709443618102828b04bc326819f08ca119c4b581b10c5a07845d782b9053a094416f825b00fe02341aa869d06d60d040068273022a068417b800b031e0f341078a2b028a2892097c64d033e1194233896b0362077c0f082510bee2ebc15c829d05be096c08281c506aa1a741b58367001a18bc0d0812f044a05145158a2902962832112ca09144a288c0a5c429109d05161438215020617540a582b3044a05145054103842a11fc23e84ff144e040c22b8a16825f2d54097894d0c6107162d7817d0121067e12885f7175e0ae40e28105033e120c288823b0c79067e14e864d03c2094408182b904d611a4259819e838b0a7432681e104a2040c15c82970966067c0e24297853a1934128896b0362077c2fb8baf057211a42418297021e29f411d809105fa029c1e44297853a09444b5862d0bee0ae414b82b9053a120c32681df175e016424782fc879b06c438283c981b200341e0c96f034225da14bc1b104860bf40de80a7001a083c4c681a183421d92135c2b9053a094438841a193261e720cfc29d04a209ac14b4139853a077411f81390bea26ac5a08275006a06840cf8587135a1a321dac2a917b226aa0a0c29f03ba2b9a09ec9890d9102ee2bb82a3073500be0a0813d017600ba078c9db01e227ca1d2c3a5134223e20d9c5910365086e59584bb043509fe252827f088907c60f881b083df17a42f385b514aa07ba1b0c5350b1e0ecc1b08a7f13d90e9e46b8869055e22921d2c9a10aa10e8e33386c0873f313c1d1439d946a0d8451e420d876e30841814197832e08342ae410396b2040c14a439b955629c21bdc4c313f10b9e0ee8b0d05ce0aa4307850486f313a427687b286a71d7c0d5879483d713a40f5431381fa211a0b3c70b11d2059c3a340d581aa0c4c1d3433f81aa279217dc4c3080205fa175c251161904de1bd813685cb2f6c01f42bd883a311215dc1db01d5012e034804a834f14440d34299896a266a075c40b021603aa13ac021171504ee45e8274800f04342058b210276001a110c2210d3d01b6314806d0add0a2e051828b001a08cc5b2823f057a0b1c1648896851b0b2416386b3123612cc34e428b81460a2c5c382328517028c152823316e608fc00682bd05520a2c146829908ee0b5c38d429996820a945b9823f1616269c1bc81b513561a4c03480390c56262a146c73303ba1b4a145cb41054a2dcc11f840f03022a8c3b484af095a06d40a1869d0042269c0ed8067090a161c1448344846706c4006418983520622110c1e10d79085e140825c83df1aac22f8626837b05ec35141b7877e1bf20b4c1dd05cd028e0db80a302d20e720dbc0a302d220143f084d109c617cc2c285e714aa17bc2ab803f035220841be89b10eb22094524822b16b505a6051816917be00fc0d483c70fc2134427185e917a61e3c15185ef0ba615cc11f81b7104a2d6c2fd85f503fa1fcc0ea82490cd60a2a0dbc81d073608fc410865b0fc21d6438a8a9708ee1fcc15d89b682d305a405187e110422ef44cf85ef0ba60df43ac8b0b08ee1c520b4c03f03522f0c10b8574825306dc06b40a3814610142388117807e06a42ba40a388e2028a064cbdf0bc1028e01f81a917861cea01fc0c9103e028c064811717ca00fc41c884b077e2dc455a8128807f003406482eb022e028c01f823309d213ac42b839f1085045e0648bdd0192045c05187d31072133c2f0812989da215c5d587fc822f045c17d8405001a032405187eb10ae0e0c42184eb0c65045e17d84050fa6028e05184750192003408b812902d206f412880c9044200cc5498b0d0e12234a0dec7bd0c7622e20b4c00d019209440b48ab10be616140c484f101920a643ea89b90fa105a645787bd116e279c58641298192045c006880f0252032439c816905c904a63fe82ad03dd045e051812905d503161df8b9481470bac23a80c9018a028c08b800d019221f439c81bd02d20a32172c8390bc6212a0dec87d037a0a3638684e083df20e4306884a837b218427e85e70be61fac52a8585150607a44d0828d0e8105a62f9858510ae089c425411780661e62062c00d01920bac11980a388ea0bac17d8117019206f442b816903de0314051416990fa138c2f985850bce15ac2f485730fd61ff41558a4d189a0b94171819702d215a40df8852837b045c0de829f045d06f6064887d09c617cc2c285e70ad617a42b9811710c20b94171816102d21fac3fe8b05189a13e455e80c914a206f42fe42fb81921ce2175c00d0192203a16ac4e9082908ce3f5890f0e122dfc5c982a90abe215a117ca9303de20dc33141ef8146315425d800f042104a6064873908ea045c11787fd0dd21d3c0b2898110ad045e3cc80c9822e04a40f780c883cf1034557412983ce045c0068731025200cc402878f156217cc2c286df02ca2b043ac41e78e3a079a117c2510145079e08b80c903ce07ba051c52718aa2cac5868a930146002c0ae8115148626b41a08a6884432eac4de41ef8e9e20920f3c117019200343e98ab108e617cc2c2812904a2)))) (q (q (q (ReplayFast.packedGroup 6 0x18b437780c301a21b92061c28b016a18b437786db09da030c145862d0dde2ac42f885c30c322c2c06b82c30582295a06bcb0b06e2269c11f82a30c3215dc0b080af086226ac37381d902f6293a068c5890dc21b7c20089ae81872ac42f4861908ee0b5c1548577037a1b9c1bd86de81831b7c1fe898507061b9a05fc6eb0dda2ac42f484cb0d9611cc27485e117e60c3436f837b0802261437380df0dc102e637686df08e21bac5d68bc3061e06a4370803f1692261423887d30dd902d6078828a81671bb436e802d05ad02ae247850e8153134c26c88fc8137101404bc4750bbd0256122869c8127235442b40718d8a1ba2036c0b901860302002c96f000901ae4d9806d096a0a22031c17105d210d202ec38503dd00de0df8002805b0aa415782ad0db20bac36d402b80d207f2014c40b025d009e3ae81ab0f25006e207803e8007263c192898f0006283c57980d713c6009c4fb80b3003628dc51a830706ba02ac51e89ed062a14da013c9f7003628dc51a8027147200a4519834d13a2263c06b89e30166006c51b835d0006283c055802d0c06129c198811b140228ec0a483af14b60394297402993ee009c51c8a35005227444c78a3d02a2053c4c7832b14760ebc06b89e30166006c51b835d00aa02ac02e8aa6805327dc0138a390006283c4ac81310df5009e00d8a370006283c1a4834713a228cc01b84db094e046c500814901ae278c059801b146e009c29b853f02020f5c51e402781ae278c0598a350156009a001ca3d00d628e4214809b003628dc1af80d713c6000c51a8029146600ac182834706e6263c2d183230b16187c51d40298006052c51a400380d6000c4e88a3d1472051c00d8a370156024c183806314660ca451d83ab0c9216542a68029043d018e00d8a37060e28f40358a390852026c1af834706e6263c2d180630b261922035c2151476006c51b818f146628f44c780d713c60e5c18280ab063e166451a4063947a035c1d5813d01510176249848d030d00a608d8afa8007035c4f181230005009e4f68a3c8037006c19a898e8037263c00d8027063a28ca013c05d0236006c185836b004e280451e814d01ae278c05a8a3b0156296c297853d0205006e00d89d1131e00b4049806b147a28ec51a898f01ae278c0138a01016a02ac08d819f065a28ca013ca3d004e28e400d89d1147602ac212802900ba04b45078147013605d40c9854e80bb006c02e89d08053006c01489d0804f006c4e880270053046c02e4027804e0f9400d89d10052041c02ec603131d00a601380d71666024c00d89d11476278c49f80290df61824519803f072e1d1a014c0270036274451e8a3b00ba04b40858a0f028e00a44c78203005a284401181e503b206444d38a2d03ae15240e24029884e035c4f180ab06020c241858a33146a0e5c1d58070804f006c4e88a3d06ce28ec06b89e30156116c3408a65068a04b45198a350602283c1cb85988037009c507801b1479009e4c78029063e00a418e8a3306d628ec06b89e31472000c1a7811b0242280401389f7147a025c1ac83ad043900a61998a351476035c4f180ab1472000c04b811b0242280401389f7147a10941ab836115a5009e0aa8a6b017e290c21d401b931e035c4f18a3b015602540a38123084e000c0ba83270a9628cc2c9801b0409000e51c809701ae278c01380ab00c628ec09a8a33072e2a6c014851f00060342031c98f00c60c8c51a40639472035c4f1802706ae0514519834f00c5087602780d713c602ac04980b302a22a9c48082030a6e016428e89cb141d0856198898e838b02ac10e8229145e07145184205863e28d20e2c09905c1067e00d853114b504f61d9813c831f0c9c4c74187947e082c517414f812e0c9c51c40e58b1e14d418b800301c9035e4c780930bc902ae4c780ab066628e205ec0d901ae02f41d040ab815601344c741458656263a055c0ab146604d6196898e80c7025c1ba8062823310dc06e40ab931e274419a832514760ef451a4029869e00a2054ca3b065628cc50089e3023a28f4198832314720e7404d8429015201344e840a9869e306c54d4093812602ac51c8a3d0852061a049ca3d029e28d40c789d1030e013c02180ab147204d404980ab14720d644c780a9145e08241028a31145a05142d185a10b26166c2328a37060e0d24310859706760ecc50083d313ee0a4c08c41458156071451c4093947e067c0278043015628e41ac809304160d6c2cf8523052205440a241c581260dda0cfca2f0152263a0c7c09f131d061e50780a7131d053e192898e82970c744c740ab8156263a0a2ca01027b1a244fb412f821a1182088c2a7040207ec03482ba81e704441a140dd888226fc21d840f01ba04bc24180d9007e101c27c81450296015c247820107360c94050822316b2194c294817b050a03cc09e414b8876101c22089bf081e0374097814501b200fc19283c0828b120c06c803f09f20cdc4b780a70c06063c247800b001e08040c383450342275c13389df13ba0f5c465412f8876110420784db137e036406e803f09f2123c100832d07810376247843b081e13e44df844104ea06c406e839b033a06d40188c5b066d043e17587fc8207185408040f192d606c400681450c9a077c5d7829d0572067c232814b04a217dc11d810f0c5a04bc4b581b103c2) (ReplayFast.packedGroup 6 0xa3c0b082a90aee190404d865881c7014402a865f07be19a2036c66907f2188a025c16f1669008e25c838f07160e340a582110096008a031c7f30f1e00a440d4047808e018c071828b100a0a2c09d880680c7038c023828b00c60efc1e186f880c70a2c02380a30172018c5c387b480c70a2c0238bff0182179c2d680a301c6011c14580b900da018c08187a10f72304c366410381460a2c03185e90b6a179c0718047022e219408186f6822f2c0c08b8a4a8207028c14580630b5a038c0238c13101501b623880a30822038c023828b01723014276885f0f4e00b4153828300da2c8a071c28b008e218c05180b90f6e22b444f847107fa040c4558029110213b4071410389d6011c14588ad113e0ff4238886301c71bd41e58b0880c70a8457a8102808f011c03180b7840e028a023c063014602e402380b7170e1eaa05bc047016e13b4071887306f61bc42f483cb09cd038e27680b708e2134448380c0808f02dc238804709da301406040478fba1fec05b83fd08e2028c031828b0172011c3d887fb08220a9c141802d00da038c4a08b70808f178c2f385ad01462eb4186802d02de304c02380cb0cba2e1c3d640b780c6061c0c487f3177a179c2b585e9088e1334051811b017202dc5c387a2816f15cc26082ab149a252c6268311111226a41c38541016d061e0c381899182219c44382ab0ce61bf20c3c88d10d6233c345802c8277133c0ff406391c2028c05c806308e20e24187818709d604ec3c88029105104ee2388389061e04ea0c3c8e10c6621b209dc7e514f21fd2031c0b90276139c2f485e70be217cc2b585c30b0a061c06087e5102e1f843f980631041061e0c380b90c761e3a0c3c8250276139c2f38a5501821f845f88818822f03ec19c821a80bb0a9c01488a10832017425d81f280c715cc1558c4d13aa293403181c105c5044623b81610456269c064c2a7081604443b480ea8173032405c81870e7e032408b80b90312063c46c83fd032217a450982071135040e19f8391021a040c12c829a8323178c47d418f8312032405c890c8313032408b80b908e613040c48825177a17a42f58a1310062d2425188488313032405c8a5c8193032400681e50361032606484cb09d211cc2e540c98996138c2f38a5508e613a42f080c901820ff43f9811f8846108435440c9899613a423980c908e6045c060811f1692299a08fc11f0fa5045e05c886f0e3502e606084731812139c2f485f30b9215cc2c28117031223841fe80b9040e1fcc4108b3f0b8a1f8401684df05fd02e605c8a948313302427385e91426045c239896d09d6125c0c487f90542206c27981c71051062605c811708160fa208bc47317be045a0c3c1870352046c01f418788e615d41ff80c083070b044e1417f960e188a0bdc14b036905e611f839b0d4d05d6189880082e306a422941558502078a0a8cacb0401052e010844b02a1016e02d814a82a3076c0a540bb847e02ea0a7c1b500ad052e235897508dd052634c802c822b04543b24145807a00c419b407780f601f403b8243112d04f60bb81c2826b24dc27d413382662d72098c4d709ba23f2097c0d9009a2aec0174027804e20e2096c04d0c0a0802091c201006214ca090c1190929047e1e583fd036d04560e7897a822710640f9410b8eb6033438c402b854e00aa025c2a70095023e046808e8153133405440b7829202da081c05b0d2903b6261817e81cb0a944c540df89d616ca047c08f1599035e223830f03710346156827e818f095c4d540c396820452060c0a5109e0244145884a81230294048884a814b2134035c80d017e079433680c110a2134c4278c230bd2179c2f9857314aa15ac2c2806b0fd2140c2ec847708f202943fd8bcf157e293462681470132065a052c0bf03ba26dc587884b117e12e40518b21089101ae03580a5109501ae060884f184617cc2c285e714aa17a42b984c110a213a4406866d0ce2030c16b8a8f08ee11e423d80c70ff62f3c55f85b1028e08ac04c8075154a01ac0ea8c29051e093c08f83d480d702fc4d3884b13562f0c153806a818f02fc128884b03122f0a061c0bf05520bac07640c18e9e068c06040bf817e213a060c7e90ec209f401b40bf8f2e030442680bf1095030623a881c81232074238884f0c5a2144426867b01221cdc18786a1105502fe6298bc281230244052c4711039024631c884e80f30864001406b835200fa00cc019070500764b780a30c8900665bb801d003205ec35281830912024200ccc490702007405280190abd0076052862d00f2101c047807f011a007462483670ea20da403580c6803b023403f80a50c5a01e42038181018e01bc1b3836d094210ec28784b507460bbc178801d039a270419a8afd007e262438f8004814b01e420380bf02f203041f38341080e01e405f817901820f9c5bb82a309f612ac28685090e061a94232823d189202940fe40c1896a0e4c089850c817f101c36084af14dd02ce1bd85e8805b1bb4374802d017e1bbc05980b98c5a0a2a059c02d017e1bbc3658473018201c42ba402d816600b437780c307061b9c36f80c10dc618ec23883b10db502ce37284eb0dbe26142388c170bc100b606180b90db61b7401684e90c2e184c0598ab10d7e160c2f485f306ca051c2c28abf0dbe082c04c847106f619ec53940c38516)) (q (ReplayFast.packedGroup 6 0x2ae4263891f124e24ac4898929003a0d64190892500860f443448921083e24541368377029a248c2cf8209022d004e55c8009092a004c0d48ad9004e20f441c80e108ee01c42388bc3107501c6263802100e2176c4624071898e008425584b1055209ec1458904804f002424a801304ea316c04a892a80272ae4004849508ee13dc263802700e2004c5ac836f03f6022c0d080210126140404ac3b31249022e4ab83b312a501c6263876300e21dec42c844701ee1dc2038c009092a11dc3b184c70042180427085ef0ba601c43bc877d088e14041d9845880e3131c01086010ec607fc01f84c70042002424a847700e21db45fb877280e3002424a84f501ba10fc0c08321050a257a013cab9098e009c3bf87810eea008430084f30ed5009e00484f700262d640fd802712310076004809d123d005e1dd89468027005c0098918802f247c004c01d002e0024263866114ea269200ec4f5095612c427b84c7012a01c406c809b01160bdc178801d026a09dc4b7819301d1026e0568a41030901c604a809b00e230d204dc4c705ee026a038c4f509ee131c52c832d066a0c941998abb009a04fc344893d00e2032417b820d12c50326142833d125e25844b1409589ea13dc26380c9012a00be026802e812b032406b89190192025406b8921001a0a12038c83700e1035e27a84f7098e07e45a540c981ce131c06c84ab0962032406f825b050a0b7c176827b0d1203bc4b780d7122e248c48a811d01fe24740f88919106e2b6a077c4f5098e244419a8333088624e2073c4c701b2032406f827101ce00b44b78933122224c419a80f51271039e06481bb098e036411581870bde155c0e9802d0216035c48840df898e036427a84f7026a24844b780d794b200fa064c2810039026e0c0820d18b1022e046808b095612c417b82f101ce05dc13b801c812b20dc0d0401d89ea13dc26380d90039023e0d08934803b007409a4079937a16c2030c06700d20bac1288a53165626b408481ae8043266c00dc4ab0966137c047809b00c2006c0428aa30146003c40787eb10721ff41dd863514a1006e030800f011e006425984ab09020994234837d16b606c404a801b007e0d1427d8021056901be40787eb14a21ff2030c09b011e006426f84c910b2239403c806f00c2208c42a84710032211c27587ed0b52035c2e882490ab22004321822b00da1d940d081d080f3023c26f807880c30df425582a3161608fc283806105f901e61be885904fa01b403c409b906220b404784df0146103c2558a610f82006426484fd006e13ac43b85e0811f137c047804706062df404d84df001e132425980c104ca075442187eb101e138452885f30ffa16140c582270e71026e26f84c9096613842f485eb0b6a026c25988390902187204dc00f119a21ec45b84a304ca26740ea863b14a21fea042c4b3096e0212047c303106220f442c882310aa111c07b4085961a141c587406f810a003c31680770346023c12e809b00060a9403787ec811f2bac31682bf169e0a32042c2ef05ea037a02fc4eb0d05003e0c8800f02ee0b242bb8232801f08cc0c882a500be021407782c7011e12cc5c4850708d22dcc1a5893f06ce08dc00780670a66056a047c62d0322021407782bf011e0a9402f814b029e0552044c5c1085d021604281910c5a022415280c9156503be0c880ef02a2070c245823681df18b41408191054a041c17c408581120afc316819102fa021407786b2810b0644044817d010a065a044c19102a2022403f8197890e2c2a0c9cb41001905461528b72829f00240a74089846e02240c8410785460bc4064c2f701350226152808880bf064402f8107046605f403d84e5054a08dc03381510191041e02f84e50d661c1c28784b5020e121a02fc34100be2bb20c8c99b096600fc06d89fb0902157c13282c703922d4206fc0df0a1903360168731019a205a036c06d0ec9063e15082208313061c2f484c10b621f4c275884882070adc2bc8102830f1d3c611404f836200fa012c04f004905fe0278674824f013c2964075809e01d208cc04f0a49045e02785228207013c29540f3809e154a071c6a7047e18ac1cd40379092211c01b862d0516210a01bc03710861fe4276881b08e20ee427185e10bd221dc35b85c9170e144a01bc63b175606c413e81a3007e00dc1a98047129a30f201bc879120600dc3c140df89be0a0404d406f80de06c40068859034206fc38f89ce815724243c281bf10f5026e05582f880db06fc3f6406186fa0464537405588e2037a029c1dd01e62caa028c8230e7a01843ce404f8cfe013c2f484e3099e1992027c04f00a201542da854500da0b7c33f81e7014a05fc0148665022e19a2028c57300da01440298651165e252c14786850c960aa45d4406d80da19fc04d8ab102061a1204dc67f01c6134404d40e380da038a081c62d0ca9038e271867e8137195433f828b0d2101b632a85e900da01542c4804f8cee158c02780530c8211cc31b81ec80ab19dc32f859d0cb20154027847106a101b62f480e3098e17a42da805100aa1a8408180f10c5a19dc036870501361a5c34d8b1d0ff5040e33f828b0ced038e2da80e280db19fc151864108e61a1403687d2813719fc2f48573012213b42da85450bd613040288055009e014c3428b1d0cd223dc31183ff024e) (ReplayFast.packedGroup 6 0x209426081870bd600543f98089102e024440283c50c0d02fe00b801d007d02f600b803f01730a9c04c4089801a005c1518089102e11c405c809b01ad02e60c385e903520224059c817078e0dec41540898352005c0c385e901120c3c4108021104a02cc223802d019a113c40c40b3847e0a8c0c385e714aa026405280010122151c13040898b92114422a844708e2208202fc1870be6161455f8bd70ab5012e5c380178466005a013c2630001005e02f80a3030e012c2f4801709da0dec013401780be005c05181870be61614025841f01721c8c3d38a8505522ea402f80a3030e012c20f80b9002e1e9c391816b07fe17c42e187b3165a1eaa02fc0e100be02e4059801706f202243fd837b0f51022602f80b9002e0de404480bd030e179c52a80b3017213043cf899f017e047c2d840e18e9e02f6023805f813a017a059c5e9030e011c1be840f013a2ca4540409d8d6a0082044c017008e02e43dd818706f202cc3da405f8d6a267c00b805f100a1fcc41282ad01ce1d6202fc08900be201c1878bad10210226419813b107d017e00b87d308021fd4156837d01c1012e02f80c0804f028c01f81a9030e17a42e4899f167e208200bc0bd0172005c06088e107fa0fcc1ff800116921c9200bc0bd008e02e4077804b011211c40c385f10b86005c01387cb0daa09543e14089817a03bc23880b90f8d012e0778471017a02e43e380ef0daa03bc0798001017a011c0c385f30b0a17c42e1853b04b60a1c4c883cb162e19cc463816f00960274104808901f2054c20b810281e702f4023864f158a264416286d481df02f402381870bd202e426087d30b6215d427581a9000200fc167864f0dae1f5c16287be817b021c02fc0ef00be0e2c01f8bdb02522c4202fc001017a028c0c385e909821c844cf805e817b03bc05181870bd211cc2e4803f03521154186840d079e0ea405e831881df03bc23980a3007e06a40c385e9078e130407440ef814600fc0d483c7030e17a4368821301de20d436787250a2e1f0a077c7c112d903a638e85b081cf2ac42f98585181e1e3a070c5830fa605841f8843e81bf11c452f40dd800213ac11a40d7804221dc0c440cb835200345b58854819309440148b2b00c2000407d85f5151a16042bf85b514aa2e6c2eb40c5870a0fec13c40c3854a00c2056c04d086e037458540a7948e29141eb8a04803300640004009801223da052c0090f99026e004866281330024347409580122a8a049c00912e1023e0048252811700240d24087801230f203ac00913a501c60048ac680bb0024318404d801210e2021c009097d00de052860d107100be3ed8c0f0f0d00760308526800300dc4238001003a21e4017889512062a5c3c1402f801201c400e804d108e00044598879055e30f447f860d11dd00760048847000201340238aa30f2a211c03880010fce202c3af8231035600ba000c847030e17cc2c285e714aa17bc2e985e90ae6096c2658071009a046c02e801d00ea1ee432387ad13022afc2ad86a9028e082c04c8365008604642ae853f000206640808c3080eb211c0c3884300ea17a4274887717a50076004804d00ea017442381870bd213a42608c3d11c200742d8407580ea01c4405805d0f2a211c0268843030e17cc2c285e714aa17bc2e985e90ae6096c265811b08e61fe4422802d1866260455f855b0d5211e45e1816d0bda051c116804280eb0024285804c80bb002402e8aef009901760048847030e01c40268087154601d44598883100e22c41ca805c80eb021c3fc814b009a0a9c42384cb03ba0ed41754043855a30a414784a5049e09340808543154a16ec079807508fa010c22e4087908e061c2f38a550bd215cc2e480711086202c41482ad04fe2ed440d4071908e210c422828b0466061c2f485c9009a2e1c41485a9103501ae00481390c6101364218847006e0ee427486b7010e206a020c009162900c600484fa805f2ac42f985851586307445a402795a21d0a012c2cd01850076464855508e61f1200bc03f0c7606c2009c25b0146203c0098021009e096c01f801d0c76005c051806b1072243c06287fc803b120400c870503ea04dc22440138026096c0518856802f096c05188528027004c15784d109c60b5c35f85e70be615ac2c282e304160d9415781e9028e026423e857d0b76049c0bf804104bd004e157825b0026005c11582d708ee257200bc2af09a21452009c0a309a2138c2f9858500262f8439c401389a2138c2f985850bce15ac2f785d3055e0b5c23c86bf0d761d2c0f482e302ca058c01285390f0a06fc53b825f094a092c4f6845c8013004c19980170012125200bc01309ee005c01881b1036a067444c401780260cd400e802f0196005c01384c712de0c0c009804d15f20a12017c0170026002427b895503420134100401d802613d427b84c7025e002427b801d0402023c00bc0270026005c053800909ee04b41198284802f005c263801309ea13dc017401d809a004a00bc013066601c426383d100e2005c00e808b098e0e5c215882a803b007449c842b0181005e26380930856005c415409380260cb44b3408b92d225240604071802613d421f83310879009e0138013098e0cd41818962804f123400983351369007626380d88027004c263801d0dfe24a200ec4c706fa0c0a009c0090026))) (q (q (ReplayFast.packedGroup 6 0xdfc24a846303b601e402185b9016205f42ee823f054600c44e4808b06fe01dc0ed849508c62d6403c8043016205f42dc8143007a058413a846508ee01fc02485890096099c01c4049807a01bc00080a9063601240a2802b002a0edc27740438546019c0508065098a0bf413782690086024c31f84128117027c0914079847e125415180311392029420681bd0096036403c8603024501e605881f700f1022601f80130182008401c84d507fa106c61f4007800e2152036c00700d9014600380508107001c0984079800e045203ac00702e90016003800480df001c42c406b800e0682034c00702cd018e0038b6a80bf001c107405b800e1d22029c0071139013e00387c88097001c4b74047800e2f5201fc007107900e60038822806f001c461402f800e229a015c00711a1009600387448047001c4094021800e200200fc0070fd9005e0038830802b001c46d4013800e2172008c0070f39003e003873c801b001c3b2400b800e1d1a004c38b0001001e009800f054e001c00589c9047e00240068193029605ec4d5806900720764072817d02ee069a005c0150016215c009800f012a001c00a80110ff62aa400b841b1125005e0038015110a003c0098095000e1fec00a889302e605bc37940118026003c04a8015101e00541568036801f002c00a8857002a214c0078007002e005454b87fc801f003c00a87ea801f002c003801505aa003c0c385eb0982207c00887af1116025a008c00b030e17a40078007002a0b54119801f0022011a00fc01509822adc03c4011830e17cc2c28017002a012a007c0130822030c0058015000e0b540c385f30b0a179c52a85e9002e130435a80c1004616c436a8053004a011a005c74f0042004c005829901a9002e010800f000e004c208801509020a6404e839f01a6237c0ea870d00dd001e00982a1000e071c01040078016001c00982a1002e005403a8011046606c413e801f16b2000c4c480ab066a25f41df8853037e21d200fc00b002208cc003801304fa06c400a82a100ea21f400b801f097a12dc0458989066a0cb4018868712fa102c47980dc803f0a8414a82db053622fc114810d08910046005823300260044003800b153e307c00f81df048a0654115801510fa09f44cc8c23074e081c2d285f301ba16144de8475101e30743d2401f800e002c54f8c1f00260a8414a84bb1859002e0038013054207740058239047e0b6c25d848f161d002e0ee8a93005600a40bd400780260a8403a81870bd216d400982a1010609440788017002a013c01f8b5903c2002c205810d13de06cc0758007155a2bc4612400b802a004c0c385e90b6a013c005803f16b2094407883a5003e0aa44d181051815007e0c385f30b0a0054017400b830e17cc2c2801501e2004c15080830016007c0c783a5055200be35f802e807f061c2f985850bd216d400a80f104a2004c150801705360a5407d8109021a0aa4000803f08ee11ac23688df09720ce406a83df0f9e303c403404f8542020c128802903ba01845958001174e17d407d81090cfa120c4d6861b08da12e406a833917d60f7c1ee88ed083220aa01fc1870be6161400a82d7005f00bc45c4013802a20e400a804f002600fc39c8bdd10ae061c2f885c300b6000403184070082005402780130e7200fc42b805b0002061c2f885c317ba018c04d82a3101e017c3fe4063802a030420d8bf70c1a0efc5968477055210cc487405b830e17a42da801507f2107435f82d3055203f4087403f8e9e004e00a803f0fd6215c0078012807f00fc5b2804f002e005442987eb00262a5c03587fc80a700543fe404b98661e62023c015101d008e00a84f10045009600a8025121630cc3ea4025802a10b40b78ac10fb5008e1fe8be31552047c45240178ec600562608053002e061c2f58025008e0e2c00a4017804a011c1c5838d0972005c051805b0045011e00b804b008d005600a80008097018c025803e80c7061c2f485c900a611c401281a908aa0c344e683c706f60302029c025002e014c0318089053e012c0518705012222a444f88a313ce0baa048c0b50111012e02580248113009400b8b87004a005c0318053100a16243f980010146061c2f485b5104a206439886b70579018e029800f1009014e0298025002e20943a78b870145014e00b8ab10bce17cc52a858500a6018c05f80c080c7025439888dd0059014e3f98025002e02dc17582a90d7e0b5c23b89a703ce014c0008b8d1821014e128808116920b940294025802e0094023c047012a028a012c01700c6025401280bd0352205c1e381870bd2130423880e8804b018c0c385e90b9202f40d48021002e037c04a8825030e17a404480bd0352172403180df100a00943f9805f86fa017a012c017053e09441758b2b01360092031c1870bd2172405e81a9011202cc06f8805017a06a40c385e90b9202cc06f8021104a02f40598063017a06a40c385e90b9202cc06f80170be60334128809102d21cc2066c1870be6161406087f3125a1cc2031c1870bd217240d480df002e018c06083c5030e17cc2c287f30c0e2afc2ad8bcf02220002031c017054e061c2f485c901be079414382510122044c03140b3830e17a405e81a9016502f600b803f012a02f205fc5bd103102f605e8021002e00fc57181870bd613040008015017e) (ReplayFast.packedGroup 5 0x13b4010401d802a01bc04e8007088e01ac47883fd0181002e005801b840e0a840378007013200e400b800109d60bea005c74f002a002c04e804f036201bc5ef800700d609f4223894f11e1002e3a780db001500564cd84df010a002e01c806f000e2e5c238801500d600c4005800d003e008401184ed0ad90056003847100de111c04e80c100420ff4179400b813a23845c38bde8007006c0ee863b002a01bc14f800301020b34128829b01f6001c223800b0bea149c120867d03521444236833906820004420805f07ba2d1c2db400b80160a7c53e800b0c760774001808100c200cc14f82cb059a00c45f4401580360aa40188003010209440038471005e00ac00a803708360b9c0648024800701bc018827d0396000a005c0070c76010c023801b00620774037803d053e07ec1158b7d11c20aa401d800b00520072005c00716fa2384076800a803b0774037803d000e111c14f81fb0472015c00d82a90062007416d8b7d048e094401a8012807b18ec00d8047000e010c01e404789d2004a01ec06f000e06a422388e100c6114a01dca63005d00d6000805f008e020c2b0400b9056201c1ed800a800701b4001401b83ba006c01a829f008207ec01d8b410d5d00ee14f80c6806b006c0ee81ac80370a7c04d80010e0a021c01a803100360234166815f02ba09f41be8441007a0124053862500760cac0a4404980c6001a01ec29f0136021c1a28275045d006e00d829f010e127c018803c80370a7c168801b16e619f200dcaed0e0a006a01ac159006a08e40188070807b0a7c04d808702822d041174035806a00c40248c2b007a2d6a024c03502b200c40c680a10be900f601a8159006202bc0c640358062025401a838115d100d60188159006a2d6c16c4035853e01040268120806300f401a81d900ce02344e4823f009204f40c182a3006201942dc82810265012601e803503b2019c158808d03ba0a8c003823f00ee15dc12e805902ae012424a819b0502119450183ef00a9012603285b9054600c401e803503b2019c03b857704ba055c05681dd15f60ac4037823f03360a045018a8b07e2123419780cf0092012c18180cb13d101de01a803d03b2019c04689c9054601dc07140658562019203bc1830501019e4e481a680ab000426180130072003c0108055007d0196151803107e206a401a806f03ba01260038053088e23c4021c471007100d601e82a3047e07f40fd803514e202e40bd403d80ee00f411f82a303fa01943698179017607ec01889c9027226ac13a817b16822a64225808f07c2161a01ec07d00f601dc0ee803d05ba085a01ec23f054600c44e4808b16b2)) (q (ReplayFast.packedGroup 4 0xe0058023000a00ac00d800b000600440098b7d004a238427485b10b020034010402b818223845be8025001e05ac0194005802e2df40028038801b30cc00640058016001200fc00f0bfe15940158038803313ac029801f00b900160098401005e00140438021081e001c01280190bfe17342fc857114aa030c01180d1089900ce00980c1007e0c0c0f5402f800e1ad4031400586fa00744e08051005e01cc002402f802e006400a802508820edc0258045007d006627484eb0032004a015c125001900a600580128003102c000401f8812000200ec00b0007007423b801f000626da00fc02b0182007c1fe8038803f004c5cb80310046008401580c100520ab4012801f0a3500ae5cb801309d2009404a80150bfe1734003806f0d6a018c356401d8062008c5cb801300560074060802f012a00ca01ac3f7007100ce01082ad09d2009400a800f0bf2271403a849c805f001c00984e9004a0a7c02080870e0a01bc1f8822f00c6111c0b8402b8056030400ec01d007100ae014803100462e5c00980250136025414f801500420ab44e2401d87fa00a40188023172e001c00984e9004a0dec00e40299702004a00ec01d138900960218006803f106c01f401d8c160aa4156850300420bac00f401580721014007400b801600540278039003a) (ReplayFast.packedGroup 3 0x80350052000401f800500360094001800709861c4c0104005803a004400384c3002a0094014800309d2007a000c02500020014004801b0006002c00384c3011100260048b11137604ac0134005800a1ad400040058052001c26184e9002a16c42df8029001e030401f82550059000e01180030062013a001c001006201ac005806f000e111c3508019002a23c2000c00b000a003400d805316fa0094009801701820c0c0008419018a00e2000c003001a0004061400d81b20014006804b11c200941e8830313b224ec034804500b500360b0800511c22df400580250065)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17111 : (runProg 6 (evenMask 217) (s17111,get4 s17111 0) p17111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h100 h102 h107 h111 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17111 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1128 u118 118),(R Z7322 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u62 Z2365 62),Z3877⟩,⟨⟨(R u71 Z324 71),(R Z5512 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R u120 (R u117 Z2853 117) 120),(R (R (R Z4308 u26 26) u90 90) u124 124)⟩,⟨⟨Z621,(R Z5821 u124 124),Z621,Z621⟩,Z1659,(R Z3232 u64 64),(R (R (R Z4853 u76 76) u102 102) u114 114)⟩,⟨⟨Z800,(R (R Z6754 u4 4) u28 28),Z800,Z800⟩,(R u120 Z2076 120),Z3615,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5368 u26 26) u90 90) u102 102) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),(R Z7530 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2455,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u71 Z362 71),(R Z5600 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1536 126),(R u57 Z2943 57),(R (R Z4520 u102 102) u107 107)⟩,⟨⟨Z657,(R (R Z5990 u4 4) u28 28),Z657,Z657⟩,(R u116 (R u100 Z1852 100) 116),Z3380,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z6858 u4 4),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2183,Z3690,Z5209⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5390 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1224 120),(R Z7693 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2505 u111 111) u128 128),(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u65 Z427 65),(R (R Z5718 u102 102) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1584,(R u62 (R u57 Z2966 57) 62),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z704,(R Z6195 u28 28),Z704,Z704⟩,(R u117 Z1911 117),Z3446,(R Z4973 u114 114)⟩,⟨⟨Z932,Z6897,Z932,Z932⟩,Z2249,Z3760,(R Z5258 u102 102)⟩⟩,⟨⟨⟨Z267,(R Z5425 u114 114),Z267,Z267⟩,(R Z1363 u28 28),(R u117 Z2757 117),(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z493,Z5761,Z493,Z493⟩,Z1614,(R (R Z3092 u52 52) u64 64),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨Z758,(R Z6550 u28 28),Z758,Z758⟩,(R u7 Z1995 7),Z3525,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨(R u117 Z1067 117),Z7094,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2326,Z3835,(R (R (R Z5316 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),Z7402,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2380 126),Z3881⟩,⟨⟨(R u71 Z328 71),(R Z5534 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1461,(R u120 Z2860 120),(R Z4328 u102 102)⟩,⟨⟨Z631,(R (R Z5838 u114 114) u115 115),Z631,Z631⟩,(R u65 Z1692 65),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z4862 u76 76) u114 114)⟩,⟨⟨(R Z807 u76 76),(R (R Z6796 u4 4) u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u57 Z2099 57),Z3633,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5374 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),Z7560,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2463,(R Z4080 u102 102)⟩,⟨⟨(R u71 Z366 71),(R Z5607 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1553,(R u57 Z2948 57),(R Z4556 u107 107)⟩,⟨⟨(R Z678 u30 30),(R Z6014 u4 4),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u116 (R u100 Z1858 100) 116),Z3386,(R Z4931 u114 114)⟩,⟨⟨Z864,Z6885,Z864,Z864⟩,Z2188,Z3710,(R Z5224 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5396 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1248 57),(R u121 (R u117 Z2550 117) 121),(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z436,(R (R Z5726 u102 102) u114 114),Z436,Z436⟩,Z1589,Z3018,(R (R (R Z4766 u76 76) u84 84) u124 124)⟩,⟨⟨(R u7 Z716 7),Z6334,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1928,Z3469,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6919,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,Z2258,Z3776,(R (R Z5266 u102 102) u124 124)⟩⟩,⟨⟨⟨Z290,(R (R Z5458 u102 102) u114 114),Z290,Z290⟩,Z1368,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5772 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u57 Z3125 57) 62),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114)⟩,⟨⟨Z772,Z6674,Z772,Z772⟩,(R u71 Z2013 71),Z3546,(R (R Z5138 u84 84) u102 102)⟩,⟨⟨Z1082,Z7148,Z1082,Z1082⟩,(R (R Z2344 u111 111) u125 125),Z3859,(R (R Z5320 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5347 u26 26) u90 90) u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1145 7),(R Z7446 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2393 126),(R Z3976 u76 76)⟩,⟨⟨(R u71 Z333 71),(R Z5545 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1485,(R u120 Z2914 120),(R Z4347 u114 114)⟩,⟨⟨Z644,(R Z5958 u4 4),Z644,Z644⟩,(R Z1734 u36 36),Z3319,(R (R Z4881 u76 76) u124 124)⟩,⟨⟨Z811,(R Z6814 u4 4),Z811,Z811⟩,(R u121 Z2126 121),Z3644,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5380 u26 26) u90 90) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R Z7588 u28 28),Z1193,Z1193⟩,(R Z2478 u64 64),(R Z4100 u114 114)⟩,⟨⟨Z386,Z5625,Z386,Z386⟩,Z1566,(R u121 Z2953 121),(R Z4592 u107 107)⟩,⟨⟨Z692,Z6102,Z692,Z692⟩,(R u100 Z1862 100),Z3413,(R (R (R Z4941 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6889,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z2204,Z3727,(R Z5230 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5402 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1274 121),(R Z2584 u52 52),(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z462,(R (R Z5736 u102 102) u124 124),Z462,Z462⟩,Z1595,(R u57 Z3022 57),(R Z4774 u76 76)⟩,⟨⟨(R u7 Z723 7),Z6366,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1949,Z3489,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6961 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z3783,(R (R Z5279 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5467 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1375,(R u62 Z2789 62),(R (R Z4287 u26 26) u90 90)⟩,⟨⟨Z547,(R (R Z5794 u107 107) u124 124),Z547,Z547⟩,Z1640,(R u62 Z3191 62),(R (R Z4804 u76 76) u107 107)⟩,⟨⟨Z778,(R Z6723 u4 4),Z778,Z778⟩,Z2030,Z3589,(R (R (R Z5146 u84 84) u102 102) u124 124)⟩,⟨⟨Z1103,(R Z7205 u28 28),Z1103,Z1103⟩,Z2348,Z3863,(R (R Z5327 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),(R Z7522 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2404,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z5576 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1497 u125 125),(R u57 Z2939 57),(R Z4404 u115 115)⟩,⟨⟨Z651,(R Z5974 u4 4),Z651,Z651⟩,(R Z1788 u36 36),Z3339,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z828 1),(R (R Z6839 u4 4) u28 28),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2157,Z3651,(R (R (R Z5202 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1212 120),(R Z7592 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2495,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z5642 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1580,(R u121 Z2961 121),Z4648⟩,⟨⟨Z700,Z6154,Z700,Z700⟩,Z1871,Z3425,(R (R (R Z4946 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6893,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,Z2243,Z3739,Z5239⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5410 u26 26) u90 90) u115 115) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 Z1280 121),(R Z2634 u52 52),(R (R (R Z4271 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5746 u102 102) u115 115),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1603,(R u57 Z3032 57),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z6410 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1986 7),Z3515,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102)⟩,⟨⟨(R u117 Z1053 117),Z7078,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2316,Z3824,(R (R Z5301 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5482 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1392,Z2842,(R (R (R Z4292 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z5806 u107 107) u114 114),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,(R Z1654 u128 128),(R u126 Z3209 126),(R Z4831 u76 76)⟩,⟨⟨Z788,(R Z6735 u4 4),Z788,Z788⟩,(R u120 (R u100 Z2062 100) 120),Z3611,(R (R Z5152 u84 84) u115 115)⟩,⟨⟨Z1114,Z7220,Z1114,Z1114⟩,(R u62 Z2358 62),Z3873,(R (R Z5332 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5339 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,(R Z7333 u28 28),Z1129,Z1129⟩,(R u62 Z2367 62),Z3878⟩,⟨⟨(R u71 Z325 71),Z5513,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),(R u120 (R u117 Z2854 117) 120),(R (R Z4310 u26 26) u90 90)⟩,⟨⟨Z626,(R (R Z5823 u114 114) u115 115),Z626,Z626⟩,(R u1 Z1663 1),(R Z3233 u64 64),(R (R (R Z4857 u76 76) u102 102) u124 124)⟩,⟨⟨Z804,(R (R Z6783 u4 4) u28 28),Z804,Z804⟩,(R u57 Z2086 57),Z3616,(R (R Z5166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5371 u26 26) u90 90) u102 102) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1171 71),Z7534,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2458,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u71 Z363 71),(R Z5601 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1541 126),(R u57 Z2945 57),(R Z4524 u102 102)⟩,⟨⟨Z663,(R Z5994 u4 4),Z663,Z663⟩,(R u100 Z1853 100),Z3382,Z4923⟩,⟨⟨(R u65 Z849 65),(R (R Z6866 u4 4) u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2185,Z3691,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1228 120),(R Z7734 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2506 u128 128),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5723 u102 102) u107 107) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1585,(R u62 (R u57 Z2970 57) 62),(R Z4730 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z6310 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u117 Z1914 117),Z3447,(R (R Z5006 u102 102) u114 114)⟩,⟨⟨Z938,(R Z6898 u111 111),Z938,Z938⟩,Z2252,Z3762,(R (R Z5259 u102 102) u107 107)⟩⟩,⟨⟨⟨Z269,(R Z5434 u107 107),Z269,Z269⟩,(R Z1364 u28 28),(R u117 Z2758 117),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨Z503,(R Z5762 u114 114),Z503,Z503⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨Z761,(R Z6554 u28 28),Z761,Z761⟩,(R u7 Z1996 7),Z3528,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114)⟩,⟨⟨Z1070,(R Z7097 u28 28),Z1070,Z1070⟩,Z2330,Z3837,(R (R Z5317 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5344 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R Z7408 u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2384 126),Z3882⟩,⟨⟨(R u71 Z330 71),(R (R Z5536 u102 102) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1469 u30 30),(R u117 Z2865 117),Z4332⟩,⟨⟨Z632,(R Z5842 u114 114),Z632,Z632⟩,(R u65 Z1698 65),(R (R Z3259 u125 125) u128 128),(R (R Z4866 u76 76) u124 124)⟩,⟨⟨Z808,(R Z6802 u4 4),Z808,Z808⟩,(R u121 Z2115 121),Z3635,(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5375 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z7565 u111 111),Z1182,Z1182⟩,Z2472,Z4084⟩,⟨⟨(R u71 Z367 71),(R Z5617 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1554,(R u121 Z2949 121),Z4560⟩,⟨⟨Z679,(R (R Z6018 u4 4) u111 111),Z679,Z679⟩,(R u100 Z1859 100),Z3388,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z877,Z6886,Z877,Z877⟩,Z2194,Z3713,(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1251 57),(R u121 (R u117 Z2551 117) 121),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z440,(R (R Z5730 u102 102) u124 124),Z440,Z440⟩,Z1590,(R u57 Z3019 57),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z6338 u111 111),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1930,Z3471,(R Z5036 u114 114)⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z6922 u28 28),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z2261,Z3778,(R Z5267 u102 102)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5459 u102 102) u115 115),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1372,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4284 u26 26) u90 90)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5774 u114 114) u115 115),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1634,(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z4794 u26 26) u76 76) u90 90) u115 115)⟩,⟨⟨Z774,(R Z6678 u111 111),Z774,Z774⟩,(R u71 Z2016 71),Z3572,(R (R (R Z5139 u84 84) u102 102) u107 107)⟩,⟨⟨Z1086,Z7158,Z1086,Z1086⟩,(R (R Z2345 u111 111) u125 125),Z3860,(R (R (R Z5321 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5350 u26 26) u90 90) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1148 7),(R (R Z7450 u28 28) u111 111),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2396 u102 102),(R (R (R Z3985 u26 26) u76 76) u90 90)⟩,⟨⟨Z334,(R (R Z5553 u107 107) u114 114),Z334,Z334⟩,Z1487,(R u120 (R u116 Z2923 116) 120),(R Z4348 u114 114)⟩,⟨⟨Z646,(R Z5962 u4 4),Z646,Z646⟩,(R u100 Z1753 100),Z3326,(R (R Z4883 u76 76) u114 114)⟩,⟨⟨(R u1 Z814 1),(R (R Z6815 u4 4) u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2128 121),Z3645,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5381 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1199,(R Z7589 u28 28),Z1199,Z1199⟩,(R Z2479 u64 64),(R Z4114 u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z5626 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1574,(R u121 Z2955 121),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨Z693,Z6110,Z693,Z693⟩,(R u116 (R u100 Z1863 100) 116),Z3415,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6890,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2207,Z3733,Z5234⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5403 u26 26) u90 90) u114 114) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 Z1276 121),Z2585,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z473,(R (R (R Z5738 u102 102) u114 114) u115 115),Z473,Z473⟩,Z1600,(R u57 Z3029 57),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u7 Z725 7),Z6374,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1950,Z3503,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z6993 u28 28),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,Z2295,Z3789,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5474 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1388,(R u62 Z2790 62),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z550,(R (R Z5796 u107 107) u114 114),Z550,Z550⟩,Z1643,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4820 u76 76) u114 114)⟩,⟨⟨Z779,(R Z6725 u4 4),Z779,Z779⟩,(R Z2052 u36 36),Z3591,(R (R Z5147 u84 84) u102 102)⟩,⟨⟨Z1105,Z7206,Z1105,Z1105⟩,(R u62 Z2351 62),Z3864,(R (R (R Z5329 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R Z7526 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2407,(R Z4012 u76 76)⟩,⟨⟨(R u7 Z343 7),(R Z5580 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1498 u125 125),(R u57 Z2940 57),Z4419⟩,⟨⟨Z652,(R Z5978 u4 4),Z652,Z652⟩,(R (R Z1817 u107 107) u115 115),Z3341,(R (R Z4910 u84 84) u102 102)⟩,⟨⟨(R u65 Z840 65),(R (R Z6844 u4 4) u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2159,Z3663,(R (R (R Z5203 u26 26) u90 90) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5385 u26 26) u90 90) u107 107) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1217 120),(R Z7593 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R Z2501 u111 111) u128 128),(R Z4136 u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z5709 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1581,(R u121 Z2962 121),(R Z4649 u114 114)⟩,⟨⟨Z701,Z6155,Z701,Z701⟩,Z1893,Z3437,(R (R (R Z4947 u26 26) u90 90) u115 115)⟩,⟨⟨Z917,Z6894,Z917,Z917⟩,Z2245,Z3756,Z5240⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5411 u26 26) u90 90) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1341,(R Z2635 u52 52),(R (R (R Z4272 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5752 u102 102) u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1604,(R u57 Z3033 57),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z6411 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1987 7),Z3517,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨(R u117 Z1056 117),Z7086,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2318,Z3825,(R Z5302 u114 114)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5488 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1393,Z2843,(R (R (R Z4294 u26 26) u90 90) u115 115)⟩,⟨⟨Z599,(R (R Z5810 u107 107) u115 115),Z599,Z599⟩,(R Z1655 u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z4849 u76 76) u102 102)⟩,⟨⟨Z794,(R Z6737 u4 4),Z794,Z794⟩,(R u120 Z2064 120),Z3612,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R Z1124 u118 118),(R Z7248 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u62 Z2360 62),Z3874,(R (R Z5333 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R Z7354 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2368 62),Z3879⟩,⟨⟨(R u71 Z326 71),(R Z5515 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R u120 (R u117 Z2855 117) 120),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨Z628,(R Z5827 u114 114),Z628,Z628⟩,(R u1 Z1666 1),(R Z3234 u64 64),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R Z805 u76 76),(R Z6786 u4 4),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u57 Z2089 57),Z3619,(R (R Z5172 u84 84) u114 114)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5372 u26 26) u90 90) u102 102),Z35,Z35⟩,⟨(R u71 Z1172 71),(R Z7536 u111 111),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2459,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u71 Z364 71),(R (R Z5602 u102 102) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1542 126),(R u57 Z2946 57),(R Z4528 u102 102)⟩,⟨⟨(R Z675 u30 30),(R Z6002 u4 4),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u116 (R u100 Z1854 100) 116),Z3384,(R Z4926 u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z6869 u4 4),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2186,Z3696,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5392 u26 26) u90 90) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1229 u84 84),(R Z7742 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2507,Z4200⟩,⟨⟨(R u65 Z430 65),(R (R Z5724 u102 102) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1586,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z6311 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1919 u102 102),Z3452,(R (R Z5010 u102 102) u124 124)⟩,⟨⟨Z943,Z6900,Z943,Z943⟩,Z2254,Z3763,(R Z5260 u102 102)⟩⟩,⟨⟨⟨Z285,Z5435,Z285,Z285⟩,(R Z1365 u28 28),(R u117 Z2761 117),(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨Z515,(R Z5766 u124 124),Z515,Z515⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3094 u28 28) u64 64),(R (R (R Z4791 u26 26) u76 76) u90 90)⟩,⟨⟨Z770,(R (R Z6558 u28 28) u111 111),Z770,Z770⟩,(R u7 Z1997 7),Z3531,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124)⟩,⟨⟨Z1076,Z7146,Z1076,Z1076⟩,Z2339,Z3854,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5345 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z7410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2386 126),Z3883⟩,⟨⟨(R u71 Z331 71),(R (R Z5537 u102 102) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1470 u30 30),(R u120 (R u116 Z2910 116) 120),(R Z4336 u107 107)⟩,⟨⟨Z635,(R Z5846 u115 115),Z635,Z635⟩,Z1712,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z4870 u76 76) u107 107) u114 114)⟩,⟨⟨(R Z809 u76 76),(R (R Z6803 u4 4) u111 111),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u121 Z2117 121),Z3641,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R Z7568 u28 28),Z1184,Z1184⟩,(R Z2475 u64 64),Z4092⟩,⟨⟨(R u71 Z368 71),(R Z5618 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1557,(R u121 Z2951 121),Z4564⟩,⟨⟨Z680,Z6030,Z680,Z680⟩,(R u116 (R u100 Z1860 100) 116),Z3390,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),Z6887,(R Z885 u26 26),(R Z885 u26 26)⟩,Z2196,Z3716,Z5227⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5398 u26 26) u90 90) u115 115),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u57 Z1253 57),(R Z2581 u52 52),(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z453,(R (R Z5732 u102 102) u114 114),Z453,Z453⟩,Z1591,(R u57 Z3020 57),(R Z4771 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z6362 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1931,Z3472,(R (R Z5062 u84 84) u102 102)⟩,⟨⟨(R Z969 u115 115),Z6923,(R Z969 u115 115),(R Z969 u115 115)⟩,(R Z2264 u36 36),Z3780,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5464 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1373,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4285 u26 26) u90 90)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5778 u114 114),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1637,(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124)⟩,⟨⟨Z775,(R Z6690 u111 111),Z775,Z775⟩,(R u71 Z2019 71),Z3574,(R (R Z5141 u84 84) u102 102)⟩,⟨⟨(R Z1101 u30 30),(R Z7178 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2346 u125 125),Z3861,(R (R (R Z5325 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5351 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1149 7),(R Z7491 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2402,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z336 7),(R Z5560 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1495 u125 125),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4362 u124 124)⟩,⟨⟨Z647,(R Z5966 u4 4),Z647,Z647⟩,(R (R Z1763 u102 102) u114 114),Z3333,(R (R Z4887 u76 76) u124 124)⟩,⟨⟨(R u1 Z817 1),(R (R Z6829 u4 4) u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2136,Z3647,(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u56 56),(R Z7590 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2480 u64 64),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z392 1),(R Z5627 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1578,(R u121 Z2956 121),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z696,Z6114,Z696,Z696⟩,(R u116 (R u100 Z1864 100) 116),Z3422,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z6891 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z2212,Z3735,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1277 121),(R Z2586 u52 52),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z484,(R (R (R Z5741 u102 102) u114 114) u124 124),Z484,Z484⟩,Z1601,(R u57 Z3030 57),(R (R Z4778 u76 76) u114 114)⟩,⟨⟨(R u71 Z733 71),Z6386,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1977,Z3505,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨Z1023,Z7017,Z1023,Z1023⟩,Z2299,Z3822,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5475 u107 107) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1389,(R u62 Z2792 62),(R (R (R Z4290 u26 26) u90 90) u114 114)⟩,⟨⟨Z553,(R (R Z5800 u107 107) u124 124),Z553,Z553⟩,Z1644,(R u126 Z3205 126),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z780,(R Z6726 u4 4),Z780,Z780⟩,(R (R Z2053 u36 36) u56 56),Z3596,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨Z1107,(R Z7212 u111 111),Z1107,Z1107⟩,(R u62 Z2354 62),Z3866,(R (R Z5330 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R Z7527 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2413,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z344 7),(R Z5586 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1530 126),(R u57 Z2941 57),(R Z4462 u124 124)⟩,⟨⟨Z653,(R Z5982 u4 4),Z653,Z653⟩,(R u100 Z1848 100),Z3373,(R Z4911 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z6845 u4 4) u28 28) u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2161,Z3672,(R (R (R Z5206 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5388 u26 26) u90 90) u107 107) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1222,(R (R Z7594 u28 28) u111 111),Z1222,Z1222⟩,(R (R Z2503 u111 111) u128 128),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z5710 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1582,(R u121 Z2963 121),(R Z4652 u114 114)⟩,⟨⟨Z702,Z6178,Z702,Z702⟩,(R Z1894 u53 53),Z3441,(R (R (R Z4950 u26 26) u90 90) u124 124)⟩,⟨⟨Z919,Z6895,Z919,Z919⟩,Z2246,Z3758,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5417 u26 26) u90 90) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1358,(R Z2637 u52 52),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z5754 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1605,(R u57 Z3034 57),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z6538 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1990 7),Z3519,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨(R u117 Z1058 117),Z7089,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2319,Z3830,(R (R Z5313 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5494 u114 114) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z2848 u53 53) u56 56),(R (R (R Z4306 u26 26) u90 90) u124 124)⟩,⟨⟨Z609,(R (R Z5816 u107 107) u124 124),Z609,Z609⟩,(R Z1656 u128 128),Z3211,(R (R (R Z4850 u76 76) u102 102) u107 107)⟩,⟨⟨Z798,(R (R Z6738 u4 4) u28 28),Z798,Z798⟩,(R u120 (R u100 Z2073 100) 120),Z3613,(R Z5156 u84 84)⟩,⟨⟨(R Z1126 u118 118),(R Z7250 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u62 Z2362 62),Z3875,(R (R (R Z5334 u26 26) u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5342 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),(R Z7401 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2377 126),Z3880⟩,⟨⟨(R u71 Z327 71),(R (R Z5533 u102 102) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1447,(R u120 Z2859 120),Z4316⟩,⟨⟨Z629,(R Z5837 u124 124),Z629,Z629⟩,(R u1 Z1672 1),Z3255,(R Z4861 u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R Z6790 u4 4) u111 111),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u57 Z2095 57),Z3620,(R (R Z5182 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R Z7549 u111 111),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2461,Z4064⟩,⟨⟨(R u71 Z365 71),(R (R Z5606 u102 102) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u126 Z1546 126),(R u57 Z2947 57),(R (R Z4532 u102 102) u114 114)⟩,⟨⟨(R Z676 u30 30),(R Z6010 u4 4),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u100 Z1857 100),Z3385,Z4927⟩,⟨⟨(R u65 Z853 65),Z6884,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2187,Z3708,Z5222⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R (R Z7745 u28 28) u111 111),Z1235,Z1235⟩,(R u57 Z2509 57),Z4221⟩,⟨⟨(R u65 Z431 65),(R Z5725 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1588,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u7 Z714 7),Z6330,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1925,Z3458,(R Z5019 u124 124)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6901,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2255,Z3775,(R Z5261 u102 102)⟩⟩,⟨⟨⟨Z287,(R (R Z5455 u102 102) u107 107),Z287,Z287⟩,(R Z1366 u28 28),(R u117 Z2764 117),(R (R Z4282 u26 26) u90 90)⟩,⟨⟨(R Z540 u76 76),(R Z5768 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,(R (R Z1630 u30 30) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨Z771,Z6614,Z771,Z771⟩,(R u71 Z2007 71),Z3545,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨Z1077,Z7147,Z1077,Z1077⟩,(R (R Z2342 u111 111) u125 125),Z3858,(R (R Z5319 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z7413 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2390 126),Z3886⟩,⟨⟨(R u71 Z332 71),Z5543,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1471 u30 30),(R u120 (R u116 Z2911 116) 120),Z4340⟩,⟨⟨Z641,(R Z5852 u124 124),Z641,Z641⟩,Z1729,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z4874 u76 76) u107 107) u124 124)⟩,⟨⟨(R Z810 u76 76),(R (R Z6808 u4 4) u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u121 Z2119 121),Z3642,(R (R (R Z5197 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5377 u26 26) u90 90) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R Z7578 u28 28),Z1187,Z1187⟩,(R Z2477 u64 64),Z4096⟩,⟨⟨(R u71 Z369 71),(R (R Z5619 u107 107) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1560,(R u121 Z2952 121),(R Z4568 u114 114)⟩,⟨⟨Z682,(R Z6062 u28 28),Z682,Z682⟩,(R u116 (R u100 Z1861 100) 116),Z3412,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6888,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2198,Z3725,(R Z5229 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5401 u26 26) u90 90) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u57 Z1254 57),(R Z2582 u52 52),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R Z461 u26 26),(R (R Z5733 u102 102) u115 115),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1592,(R u57 Z3021 57),(R (R Z4773 u76 76) u102 102)⟩,⟨⟨(R u7 Z722 7),(R Z6363 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1937,Z3475,(R (R Z5067 u84 84) u114 114)⟩,⟨⟨Z971,(R Z6949 u28 28),Z971,Z971⟩,(R u100 Z2279 100),Z3782,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5466,(R Z297 u102 102),(R Z297 u102 102)⟩,Z1374,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R Z545 u107 107),(R (R Z5790 u107 107) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1638,(R u62 Z3181 62),(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨Z777,(R Z6713 u4 4),Z777,Z777⟩,(R u71 Z2022 71),Z3579,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩,⟨⟨(R Z1102 u30 30),(R Z7192 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R Z2347 u111 111) u125 125),Z3862,(R (R Z5326 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),(R Z7498 u111 111),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2403,(R (R (R Z3987 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z338 7),(R Z5566 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1496 u125 125),(R u57 Z2938 57),Z4391⟩,⟨⟨Z649,(R Z5970 u4 4),Z649,Z649⟩,(R Z1787 u36 36),Z3337,(R (R Z4903 u76 76) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z6835 u4 4),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2151,Z3649,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1210,(R Z7591 u28 28),Z1210,Z1210⟩,Z2493,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5632 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1579,(R u121 Z2957 121),(R Z4642 u124 124)⟩,⟨⟨Z699,(R Z6130 u28 28),Z699,Z699⟩,(R u100 Z1866 100),Z3424,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z6892,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z2242,Z3737,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u121 Z1279 121),Z2632,(R (R (R Z4269 u26 26) u90 90) u102 102)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5742 u102 102) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1602,(R u57 Z3031 57),(R Z4783 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z6390 u111 111),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1984 7),Z3512,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z1046 u53 53),Z7054,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2310,Z3823,Z5297⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5479 u107 107) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1390,Z2825,(R (R (R Z4291 u26 26) u90 90) u114 114)⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5802 u107 107) u114 114) u115 115),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1649,(R u126 Z3206 126),(R Z4830 u76 76)⟩,⟨⟨Z787,(R Z6734 u4 4),Z787,Z787⟩,(R (R Z2055 u36 36) u56 56),Z3610,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨Z1108,(R Z7217 u28 28),Z1108,Z1108⟩,(R u62 Z2356 62),Z3868,(R (R (R Z5331 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),(R (R Z7528 u28 28) u111 111),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2454,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z5599 u102 102) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1535 126),(R u57 Z2942 57),(R Z4516 u102 102)⟩,⟨⟨Z656,(R Z5986 u4 4),Z656,Z656⟩,(R u100 Z1851 100),Z3375,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z6857 u4 4),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2162,Z3689,(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),(R Z7596 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R Z2504 u111 111) u128 128),(R (R Z4190 u26 26) u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z5711 u102 102) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1583,(R (R u121 Z2964 121) u125 125),(R Z4692 u114 114)⟩,⟨⟨Z703,(R Z6194 u28 28),Z703,Z703⟩,(R u117 Z1909 117),Z3443,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z926,Z6896,Z926,Z926⟩,Z2248,Z3759,Z5246⟩⟩,⟨⟨⟨Z247,Z5418,Z247,Z247⟩,(R Z1362 u28 28),(R Z2638 u52 52),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5759 u107 107) u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1606,(R u121 Z3057 121),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z6542 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1992 7),Z3522,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨⟨(R u117 Z1064 117),(R Z7092 u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2320,Z3833,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5508 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z2849 u53 53) u56 56),(R (R (R Z4307 u26 26) u90 90) u124 124)⟩,⟨⟨Z620,(R Z5817 u114 114),Z620,Z620⟩,(R Z1658 u128 128),Z3231,(R (R Z4852 u76 76) u102 102)⟩,⟨⟨Z799,(R Z6749 u4 4),Z799,Z799⟩,(R u120 (R u100 Z2075 100) 120),Z3614,(R (R (R Z5159 u84 84) u107 107) u114 114)⟩,⟨⟨(R Z1127 u118 118),(R Z7253 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u62 Z2364 62),Z3876,(R (R (R Z5335 u26 26) u90 90) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17111 ok17111)
