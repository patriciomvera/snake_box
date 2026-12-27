import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35667 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328607272) (lf 7453367388276404027404) (lf 90117)) (node (lf 90067113590792198824411146) (lf 7379517370382741323804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 14227767348) (lf 6376005711) (lf 6376005711)) (node (lf 17249018089) (lf 1144050653250650218) (lf 17249018089) (lf 17249018089))) (node (node (lf 81000834017446539126980612) (lf 136347495383051) (lf 7453223280784909303834) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 136349911810076) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 9371954895824997842998) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 1130517865612050452) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 1035913683047514136) (lf 1044936280431722544) (lf 117108525670533)) (node (lf 139650863194270) (lf 1144034160575987752) (lf 139650863194270) (lf 139650863194270)) (node (lf 59930162520133) (lf 9150539929242110165056) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522871) (lf 1130507971886301232) (lf 3522871) (lf 3522871))) (node (node (lf 15101075613) (lf 1117004865827602456) (lf 15101075613) (lf 15101075613)) (node (lf 1892559) (lf 119858310889516) (lf 1892559) (lf 1892559)) (node (lf 109412288176133265261609034) (lf 125358016593996) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 101166210138120) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 7453223277486374420500) (lf 1335435)) (node (lf 59926672416781) (lf 10469457948) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502292496) (lf 15435874356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105595) (lf 134701583253512) (lf 2105595) (lf 2105595))) (node (node (lf 647185) (lf 1008918476045942860) (lf 7453232293481722200100) (lf 647185)) (node (lf 65425170161687) (lf 112155286732840) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321693) (lf 105560230330426) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 1130494776270176282) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 1026915279751708696) (lf 1044946176573243466) (lf 50029725442067)) (node (lf 12953559225) (lf 17046683688) (lf 12953559225) (lf 12953559225)) (node (lf 130307766132901) (lf 8265060189303468556360) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 16845832286) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 15435874328) (lf 15235063971) (lf 15235063971)) (node (lf 15638012101) (lf 918834384642424884) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 9150593983432754987092) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 12348801032) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 116557561364532) (lf 909828289731313684) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 8412634117704157593628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12470404363979179180050) (lf 1116992771199549494) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 69826975227999) (lf 134706147213320) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288473609) (lf 119856096428122) (lf 828755801064947750) (lf 3288473609)) (node (lf 16644513974) (lf 112155286781992) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034719) (lf 14227767354) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326235) (lf 1130500274499485732) (lf 3326235) (lf 3326235))) (node (node (lf 1279072873654468628) (lf 139646432870424) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1859779) (lf 100067101294636) (lf 1859779) (lf 1859779)) (node (lf 16040927463) (lf 8486529204579442917448) (lf 16040927463) (lf 16040927463)) (node (lf 3244369) (lf 1103509465611436106) (lf 3244369) (lf 3244369))) (node (node (lf 88255274378863047984037892) (lf 85769020833820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 475188) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 9150593986731289870426) (lf 1007715) (lf 1007715)) (node (lf 1138695) (lf 828743704692031500) (lf 1138695) (lf 1138695)))) (node (node (node (lf 79791760605864921497911300) (lf 1008906381418037302) (lf 1044926379994693654) (lf 79791760605864921497911300)) (node (lf 26941189365801) (lf 981870487788011548) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745097) (lf 8412634131997808754742) (lf 1745097) (lf 1745097)) (node (lf 1157564758855778496) (lf 1130517865075179532) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12013756563) (lf 15436177510) (lf 8560226090190170095654) (lf 12013756563)) (node (lf 69823350956091) (lf 981896874993221672) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821457) (lf 868410) (lf 17248821457) (lf 17248821457)) (node (lf 3309867) (lf 1130514568285077542) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 981890277923356696) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 8043699245025388494892) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 9150539935839179931724) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244383) (lf 792714901499052040) (lf 3244383) (lf 3244383))) (node (node (lf 15436406946) (lf 819740897712701468) (lf 15436406946) (lf 15436406946)) (node (lf 112713566560397) (lf 109958276907060) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 1035951066711900256) (lf 958549) (lf 958549)) (node (lf 85771235426332) (lf 693631314737446924) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 286727) (lf 119856096297000) (lf 738671705165316116) (lf 286727)) (node (lf 94569476931722) (lf 8264961085922410414108) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 119853881704500) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410180968632) (lf 138002266234954) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 95118293049477) (lf 954868679756480523) (lf 7453250302382673575962) (lf 95118293049477)) (node (lf 12282388627) (lf 819749693805658152) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 9371972910223507357750) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 137999849668630) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 1144000075715018776) (lf 909823888060923952) (lf 116558232961156)) (node (lf 175926223028272) (lf 1117015860944044072) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 9150566950839874437184) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473723) (lf 909823890007081008) (lf 3473723) (lf 3473723))) (node (node (lf 123158188507292) (lf 116555346771992) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120437257) (lf 125355869110316) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176132714901618730) (lf 1117004865827848268) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3309935) (lf 1071947978161569800) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 1008900883859898412) (lf 7453232284685629177876) (lf 1597603)) (node (lf 11068532859376786243596) (lf 7822284264148849655836) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724066449) (lf 16643981364) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105589) (lf 16443179016) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 13691347020) (lf 7674611236765148987428) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 426024) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 981894675969933370) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 138001058578458) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 3892740120) (lf 127555697705054) (lf 85232590831888008332066826)) (node (lf 17248559289) (lf 918828887084269612) (lf 17248559289) (lf 17248559289)) (node (lf 9003074085041039229092) (lf 8265096218100487585864) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342661) (lf 1103492972131467326) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 139646433312792) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 100062672109620) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584176538449985582) (lf 126458065109076) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375485) (lf 909834881834975240) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 125353654517812) (lf 7453340371076686266388) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 9150503880653881835548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 7822284278442500816950) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529086) (lf 137998104707084) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 1144034161448697946) (lf 8560081975002093977638) (lf 11879456909)) (node (lf 32439015923739) (lf 125351036928040) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 1026940568519524410) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 1130517866685792292) (lf 3490077) (lf 3490077))) (node (node (lf 10537361557) (lf 100062672109592) (lf 10537361557) (lf 10537361557)) (node (lf 55530505183301) (lf 1026915279751823404) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 126457259802696) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 1130534362313244752) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 6715389547731715719196) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162635) (lf 918839882200645684) (lf 59928820162635) (lf 59928820162635)) (node (lf 811059) (lf 1035947768177016922) (lf 811059) (lf 811059)) (node (lf 9328558104) (lf 7674512144379207122956) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 106507) (lf 1116992772475125814) (lf 104465953177622) (lf 106507)) (node (lf 91880723694654925561987088) (lf 8412724189696705167388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2040009) (lf 8265096208204882935862) (lf 2040009) (lf 2040009)) (node (lf 3227907) (lf 1130534357749841932) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465171) (lf 16643981323) (lf 909828291207708714) (lf 29139004465171)) (node (lf 69823216705591) (lf 1117004865827602472) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 17046683706) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 1130534359494672422) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 1116998268757737496) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 112161729380396) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835915977) (lf 8486484170782192386124) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 1044916484389896200) (lf 3408225) (lf 3408225))) (node (node (lf 26940786663461) (lf 918820090991247388) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 981896874993221684) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007253) (lf 136354475212896) (lf 2007253) (lf 2007253)) (node (lf 864776894657298443) (lf 7453232280287582666764) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548883) (lf 1138728) (lf 828747003763834900) (lf 548883)) (node (lf 1417261) (lf 864776894657544220) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 1026943867054456884) (lf 1695947) (lf 1695947)) (node (lf 1007707) (lf 137998104625160) (lf 1007707) (lf 1007707))) (node (node (lf 6346382602072256233604) (lf 12886040640) (lf 936849887898239002) (lf 6346382602072256233604)) (node (lf 11363716796102272647188) (lf 954857684640038952) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 137453651968154) (lf 1116992771199942710) (lf 137453651968154) (lf 137453651968154)) (node (lf 3260685) (lf 138001460477974) (lf 3260685) (lf 3260685))) (node (node (lf 84022336846697872777953286) (lf 105557411561496) (lf 909831590682116158) (lf 84022336846697872777953286)) (node (lf 12953575613) (lf 15301640232) (lf 12953575613) (lf 12953575613)) (node (lf 107598678076771388835266596) (lf 126456722931776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 138000521216048) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 14630469656) (lf 2617548835) (lf 2617548835)) (node (lf 1477224663142137864) (lf 11543593004) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315742765) (lf 8265123246295321624660) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 101166881308680) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 828755799856988180) (lf 1409359877)) (node (lf 95119232770189) (lf 9371810766343270563868) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 900819985864540214) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007277) (lf 138001863180296) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 1008922874092453972) (lf 8560081973902582349860) (lf 1302667)) (node (lf 855785096552530086) (lf 900819985864507432) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305045) (lf 981896874993221690) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 1130517866014703642) (lf 3424537) (lf 3424537))) (node (node (lf 120407060603027) (lf 116553870114840) (lf 8560226106682844512324) (lf 120407060603027)) (node (lf 5033730115) (lf 11543150636) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 8412697192288196706376) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 1103509464806129726) (lf 3162443) (lf 3162443))) (node (node (lf 29139809902627) (lf 774704900767809564) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291179273090748661770) (lf 105557411708980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 1144030862041235540) (lf 16040902862) (lf 16040902862)) (node (lf 3473789) (lf 1044949469739221000) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 136348770959412) (lf 7674755343157132083220) (lf 188423)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 105565330604086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140754603163838) (lf 1130496974353940492) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 14027202705) (lf 15033524320) (lf 936849888703545382) (lf 14027202705)) (node (lf 11585104749883086422042) (lf 900825483422728232) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1144034160575987770) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1130534359360454692) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 105557411708952) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1144008871808286764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 136352864600136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539285) (lf 666609712007053320) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 51132727140421) (lf 1026926274868150324) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007267) (lf 1117012562409242714) (lf 2007267) (lf 2007267)) (node (lf 105557411430411) (lf 882782497342144524) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 1155211) (lf 116553870163979) (lf 127555697704982) (lf 1155211)) (node (lf 106114751766673) (lf 1026906484061798428) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 9371900852629469298742) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1130494775867523092) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 774704900767711256) (lf 7453340383171314171946) (lf 46731190542357)) (node (lf 96114251527134608856825886) (lf 116555346772008) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789635) (lf 7822338327135587500096) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 1103492970789290026) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 1008916274136809496) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 8265096202707324796972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 9371927886321861476428) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539297) (lf 909811792090447880) (lf 3539297) (lf 3539297))) (node (node (lf 57727649128487) (lf 1026906483658752028) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132676) (lf 13690830900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800679) (lf 1144039658134257764) (lf 8523800679) (lf 8523800679)) (node (lf 981870490002604060) (lf 7453277316283856453644) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1204357) (lf 819749699509993516) (lf 6493992585651732906004) (lf 1204357)) (node (lf 59926403964965) (lf 981870486714007580) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 1144037459110920244) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007725) (lf 134701180551176) (lf 1007725) (lf 1007725))) (node (node (lf 7527046286980775231620) (lf 1008916277022687304) (lf 7674755346455666966554) (lf 7527046286980775231620)) (node (lf 34638307680279) (lf 1116987273641295912) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241869901) (lf 9372062982216054931510) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 134705744510998) (lf 3211535) (lf 3211535))) (node (node (lf 1261021641035644936) (lf 327704) (lf 936856486981271620) (lf 1261021641035644936)) (node (lf 12953575601) (lf 1144040757645852712) (lf 12953575601) (lf 12953575601)) (node (lf 128108474425509) (lf 139650862661696) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375425) (lf 138001461477438) (lf 3375425) (lf 3375425))) (node (node (lf 6644129827) (lf 1144037459110920216) (lf 6644129827) (lf 6644129827)) (node (lf 15638012101) (lf 139649520484396) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 9150566961834990714964) (lf 15906676941) (lf 15906676941)) (node (lf 3408249) (lf 104465953177608) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 105557411659787) (lf 7453277320681902964756) (lf 2483134469)) (node (lf 130304007577741) (lf 9371846795140289593372) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1008906378532044854) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 138002668584968) (lf 1941693) (lf 1941693))) (node (node (lf 1187857) (lf 1144030862041055243) (lf 1044936279626416164) (lf 1187857)) (node (lf 104465887019174) (lf 1026920777309929512) (lf 104465887019174) (lf 104465887019174)) (node (lf 14832803997) (lf 1117004865827602490) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 1103473179177041956) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 126450682724376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 13208400242012188368994) (lf 9371927884122838220872) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342667) (lf 1130534361507938372) (lf 3342667) (lf 3342667))) (node (node (lf 55528357437477) (lf 954848888546983964) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 119852807700532) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007735) (lf 8412724223781565628506) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 900819990360948790) (lf 909811792090447894) (lf 40134926016521)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 4228243495) (lf 4228243495)) (node (lf 14832803989) (lf 109963377180726) (lf 14832803989) (lf 14832803989)) (node (lf 17249067201) (lf 1130507969470382092) (lf 17249067201) (lf 17249067201))) (node (node (lf 5570207763) (lf 15301640203) (lf 7453340380972290916390) (lf 5570207763)) (node (lf 105565801250972) (lf 1026926274868150312) (lf 105565801250972) (lf 105565801250972)) (node (lf 1843421) (lf 125351439925306) (lf 1843421) (lf 1843421)) (node (lf 3162411) (lf 134702523793446) (lf 3162411) (lf 3162411))) (node (node (lf 12684861589) (lf 7114014744) (lf 12684861589) (lf 12684861589)) (node (lf 125907840311491) (lf 864785693569187884) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 8412670172889455689804) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473755) (lf 936825693675814920) (lf 3473755) (lf 3473755))) (node (node (lf 88859811084653856798556166) (lf 8486276978811053899804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 1144019866924613684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859763) (lf 9372063002007264231514) (lf 1859763) (lf 1859763)) (node (lf 119852807421963) (lf 6272586616372495335436) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 1155085) (lf 123154631229498) (lf 936859778536783894) (lf 1155085)) (node (lf 12886352016) (lf 9371981903129110954012) (lf 12886352016) (lf 12886352016)) (node (lf 51133398212635) (lf 9371927874227233570870) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 138001058529300) (lf 3514795) (lf 3514795))) (node (node (lf 46732801122309) (lf 864776894657298456) (lf 8560199070791429079082) (lf 46732801122309)) (node (lf 140200686117023) (lf 1008926169741606952) (lf 140200686117023) (lf 140200686117023)) (node (lf 1035953273856082082) (lf 112163071557696) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 1103509463463952426) (lf 3522869) (lf 3522869))) (node (node (lf 12953313437) (lf 1144024264971190296) (lf 12953313437) (lf 12953313437)) (node (lf 15503843529) (lf 9150539918246993887276) (lf 15503843529) (lf 15503843529)) (node (lf 61030211084331) (lf 123158993305676) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 909817289648668680) (lf 3457381) (lf 3457381))) (node (node (lf 57727112224777) (lf 1116978477548339228) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854107422429315212) (lf 1008922871206674484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583272) (lf 136354877866086) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1144000075715018763) (lf 909828289194442764) (lf 1144000075715018763) (lf 1144000075715018763)))))) (node (node (node (node (node (lf 155653) (lf 105557411561483) (lf 7674755338759085572108) (lf 155653)) (node (lf 90068884478223274941366282) (lf 7527091322972686172188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1117009263874179124) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 139654620758136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 95118293082253) (lf 136348770959418) (lf 828753601236353050) (lf 95118293082253)) (node (lf 3557187603) (lf 139648446742556) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961242) (lf 8486529194683838267446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 1130534358286712852) (lf 3227913) (lf 3227913))) (node (node (lf 85771907383428) (lf 85769020735512) (lf 7453340386469849055280) (lf 85771907383428)) (node (lf 139650796011678) (lf 1026943867054456872) (lf 139650796011678) (lf 139650796011678)) (node (lf 55531981545509) (lf 9371900858127027437632) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359035) (lf 1103489672657010736) (lf 3359035) (lf 3359035))) (node (node (lf 15101075601) (lf 981901273039798296) (lf 15101075601) (lf 15101075601)) (node (lf 126457663258818) (lf 8412724198492798189612) (lf 126457663258818) (lf 126457663258818)) (node (lf 109412288176133265261609002) (lf 126457528238156) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 909818389160312840) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597579) (lf 918828891312324652) (lf 8560027921910960783380) (lf 1597579)) (node (lf 59926403915789) (lf 1116978477548388380) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858317001) (lf 868404) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 138000118136840) (lf 2056429) (lf 2056429))) (node (node (lf 253963) (lf 1026932874555457612) (lf 8560036937906308562980) (lf 253963)) (node (lf 65424633159703) (lf 116553870114856) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 12885426234) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 765696606900404250) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 94565113888792) (lf 114361558089808) (lf 50031738724379)) (node (lf 12953559217) (lf 819749693805723692) (lf 12953559217) (lf 12953559217)) (node (lf 128108474179749) (lf 8412634141893413404744) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 134705745166440) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1144040757645852696) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 954863182198259764) (lf 15638077641) (lf 15638077641)) (node (lf 69826438324327) (lf 1026937270387376212) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 127555697704968) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 119852807651339) (lf 936849887495585812) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 8486421093999130017820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1144014369366425654) (lf 1744981) (lf 1744981)) (node (lf 69826975227967) (lf 138004682096648) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5435957257) (lf 14630469643) (lf 7453250308979743342630) (lf 5435957257)) (node (lf 136352328261814) (lf 116553870164008) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701855) (lf 1117009263874179130) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375389) (lf 138001058660388) (lf 3375389) (lf 3375389))) (node (node (lf 1279072873654468620) (lf 100059450884120) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15235375299) (lf 9150404810258172526636) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 125357748158536) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 1130534361910591562) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 10469310492) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 136347495383092) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 9371954915616207143002) (lf 1007699) (lf 1007699)) (node (lf 85771235328024) (lf 7010429357724455305228) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 79791760605869319544422404) (lf 1026920779927552054) (lf 909820588183601174) (lf 79791760605869319544422404)) (node (lf 35737416622125) (lf 119857237147676) (lf 35737416622125) (lf 35737416622125)) (node (lf 2040021) (lf 112162400469046) (lf 2040021) (lf 2040021)) (node (lf 3162371) (lf 137998105296908) (lf 3162371) (lf 3162371))) (node (node (lf 97866870849683) (lf 868363) (lf 8781695105466144456742) (lf 97866870849683)) (node (lf 69823350956087) (lf 1008918473160097832) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 136347495776314) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 1130517866820010022) (lf 3391789) (lf 3391789))) (node (node (lf 8117414155484147122316) (lf 1026926274868150296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 8265060173910305767468) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 9371900864724097204300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277151) (lf 101165002031112) (lf 3277151) (lf 3277151))) (node (node (lf 126456052375714) (lf 85765799706652) (lf 126456052375714) (lf 126456052375714)) (node (lf 121509793849485) (lf 13422362676) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 126458870415456) (lf 958517) (lf 958517)) (node (lf 85765396856843) (lf 8781343810401557757964) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 155659) (lf 123154631229480) (lf 101165002047508) (lf 155659)) (node (lf 11544125578) (lf 8412535038512355262492) (lf 11544125578) (lf 11544125578)) (node (lf 14027448523) (lf 14630469684) (lf 14027448523) (lf 14027448523)) (node (lf 2056315) (lf 16845283422) (lf 2056315) (lf 2056315))) (node (node (lf 112710479093893) (lf 981890277923356683) (lf 8560054946807259938842) (lf 112710479093893)) (node (lf 100067571941522) (lf 94561892663336) (lf 100067571941522) (lf 100067571941522)) (node (lf 137453719216330) (lf 126456051843126) (lf 137453719216330) (lf 137453719216330)) (node (lf 3178765) (lf 138000118136854) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 94560953106456) (lf 8560199074089963962416) (lf 954848892909928580)) (node (lf 21475369022) (lf 1144037459110920232) (lf 21475369022) (lf 21475369022)) (node (lf 107598678076773038304280644) (lf 9371927879724791709760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 1130514568956166192) (lf 3506491) (lf 3506491))) (node (node (lf 123158188507280) (lf 14227767320) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729259970569) (lf 9150611975841031946284) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1144026463994724428) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 792726996127137800) (lf 3342703) (lf 3342703)))) (node (node (node (lf 873787397950750852) (lf 94565113888779) (lf 7674593213570546450452) (lf 873787397950750852)) (node (lf 97318390292645) (lf 8043645193033766928412) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 17046683700) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 16845832200) (lf 2105581) (lf 2105581))) (node (node (lf 1187979) (lf 1144026463994478603) (lf 8560054952304818077732) (lf 1187979)) (node (lf 105015777091763) (lf 136347495333928) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 13422362682) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 1130507970409906202) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 105557411659800) (lf 1071984267011932264) (lf 85232590957989897477251082)) (node (lf 17248559281) (lf 954857684640104492) (lf 17248559281) (lf 17248559281)) (node (lf 9003056068993060733092) (lf 8412670170690432434248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424585) (lf 1130514569895690302) (lf 3424585) (lf 3424585))) (node (node (lf 15235113123) (lf 16643981336) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 12214255668) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 9371981933915436531796) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391869) (lf 936856480001851400) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 425991) (lf 7674701299961603538964) (lf 13221798021)) (node (lf 3288719403) (lf 9371864809538799108124) (lf 3288719403) (lf 3288719403)) (node (lf 51132995510293) (lf 8043645207327418089526) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902398014) (lf 1130488178260787212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14026940557) (lf 1026943869671735392) (lf 855785095410728998) (lf 14026940557)) (node (lf 11585104751532957909034) (lf 7114014760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658228184424664121374) (lf 119853881704506) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 137999715909668) (lf 3522845) (lf 3522845))) (node (node (lf 10537361549) (lf 12214255640) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 94565114003500) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 13422641224) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 138004682096734) (lf 3424597) (lf 3424597))) (node (node (lf 125355399856260) (lf 774704901707366428) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 954868679756480564) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 126458467762266) (lf 679987) (lf 679987)) (node (lf 100064886702104) (lf 666609716973174796) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 221195) (lf 1144014369366392843) (lf 111063023042582) (lf 221195)) (node (lf 11215841098488869093392) (lf 1008892085552283676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101239497) (lf 8412670160794827784246) (lf 15101239497) (lf 15101239497)) (node (lf 3252619) (lf 137998641578004) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122323) (lf 16644137080) (lf 936849888971980842) (lf 46732801122323)) (node (lf 69823216705583) (lf 981901273039798312) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913024067) (lf 1144050653250650170) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 1130500274902138922) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 1144019866924613656) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 9150503889449974857772) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899593) (lf 981896876067078220) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440993) (lf 12348211208) (lf 3440993) (lf 3440993))) (node (node (lf 22542605918217) (lf 954848888547082268) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 1008918473160097844) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523817079) (lf 139653010145376) (lf 8523817079) (lf 8523817079)) (node (lf 954848888546885643) (lf 828755799320117260) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 548899) (lf 136348770959400) (lf 7453178241490100633620) (lf 548899)) (node (lf 26941055131685) (lf 900805692213379100) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 123152416636980) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 137998641561608) (lf 1007675) (lf 1007675))) (node (node (lf 7526974222789667537028) (lf 1144019866924613643) (lf 101165405290522) (lf 7526974222789667537028)) (node (lf 1387172460461588500) (lf 1008900880973791272) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810525) (lf 1144014369366818870) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 134703730999318) (lf 3293453) (lf 3293453))) (node (node (lf 10256524826167014998022) (lf 116553870016536) (lf 936853188446388286) (lf 10256524826167014998022)) (node (lf 106115691389105) (lf 1117018059967332392) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304034852) (lf 12885770304) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277119) (lf 1103509463866605616) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 1117012562409111576) (lf 2885984291) (lf 2885984291)) (node (lf 12101532530700077006856) (lf 1116987273641803820) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315693645) (lf 8412697198885266473044) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 909823886718533640) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483101701) (lf 1116987274916986924) (lf 7453250299084138692628) (lf 2483101701)) (node (lf 97318390243469) (lf 7527172387765978988572) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 918834384642457654) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 134703730999304) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 116557561544788) (lf 8781442902787499622436) (lf 1695883)) (node (lf 104465954169010) (lf 918834384642424872) (lf 104465954169010) (lf 104465954169010)) (node (lf 15101305037) (lf 1008918473160097850) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 137999044821018) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 119852807651352) (lf 8560226109981379395658) (lf 711654513434574986)) (node (lf 5570601027) (lf 1116987273641361452) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 981894677043822664) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 1130531062570352702) (lf 3195211) (lf 3195211))) (node (node (lf 29140078338083) (lf 85765396955164) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385855918090) (lf 109955995090996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17047609550) (lf 136353669906516) (lf 17047609550) (lf 17047609550)) (node (lf 3506557) (lf 1071984262045827080) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 139646432870411) (lf 909808494898135060) (lf 319495)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 9150449851752004452406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204511707326) (lf 1103478675124649996) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1204243) (lf 1117015860944044043) (lf 101166210596902) (lf 1204243)) (node (lf 12953559213) (lf 918839882200645672) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 1026943867054456890) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 1130496976098770982) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 116553870163992) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115943860034904068) (lf 7527136367765052981292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498697) (lf 139651399532616) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 101164465094664) (lf 3359067) (lf 3359067))) (node (node (lf 56628540153895) (lf 8043555121041219354652) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162629) (lf 105560230330420) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007219) (lf 1144034160576118874) (lf 2007219) (lf 2007219)) (node (lf 112159514787864) (lf 909804095509020684) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1269899) (lf 116557561364538) (lf 909831583300042774) (lf 1269899)) (node (lf 105564995944592) (lf 125354795368476) (lf 105564995944592) (lf 105564995944592)) (node (lf 52233044189211) (lf 8265123229802647207990) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 1130496974890811412) (lf 3350935) (lf 3350935))) (node (node (lf 29138736029701) (lf 85765396856856) (lf 7453367404769078444074) (lf 29138736029701)) (node (lf 96114251527134608588390430) (lf 14227767336) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 8043699256020504772672) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 1130514568553513002) (lf 3424565) (lf 3424565))) (node (node (lf 1302683) (lf 1026930672914726936) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 8412670155297269645356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 8412724216084984234060) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375461) (lf 747687700647411720) (lf 3375461) (lf 3375461))) (node (node (lf 57727112241161) (lf 1035913683047710748) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 1117004865827602484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800631) (lf 136354743648356) (lf 8523800631) (lf 8523800631)) (node (lf 85771235967004) (lf 8560081960708442816524) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1335429) (lf 94561892663307) (lf 828752501322055700) (lf 1335429)) (node (lf 59926403964941) (lf 1008892084880883740) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 125351439925300) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007709) (lf 137999715434504) (lf 1007709) (lf 1007709))) (node (node (lf 139275) (lf 13422911560) (lf 909811793433018394) (lf 139275)) (node (lf 30239992635415) (lf 100059182432296) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 900825483422728250) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 138004279394326) (lf 3244303) (lf 3244303))) (node (node (lf 153933305790484) (lf 94561490010136) (lf 1044942878038360132) (lf 153933305790484)) (node (lf 141300197744817) (lf 868392) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681093) (lf 9372062987713613070400) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408193) (lf 138002266783818) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 125351439925272) (lf 11208532131) (lf 11208532131)) (node (lf 1712329) (lf 100059450884148) (lf 1712329) (lf 1712329)) (node (lf 15906676909) (lf 9371927890719907987540) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 107764488110088) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 109955995041803) (lf 8560081965106489327636) (lf 4630618117)) (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933443) (lf 1026920777309962294) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 16845094920) (lf 1810621) (lf 1810621))) (node (node (lf 1140957193) (lf 1144030862913814612) (lf 7453340379872779288612) (lf 1140957193)) (node (lf 136902151184567) (lf 1035927976698888232) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 981901273039798330) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 1130494776941264932) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 7113965592) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8264961094718503436332) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 8412724213885960978504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 1103496271471706186) (lf 3457357) (lf 3457357))) (node (node (lf 55528894308389) (lf 981870486713860124) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 123151745237044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 8486511200076538052698) (lf 974947) (lf 974947)) (node (lf 3408255) (lf 6124985642184786214924) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40134926082057) (lf 918834388870463542) (lf 909817289648668694) (lf 40134926082057)) (node (lf 7449468967) (lf 9371900838335818137628) (lf 7449468967) (lf 7449468967)) (node (lf 14295802005) (lf 9371846809433940754486) (lf 14295802005) (lf 14295802005)) (node (lf 17249018081) (lf 909804098395127820) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 15301959780) (lf 7674755353052736733222) (lf 1812127763)) (node (lf 1564735) (lf 12885426216) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 15301640250) (lf 15101305041) (lf 15101305041)) (node (lf 3195179) (lf 138001058676774) (lf 3195179) (lf 3195179))) (node (node (lf 14832345237) (lf 475160) (lf 14832345237) (lf 14832345237)) (node (lf 125908377182403) (lf 105564659515436) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273269289) (lf 8486457149184428113996) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490139) (lf 738671705165299720) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952352403462) (lf 774704904928591900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 918844280247222324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 137455329886386) (lf 1026943867457142880) (lf 137455329886386) (lf 137455329886386)) (node (lf 119856096296984) (lf 828747003226963980) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 42334217805837) (lf 9329000506) (lf 111056983244822) (lf 42334217805837)) (node (lf 105564995944592) (lf 10469851164) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909905947) (lf 8412724203990356328502) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 1130507970007253012) (lf 3547567) (lf 3547567))) (node (node (lf 83417800140907063963435012) (lf 954848888546885656) (lf 8560226092389193351210) (lf 83417800140907063963435012)) (node (lf 140200551833759) (lf 119853881704488) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 8043735284817523802176) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1130531061228175402) (lf 3359031) (lf 3359031))) (node (node (lf 15100797085) (lf 954875276826345496) (lf 15100797085) (lf 15100797085)) (node (lf 1892553) (lf 9371900847131911159852) (lf 1892553) (lf 1892553)) (node (lf 59930564976683) (lf 9150593979034708475980) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 1044925280483049480) (lf 3506533) (lf 3506533))) (node (node (lf 57727649128457) (lf 1144000075715215388) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 1026937269984591924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583272) (lf 139653412798566) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 94567328481320) (lf 936849886958714892) (lf 94567328481320) (lf 94567328481320)))))) (node (node (node (node (node (lf 286725) (lf 112159514787880) (lf 909804096851623948) (lf 286725)) (node (lf 90068884532267570048622602) (lf 7822239228152575868956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 1144030862041055284) (lf 6375989323) (lf 6375989323)) (node (lf 17249018041) (lf 137999045009434) (lf 17249018041) (lf 17249018041))) (node (node (lf 112710479126669) (lf 139646432919563) (lf 7453232287984164061210) (lf 112710479126669)) (node (lf 3959873587) (lf 9372062967922403770396) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 1026920777712959542) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 137999044263958) (lf 3260681) (lf 3260681))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 7453367408067613327408) (lf 954848892909928580)) (node (lf 1581121) (lf 123152416636968) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 8265123235300205346880) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 909823889604427824) (lf 3391803) (lf 3391803))) (node (node (lf 105563720745104) (lf 1026937269984591896) (lf 105563720745104) (lf 105563720745104)) (node (lf 1646665) (lf 123156845821996) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 9371981929517390020684) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457387) (lf 936839987327189000) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 6494001592850987663380) (lf 1335443)) (node (lf 11068532859376786292772) (lf 1144000075715264540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 136347495776308) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056413) (lf 134701985955848) (lf 2056413) (lf 2056413))) (node (node (lf 385035) (lf 112159515033676) (lf 8781397866791225835556) (lf 385035)) (node (lf 11437512784544503578662) (lf 123151745187880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 1116998268757737530) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 1130496975293464602) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 11543085080) (lf 1044949475108126800) (lf 50031738740763)) (node (lf 12953526449) (lf 864785690750517292) (lf 12953526449) (lf 12953526449)) (node (lf 130307497435301) (lf 112163608428616) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 138004682702958) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 868376) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1008906378532012084) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 125358553464916) (lf 69826438324303) (lf 69826438324303)) (node (lf 3187075) (lf 130854232637448) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 119856096297012) (lf 1044936278552674324) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 918820093004709916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132995625029) (lf 7379562420672666271798) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438225983) (lf 1103463281961631756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 14630871130) (lf 828759099599880230) (lf 5436219409)) (node (lf 16644571321) (lf 119852807700520) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451407) (lf 1144030862041055290) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 1130507971080994852) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 954863182198259736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 9150611991234194735176) (lf 15638257831) (lf 15638257831)) (node (lf 3277139) (lf 138002668699728) (lf 3277139) (lf 3277139))) (node (node (lf 125905692565637) (lf 1116978477548240924) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 139646432919604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007667) (lf 1026940568922259546) (lf 1007667) (lf 1007667)) (node (lf 9328459800) (lf 7231790286609372577804) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 79791760605869320014209030) (lf 100064887128118) (lf 909823886718533654) (lf 79791760605869320014209030)) (node (lf 35737416605737) (lf 9150566931048665137180) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843401) (lf 9371864823832450269238) (lf 1843401) (lf 1843401)) (node (lf 3187075) (lf 1103509461450686476) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1138794) (lf 7453277332776530870314) (lf 1220629)) (node (lf 69823350956079) (lf 1026932871938015272) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 139646433312826) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 137999850127398) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 105560230330392) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 8412634126500250615852) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 8265123241897275113548) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 855765297221763080) (lf 3318163) (lf 3318163))) (node (node (lf 15436529831) (lf 864776894657495068) (lf 15436529831) (lf 15436529831)) (node (lf 130306155323589) (lf 1144024264971190324) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 15033253984) (lf 2040053) (lf 2040053)) (node (lf 85771235524636) (lf 8560027917512914272268) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 286731) (lf 9329000488) (lf 909808493555531796) (lf 286731)) (node (lf 94569476931722) (lf 100066027552796) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712335) (lf 1117012562409111604) (lf 1712335) (lf 1712335)) (node (lf 1040507) (lf 134705744666728) (lf 1040507) (lf 1040507))) (node (node (lf 112711552835717) (lf 1008911876090232843) (lf 7453277323980437848090) (lf 112711552835717)) (node (lf 1387172460461703204) (lf 864785690750451752) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 137453719216282) (lf 9371981917422762115126) (lf 137453719216282) (lf 137453719216282)) (node (lf 3195149) (lf 138000520839190) (lf 3195149) (lf 3195149))) (node (node (lf 116558702747780) (lf 3489988632) (lf 8781695110963702595632) (lf 116558702747780)) (node (lf 21475369008) (lf 1035953265466703912) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280612) (lf 123158187999296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 1103496269726875696) (lf 3522875) (lf 3522875))) (node (node (lf 123158188490896) (lf 1117009263874179096) (lf 123158188490896) (lf 123158188490896)) (node (lf 57729796874249) (lf 9371972904725949218860) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742821) (lf 136353133035596) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 101166478606344) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 94567328989228) (lf 8560036929110215540756) (lf 1089541)) (node (lf 97318390292621) (lf 105563585773596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322191048) (lf 1144050653250650164) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 138001460477960) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 981901273039798283) (lf 828759099465662500) (lf 1302673)) (node (lf 101717107957927) (lf 139646432870440) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 1117002666804314170) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 1103492969715548186) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 109955995041816) (lf 7674755366246876266558) (lf 85232590957989897410068490)) (node (lf 9445602264933595545776) (lf 1008900880973856812) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074083391570215076) (lf 116561655005256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 1130517868430622782) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 17046683672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1116992771199516724) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203773452495) (lf 14227947604) (lf 140203773452495) (lf 140203773452495)) (node (lf 3416479) (lf 936859778536783880) (lf 3416479) (lf 3416479)))) (node (node (node (lf 882795696851353733) (lf 425995) (lf 7453367392674450538516) (lf 882795696851353733)) (node (lf 3288719399) (lf 8043735265026314502172) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879364) (lf 8265006136212335362102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140754603163886) (lf 1130493675819008012) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1450129) (lf 123154631311456) (lf 882806693175001126) (lf 1450129)) (node (lf 11585104751532957909018) (lf 475176) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357932668928030) (lf 14630469690) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178789) (lf 1103509463061299236) (lf 3178789) (lf 3178789))) (node (node (lf 12684861595) (lf 1116992771199516696) (lf 12684861595) (lf 12684861595)) (node (lf 55531042086981) (lf 11543199788) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999206) (lf 1117002666804592712) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473749) (lf 1103512766159634536) (lf 3473749) (lf 3473749))) (node (node (lf 1026915284114751620) (lf 7084324429206577840156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 981890277923356724) (lf 59928551710789) (lf 59928551710789)) (node (lf 111830139851395718072385586) (lf 9371981937213971415130) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3892510731) (lf 8559955859918876213260) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 352267) (lf 105557411708939) (lf 114361557975062) (lf 352267)) (node (lf 11215908654132681342992) (lf 123155772080156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950549) (lf 954863183674900534) (lf 16711950549) (lf 16711950549)) (node (lf 3260675) (lf 1130488178797658132) (lf 3260675) (lf 3260675))) (node (node (lf 15944596496389) (lf 17046683659) (lf 1044936280029069354) (lf 15944596496389)) (node (lf 69823216705567) (lf 1008922871206674472) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913024035) (lf 109964048269376) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 138001058709546) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 918844280247222296) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 9371864818334892130348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 119860458373196) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490145) (lf 111055640641544) (lf 3490145) (lf 3490145))) (node (node (lf 57727112241189) (lf 981870486713958428) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 1026932871938015284) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 126459138850916) (lf 8121147495) (lf 8121147495)) (node (lf 954848892238331932) (lf 7453250294686092181516) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432772107) (lf 6125057704176870785044) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 918820090991296540) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 15033172020) (lf 1958095) (lf 1958095)) (node (lf 2089211) (lf 16844505096) (lf 2089211) (lf 2089211))) (node (node (lf 7527046280383705464964) (lf 918844284475113544) (lf 1044936278955327514) (lf 7527046280383705464964)) (node (lf 1499191) (lf 94565113888808) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 136351656640566) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 138002265882646) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 125351036780568) (lf 1044939579503476798) (lf 10256632915856606773254)) (node (lf 12953575609) (lf 126450951569448) (lf 12953575609) (lf 12953575609)) (node (lf 130307766132963) (lf 1144019866924957760) (lf 130307766132963) (lf 130307766132963)) (node (lf 3309887) (lf 1130531061630828592) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 1144034160575987736) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 1144008871808679980) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 981901274113589332) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 1044931877552914440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 1144008871808172043) (lf 8560054943508725055508) (lf 4630585349)) (node (lf 130304007577765) (lf 7822320292945868685340) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322158224) (lf 954863182198292534) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007229) (lf 138002265882632) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 14227767307) (lf 909828290805055524) (lf 1695903)) (node (lf 101167352135846) (lf 954863182198259752) (lf 101167352135846) (lf 101167352135846)) (node (lf 15101304989) (lf 112157300195386) (lf 15101304989) (lf 15101304989)) (node (lf 3522841) (lf 1130531060154433562) (lf 3522841) (lf 3522841))) (node (node (lf 981871590655615114) (lf 123151745187864) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5570650179) (lf 819749694074175532) (lf 5570650179) (lf 5570650179)) (node (lf 61029808365607) (lf 119860189937736) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 1130534361105285182) (lf 3244363) (lf 3244363))) (node (node (lf 55528894275619) (lf 819740897712603164) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 112155286782004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017630414) (lf 139652204838996) (lf 139654017630414) (lf 139654017630414)) (node (lf 3539325) (lf 666609712141336588) (lf 3539325) (lf 3539325)))) (node (node (node (lf 22541666230281) (lf 100064886734902) (lf 8560226080294565445652) (lf 22541666230281)) (node (lf 4228243499) (lf 954848890023739420) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509764628) (lf 9371810780636921724982) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249067257) (lf 1130500272888872972) (lf 17249067257) (lf 17249067257))) (node (node (lf 1543675923) (lf 1144037459110920203) (lf 1044936279760633894) (lf 1543675923)) (node (lf 12953559197) (lf 954868679756480552) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818524) (lf 15033172026) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260711) (lf 1103478676869480486) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 119852807700504) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571876035) (lf 7822284272944942678060) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 8043735291414593568844) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 882782497342062600) (lf 3391835) (lf 3391835))) (node (node (lf 56628540203047) (lf 8264916049926136627228) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 12885426228) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 136354072559706) (lf 2056419) (lf 2056419)) (node (lf 116553869885451) (lf 936825693675896844) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 1400971) (lf 119852807700491) (lf 909834881834975254) (lf 1400971)) (node (lf 12886352044) (lf 9371972895929856196636) (lf 12886352044) (lf 12886352044)) (node (lf 51133398278219) (lf 981884781439172662) (lf 51133398278219) (lf 51133398278219)) (node (lf 3416479) (lf 1130500273425743892) (lf 3416479) (lf 3416479))) (node (node (lf 46732801155093) (lf 819740897712504856) (lf 7674755355251759988778) (lf 46732801155093)) (node (lf 96114251522628260181950494) (lf 1117009263874179112) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007363) (lf 8265060184905422045248) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 1130517867088445482) (lf 3473717) (lf 3473717))) (node (node (lf 1564831) (lf 13422362648) (lf 1564831) (lf 1564831)) (node (lf 8412670172896167501956) (lf 954857686116761644) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355080093896) (lf 8486511192379956658252) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391845) (lf 792723697592205320) (lf 3391845) (lf 3391845))) (node (node (lf 26940786647049) (lf 85769020932124) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707800064226900869260) (lf 1144026463994478644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798647) (lf 139653278580836) (lf 7986798647) (lf 7986798647)) (node (lf 10469212171) (lf 855785093665898508) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1597573) (lf 94567328596012) (lf 7010501419716539875348) (lf 1597573)) (node (lf 26941055082509) (lf 1026906483658801180) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 15301640244) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893021) (lf 134701314785288) (lf 893021) (lf 893021))) (node (node (lf 253969) (lf 954875280517398604) (lf 6494001601647080685604) (lf 253969)) (node (lf 34638307581975) (lf 3892740136) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 954868679756480570) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 138004682096662) (lf 3260687) (lf 3260687))) (node (node (lf 153933305774088) (lf 864785690750451736) (lf 1071964475802632260) (lf 153933305774088)) (node (lf 17248559295) (lf 139646433312808) (lf 17248559295) (lf 17248559295)) (node (lf 125909316706469) (lf 7822338331533634011208) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 114361558278224) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 15301640216) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 864791188308672564) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 8412724220483030745172) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 111063023042568) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 112155286732811) (lf 855785094202769428) (lf 4630683653)) (node (lf 130303739076749) (lf 8043699236229295472668) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 100062672142390) (lf 6107586627) (lf 6107586627)) (node (lf 9445858999802391134396) (lf 134705744510984) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 8560226089090658467876) (lf 3288473613)) (node (lf 12886417590) (lf 12214255656) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034767) (lf 1026937269984591930) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 1130496975964553252) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 426008) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 8412535047308448284716) (lf 15235326147) (lf 15235326147)) (node (lf 15638257891) (lf 123158724870216) (lf 15638257891) (lf 15638257891)) (node (lf 3490125) (lf 1130517869235929162) (lf 3490125) (lf 3490125))) (node (node (lf 55528894341157) (lf 1008892084880736284) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 125351036928052) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 1008926170412744794) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 6272559594774731063308) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79790579942186610048679940) (lf 954863185889493046) (lf 101166210138134) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 8265123215508996046876) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653250196) (lf 8043699250522946633782) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249018049) (lf 1130514566540247052) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 126453166194790) (lf 909818390502785062) (lf 10403094675)) (node (lf 35738356244535) (lf 13422362664) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843409) (lf 1144039658134208570) (lf 1843409) (lf 1843409)) (node (lf 3244331) (lf 1130507971215212582) (lf 3244331) (lf 3244331))) (node (node (lf 12684861581) (lf 136347495383064) (lf 12684861581) (lf 12684861581)) (node (lf 117111747322053) (lf 109962706092076) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 954875278302806092) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 747678904554258440) (lf 3539291) (lf 3539291))) (node (node (lf 127005875298467) (lf 94568469331996) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 981894675969933364) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 125359358771296) (lf 991349) (lf 991349)) (node (lf 123151744958475) (lf 7010456379322219577356) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 80999653353768227677749252) (lf 475147) (lf 6272631660065350516762) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1116978477548781596) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1008906379203444790) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1103492969312894996) (lf 3383707) (lf 3383707))) (node (node (lf 83418980732527781374738436) (lf 981870486713761816) (lf 909828291610361904) (lf 83418980732527781374738436)) (node (lf 105565935550622) (lf 14630469672) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930430972003) (lf 8412670166292385923136) (lf 59930430972003) (lf 59930430972003)) (node (lf 3408183) (lf 1130534359763107882) (lf 3408183) (lf 3408183))) (node (node (lf 12953297041) (lf 1026932871938015256) (lf 12953297041) (lf 12953297041)) (node (lf 1695939) (lf 8265123224305089069100) (lf 1695939) (lf 1695939)) (node (lf 61030076801067) (lf 9371954907919625748556) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539301) (lf 1071946878649925640) (lf 3539301) (lf 3539301))) (node (node (lf 1400875) (lf 819740897981153308) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1035944469373550644) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 16643981418) (lf 206716307161204) (lf 206716307161204)) (node (lf 9328558120) (lf 1044936278015803404) (lf 9328558120) (lf 9328558120)))))) (node (node (node (node (node (lf 548869) (lf 116557561364520) (lf 8781559983183671934988) (lf 548869)) (node (lf 90068884532267569981440010) (lf 8043600157037493141532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1008926169741606964) (lf 7449731147) (lf 7449731147)) (node (lf 16712016057) (lf 138001460928574) (lf 16712016057) (lf 16712016057))) (node (node (lf 112711552868493) (lf 139647305891898) (lf 828755800259641370) (lf 112711552868493)) (node (lf 12282388643) (lf 94561490010152) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 125356540198966) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 137999715434518) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747794) (lf 1116978477548142616) (lf 7674755358550294872112) (lf 116558702747794)) (node (lf 175926223028272) (lf 15033172008) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 119859653066816) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 1103492971191943216) (lf 3440955) (lf 3440955))) (node (node (lf 123155906789520) (lf 1035944469373550616) (lf 123155906789520) (lf 123155906789520)) (node (lf 57729796874309) (lf 1026915280154820652) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 13691076684) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 1044926379994693640) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 828753600833699860) (lf 1597587)) (node (lf 11068532857727317475340) (lf 7527136358968959959068) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556937) (lf 139646433312820) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 138000520839176) (lf 2056381) (lf 2056381))) (node (node (lf 647179) (lf 13690830859) (lf 7453250307880231714852) (lf 647179)) (node (lf 11437512784544503578646) (lf 125351036878888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241755165) (lf 1144019866924613690) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 1130500273828397082) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 100059182432280) (lf 1071971072872398928) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 900814488306352172) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229124) (lf 8043735289215570313288) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 1130511271360757822) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 136347495776280) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 1026920777309929524) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503516619794991923246) (lf 9371972926716181774420) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 909831583300042760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 125351036878859) (lf 1071957876316946452) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995624981) (lf 7527136373262611120182) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544902529118) (lf 1130484879725854732) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187981) (lf 1144034160575987723) (lf 7453277330577507614758) (lf 1187981)) (node (lf 34638576050203) (lf 123151745237032) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 1008926169741606970) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440925) (lf 1130514568150859812) (lf 3440925) (lf 3440925))) (node (node (lf 1279072873654419468) (lf 1026920777309929496) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 1008900880973905964) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911075) (lf 9371972920119112007752) (lf 16040911075) (lf 16040911075)) (node (lf 3375445) (lf 1103509466014089296) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 774704901304713244) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140427) (lf 900825483422728244) (lf 51132727140427) (lf 51132727140427)) (node (lf 811091) (lf 125358956118106) (lf 811091) (lf 811091)) (node (lf 94567328481304) (lf 7453151215494289850380) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1138699) (lf 12214951990) (lf 1044931877552914454) (lf 1138699)) (node (lf 35737416605713) (lf 9371927859933582409756) (lf 35737416605713) (lf 35737416605713)) (node (lf 2040033) (lf 8043735279319965663286) (lf 2040033) (lf 2040033)) (node (lf 3195139) (lf 1044912087619141644) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029715) (lf 136348770959466) (lf 8560081977201117233194) (lf 29138736029715)) (node (lf 69823350956063) (lf 13690830888) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181475939) (lf 16643981370) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 1103509463195516966) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 12885426200) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 918828889097732140) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608659657) (lf 8412697194487219961932) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375457) (lf 909808493555515400) (lf 3375457) (lf 3375457))) (node (node (lf 126456052375714) (lf 900805692213329948) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724033677) (lf 954875276826345524) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 1117015860944126048) (lf 2007269) (lf 2007269)) (node (lf 819740903416971292) (lf 828753600296828940) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 286739) (lf 327691) (lf 936830091722407956) (lf 286739)) (node (lf 11476942986) (lf 9371765730346996776988) (lf 11476942986) (lf 11476942986)) (node (lf 16040730831) (lf 1144034160575987764) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 134699569741832) (lf 1007723) (lf 1007723))) (node (node (lf 112711552966797) (lf 12885426187) (lf 909828290133966874) (lf 112711552966797)) (node (lf 1387172460461703188) (lf 918828887084204072) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1126020867820175514) (lf 12214681654) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244301) (lf 16845832214) (lf 3244301) (lf 3244301))) (node (node (lf 30238650343447) (lf 3892641816) (lf 882809992917844030) (lf 30238650343447)) (node (lf 106115691421881) (lf 125351439925288) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678058756990325784612) (lf 125357211287616) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211583) (lf 1130517867491098672) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 1144030862041055256) (lf 1335331) (lf 1335331)) (node (lf 1477237857751474244) (lf 126455380754476) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7315742797) (lf 139651667968076) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 909820588183601160) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 11543085067) (lf 6494019607249497178132) (lf 872488965)) (node (lf 130304007577771) (lf 9150449837458353291292) (lf 130304007577771) (lf 130304007577771)) (node (lf 8265082710607389065360) (lf 864791188308705334) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 134703328296968) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 981901276328181844) (lf 7453277329477995986980) (lf 1695889)) (node (lf 105015777091751) (lf 100059450884136) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 1144024264971190330) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 1130514567479771162) (lf 3408153) (lf 3408153))) (node (node (lf 120407194837147) (lf 112155286732824) (lf 909831584642318398) (lf 120407194837147)) (node (lf 1597507) (lf 94565113954348) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 8265123239698251857992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490121) (lf 138001460740158) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 1144050653250650136) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1144014369366392884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17047609574) (lf 1117009263874359380) (lf 17047609574) (lf 17047609574)) (node (lf 3441021) (lf 111056983244808) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 1138740) (lf 7674728321559367811092) (lf 73735)) (node (lf 4228259887) (lf 8265096193911231774748) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509879316) (lf 864791191127326774) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153061709118554302) (lf 1130494775330652172) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1712273) (lf 15033171979) (lf 909828290939273254) (lf 1712273)) (node (lf 11585104751532957843482) (lf 136347495383080) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357382577569822) (lf 1117012562409111610) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 1044925281758674980) (lf 3162407) (lf 3162407))) (node (node (lf 14832345243) (lf 1144014369366392856) (lf 14832345243) (lf 14832345243)) (node (lf 97926090784102505085681668) (lf 1116987273641410604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1144024264971468872) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 1130534363923857512) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642884) (lf 7527046286976412385308) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1008911876090232884) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 14630600794) (lf 2056437) (lf 2056437)) (node (lf 9328607256) (lf 8781316788803793485836) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 614411) (lf 112159514787898) (lf 12348801046) (lf 614411)) (node (lf 11215908654132681310224) (lf 9371954881531346681884) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354475966664) (lf 116560447045686) (lf 136354475966664) (lf 136354475966664)) (node (lf 3293443) (lf 1130493676355878932) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 85764591550488) (lf 1071957877793341482) (lf 29139004497941)) (node (lf 96111964126363120197550110) (lf 1026937269984591912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 9371846814931498893376) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 1130507971483648042) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 954873077803057176) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 8043735273822407524396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355080093924) (lf 9150566957436944203852) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 101165404733448) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 1008892084880834588) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 112157300195380) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 15301689444) (lf 8121147447) (lf 8121147447)) (node (lf 981870486713761803) (lf 8560054939110678544396) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1138821) (lf 94561490010123) (lf 6272631656766815633428) (lf 1138821)) (node (lf 24741897609229) (lf 954848888547131420) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1117015860944044084) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 137999044263944) (lf 2056411) (lf 2056411))) (node (node (lf 7527046286980976582794) (lf 954873081494143048) (lf 7453340374375221149722) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 11543085096) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869909) (lf 139650191573046) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 16845094934) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 7113867288) (lf 909834889216999492) (lf 13745439023113)) (node (lf 141300197744825) (lf 15435874344) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474425541) (lf 136352327729216) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 1130534360165761072) (lf 3350935) (lf 3350935))) (node (node (lf 3422904355) (lf 15033171992) (lf 3422904355) (lf 3422904355)) (node (lf 1646789) (lf 136350985551916) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 119860995244116) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 1071953475719790600) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 100064886702132) (lf 828759098391920660) (lf 1409392645)) (node (lf 103915728511117) (lf 109961632350236) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 981884780365168694) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941725) (lf 134704133701640) (lf 1941725) (lf 1941725))) (node (node (lf 113260302041226) (lf 14228217940) (lf 936849888569327652) (lf 113260302041226)) (node (lf 104465954168998) (lf 981884780365135912) (lf 104465954168998) (lf 104465954168998)) (node (lf 14832804045) (lf 13690830906) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 1130534358689366042) (lf 3162395) (lf 3162395))) (node (node (lf 981870491076804746) (lf 125351036878872) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6644392003) (lf 7379517379178834346028) (lf 6644392003) (lf 6644392003)) (node (lf 65428391780391) (lf 9150566955237920948296) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293515) (lf 1103509465208782916) (lf 3293515) (lf 3293515))) (node (node (lf 29140078370853) (lf 918820090991149084) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 116553870164020) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654017630414) (lf 9372062998708729348180) (lf 139654017630414) (lf 139654017630414)) (node (lf 3359103) (lf 5682263784414951669772) (lf 3359103) (lf 3359103)))) (node (node (node (lf 40133852274697) (lf 864791188308672523) (lf 101165404733462) (lf 40133852274697)) (node (lf 7449468971) (lf 116558702215196) (lf 7449468971) (lf 7449468971)) (node (lf 14832804037) (lf 8412616117599299239990) (lf 14832804037) (lf 14832804037)) (node (lf 17249067233) (lf 138001058463756) (lf 17249067233) (lf 17249067233))) (node (node (lf 1812111379) (lf 125353654567012) (lf 1071957877524906022) (lf 1812111379)) (node (lf 12684992669) (lf 981890277923356712) (lf 12684992669) (lf 12684992669)) (node (lf 193520556802128) (lf 1117015860944044090) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309863) (lf 1130500274633703462) (lf 3309863) (lf 3309863))) (node (node (lf 10537312397) (lf 125351036928024) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289283) (lf 8412580083304722071596) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 8265096220299510841420) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 909804095508938760) (lf 3440987) (lf 3440987))) (node (node (lf 88858040197222780681601030) (lf 8412490002516081475612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 1116998268757737524) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056371) (lf 139652607492186) (lf 2056371) (lf 2056371)) (node (lf 116557561364504) (lf 6051225687487578062860) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1663115) (lf 119856096297018) (lf 936856480001851414) (lf 1663115)) (node (lf 11879678096) (lf 126454307012636) (lf 11879678096) (lf 11879678096)) (node (lf 51133398278171) (lf 119858981978166) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 101165002874900) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 85765799510040) (lf 909820589526040618) (lf 46732801187861)) (node (lf 140200686117047) (lf 1144030862041055272) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007331) (lf 918839884214009920) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 138000118562858) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 1117002666804314136) (lf 12819095707) (lf 12819095707)) (node (lf 1695945) (lf 116559775957036) (lf 1695945) (lf 1695945)) (node (lf 136355080077512) (lf 1008918473831350348) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424613) (lf 101166075904008) (lf 3424613) (lf 3424613))) (node (node (lf 57727649128485) (lf 10469408796) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132620) (lf 981901273039798324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2039929) (lf 15435907174) (lf 2039929) (lf 2039929)) (node (lf 10470121500) (lf 882806691430170636) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1204363) (lf 864785690750451723) (lf 7231862348601457147924) (lf 1204363)) (node (lf 59926672416805) (lf 85769020981276) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396576851988690042896) (lf 1117018059967332404) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711434936395595868) (lf 137999849668616) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 385041) (lf 981896878281670732) (lf 828753601907441700) (lf 385041)) (node (lf 65425170161703) (lf 105557411659816) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321741) (lf 981890277923356730) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 1130493676758532122) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 954857684640038936) (lf 936859785516154954) (lf 1269787)) (node (lf 106115557171377) (lf 16643981352) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132933) (lf 8043699260418551283784) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 138002669437008) (lf 3506497) (lf 3506497))) (node (node (lf 12013838499) (lf 1144039658134208536) (lf 12013838499) (lf 12013838499)) (node (lf 1908937) (lf 900819985864507444) (lf 1908937) (lf 1908937)) (node (lf 130307430383788) (lf 123159530176596) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473785) (lf 114361557975048) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 116553870114827) (lf 882806691967041556) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 8265060165114212745244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586579) (lf 12214288438) (lf 6107586579) (lf 6107586579)) (node (lf 2089087) (lf 138004279394312) (lf 2089087) (lf 2089087))) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 8781695104366632828964) (lf 5435957261)) (node (lf 136352328261814) (lf 1144014369366392872) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 116555346772026) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 1103478676735262756) (lf 3293467) (lf 3293467))) (node (node (lf 51129237069845) (lf 136347495333912) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663171) (lf 819749697295401004) (lf 1663171) (lf 1663171)) (node (lf 128108608643239) (lf 9371954905720602493000) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 138002266046538) (lf 3178833) (lf 3178833))) (node (node (lf 88253503491431971867082756) (lf 1026906483658653724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982156300426) (lf 7114014772) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 123159932829786) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 6493920523659648335884) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760533807327459983364) (lf 981884783653765174) (lf 909818389160312854) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 8412697168098940895260) (lf 1450033) (lf 1450033)) (node (lf 1843413) (lf 8265060179407863906358) (lf 1843413) (lf 1843413)) (node (lf 17248821441) (lf 936825696159399948) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 15435874315) (lf 8560199068592405823526) (lf 12013707411)) (node (lf 35738356244511) (lf 954875276826345512) (lf 35738356244511) (lf 35738356244511)) (node (lf 2105569) (lf 15435874362) (lf 2105569) (lf 2105569)) (node (lf 3260715) (lf 1103492970520854566) (lf 3260715) (lf 3260715))) (node (node (lf 14832345229) (lf 954868679756480536) (lf 14832345229) (lf 14832345229)) (node (lf 125907840344261) (lf 7822338316140471222316) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 116561923440716) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211615) (lf 765693303332175880) (lf 3211615) (lf 3211615))) (node (node (lf 12215181474) (lf 9371720694350722990108) (lf 12215181474) (lf 12215181474)) (node (lf 114912724082829) (lf 1026930672914726964) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 9371972933313251541088) (lf 958565) (lf 958565)) (node (lf 1138712) (lf 7453178237092054122508) (lf 1138712) (lf 1138712)))) (node (node (node (lf 81000833945388945089052676) (lf 1138746) (lf 6493992588950267789338) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1144000075715657756) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 123157516910646) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 1130514567077117972) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 1026906483658555416) (lf 936849889374634032) (lf 117108525670547)) (node (lf 139650863194294) (lf 1117012562409111592) (lf 139650863194294) (lf 139650863194294)) (node (lf 57731139264581) (lf 116561118134336) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424567) (lf 138001058758704) (lf 3424567) (lf 3424567))) (node (node (lf 15100780689) (lf 13690830872) (lf 15100780689) (lf 15100780689)) (node (lf 1892547) (lf 981879283881033772) (lf 1892547) (lf 1892547)) (node (lf 61030076604459) (lf 1026932872340865100) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 792724797103849480) (lf 3457383) (lf 3457383))) (node (node (lf 58827831877675) (lf 7084369465202851627036) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 116555346772020) (lf 5436465227) (lf 5436465227)) (node (lf 206716307144808) (lf 17046683754) (lf 206716307144808) (lf 206716307144808)) (node (lf 100059182333963) (lf 7453340366678639755276) (lf 100059182333963) (lf 100059182333963)))))))
set_option maxRecDepth 524288 in
private def p35667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c760415180e6185c06e8151026d4a7614282e905994a6e06391d2a533185420785b2a5274a4c54b52978bba0a0416687030f721e5c2fd52959d4a15fc757529384be4a4c37691f31db607bc715515ba2b6385a949c1750bae185418191f325220ad2263c125098e3aca948c6150a9616ba947c40f016d4a169428302a51b1014936528b83ea3aea944c6150b654a1e0cd81c6a507178c9415285816a16ca941c28124d549d63d286d89c9b49d47268e508cd7185c8c18ef28ccb014c12880a90d3619ac36986970cca1b9c30a91d9052a0bfc940c30504dd49fe3ca86d2a4fb3a2c7398e2324f7045c0885279818202f4708527783d207bc70d5275843a085475e52738f2a1a0a938c617230638d292dc05303de496a937c051022549b68c18ee0a473014491c526b851a46a416652698f721c0a933c0cf24cb13740c55263816a0c0a930c6172305497e2f1828d237617ea91dd23b0d19497636d923ba47609aa726c2131c99496e018805ca4b318542eb817523e60ad418152578f4e1a3292ad1d504d545362e6861f229a1e3a929c043012149160368053032a4914928c2030da2493e3d386daa49b014c922524b8d2e1e9434551dd88164772339c0a90ce61a82924c69b0151491e0c7820ea48b06540ec51dd80e2185c8ee524382ae0612920c1ff19bd48f6012820e9caf460c785400980da085405e80088ddb1bb490591df23e6395c7764eff8d52044272bceff23f61bb48f9920b0c2a05d41808303052a48f472b523f80ba000c088523d9d1e085412b806d247a059c06d8051017a085412b806d247e490405b83fd2471490630b861503063c845cc8b81097e2e1291fc077105a15fc78d523d860a3aa48d191f90032009409d81c71d8602f401c921f00fa09a4346923b8f4e1ba277fd1f31dfd488603b840b016d1bb6910819b244a05d437652358f2a1aa2917c6a90f2a1a6a376c0c7244201c490e91fb0c2a0c0405b8305242a48bc1089233246a3bfc1fe840d1d1e0144376523981521a6c91bc66b0d520452376c251246202a434f826d0ce319c437652359d1e059c754400984a2185c13491d70dce002402886651d161b648c182030afe3a52919c06b00da3a92918c0c5018238e2917c19b2457010c0e3522180e248748fd861502ea0c041818305055e031c05b9215244248ac7768e8f1dfe3aa412b816700d60ff402891d7018238aa916cea702ce3a32915ceff24563b0a8e9c07102ae474a915c2131dd948a63d286a4a44f06ec5985225855e077a911c7870d79488630a8303055e3b0c90fceff03ea38aa90ec1a3041d486e30a8313055e0bfa8f0d1e10d9d48668eb91d11e95485e0b38110a42b052c8fc52138cca1a9408952118f4a1b3a907d1fd241548363d386b8a417189c3119209848a481e124920380ea480a902c2492407067410752018d7247fe3d38698a3fb05d430a8319060147ee8f98f24a3f3185c8fbc073026947d630a8302a3e718540ba8315060147c605491ef8d3647b633591eb8d52044a8f4c1772345479e35587870da94796088805d23c71a948f0c7a50cfd1a8e3d386a2a3bf01d410551dd87be0efa8edc6710dad1e0e3d68782839f1b5c05486710d3d07260e4801b039d47660ca81d6a3af09a48eac0a90dce1e9434b51d3808202428e8c617080a473e8c18f42a39b02b418151cb8336077a8e4c19b03c1471e2f58649228217e28e2c01d0052071a3d4c7a90c3d468e30b914380e604e2380c5eb22851bf605a83008cfb125c8d1467b8cf61c0233ac2cd0e061c1433e86750dde1e5c37e828d0bf607b415251a9a3521c0a0d2c1a5034e176a2fec44f0e9e17f433cc6790f41470e25084d4a38302141fd51bf868a0fea8dec123028146668cc8702a3771e648dcc7ad0de119de3cd86770e3a0c228dbc76d0cf21c7c18551b5834200aa38cc67d0e3146ce2f9864aa36319f438c830aa35f1c6437dc7b90df546b63a487ad0ed146ae306864a8de71bcc18586770e3946a63dc86eea34f0a3c8b4c61f22d21bca8d2c5dd0bf9468e21c844ea34309fc0e982a4a33f1b1c3a5c79d0e951d4e3a987b90d85193e30a864e8d6719e4359519d8e8e466e3dc8752a3331ee43cb51978d8e46563ce86f2a327009401384f8a3230b5431e518f89a610de3cd879d0ed510b621680af086d463632a8608a31717cc17182a4a3130064013836ea30f037c0815185867e13828c1c07708220cfc1e05181820600940e5517f84d61b3c8bec7a50dcd45ee30a865922f30b4c31e5177815e02d40c351758f0e1aaa8b9c38322e314f42ed516f816600aa8b6c5df0a2645ae30f877722d31e743d741a1833e06842ed51678c0e11ba8b2c59d1711458e25983f6831b12cc1fd4189831a02b40c451618c2a33928afc0cd22bb0c9413c44e180ee10441dd44db89c2136c31e515b9c6a11f471d515580ee0cec8aa5159881a0e548abc339070545561ee840b0775454e30f83090f561eb438d515189760b5c31e514f897618f28a6c7b90f5108260d18208a29717742fd850d22931e643bac7ad0ee9451e259863c891318442628489080e191a8a2c61109320eac24341e78a96079a8a1c5fb0c9245063cb913f8f721eda89ec5dd0ac617fa89dc5dd227317bc2fe51378b222c6a89ac613050a0b7416541e78346079a2fcc5dd0bf1) (ReplayFast.packedGroup 6 0x8441394e4998363922736c617080a460c74a4e4d9e020a747464e01817202ec72583251c01381600a80a923fe199a6e8c7650dc1372676092031dd536be30a81951b5e0bbc17982c7175319145d44daf8c2a1c4438a87950eca1b4c34f81db015214c420485b523a1353e6a78eb6845706741154d4f858e3bf2393c7950e4d35360e58c75833a0912612c31304f1306e038822d0415304e2d98ee897a7492c0544b93808608c4491c19d038d20ae34c80a88f7f0b1c0549201024d1ede03a921c8f373244186422b80ea08ac106475583364892382c04f017601f402f867da4e61a3a325c0db022110fe163820085db01b410041358b9e19f409a80730c4e175c3118173242a483c17682b2836317746e44135887e06c4761867d036210fc74380730c2e05cc09a81491cde045c33e817325463af449d89231c9a31d221fc67d0b9e10fc0e385d7004a066c8f482b889130994186443f80e6185c00c8173027110f61328d1285db0ae490e915f048906c633e8073163618540d781b102e6468c90a80250f7e309c0db8b9485d70b8418441b1963607e421f85dd1b921e6c3ce871d03ea06bc33e80730b9e05cc24491a3242a00943df92a3036206dc1868bd31c9a0c9477541b18cfa01cc0d78173242a468c01287bf0c2e2c6c0fc843f0bba37243cb87b90f6e1e643d687550e0a17ac019804f0c162cbc5bf882b169606c414082cd05a20bb41758203087a0154491443f963607d40d7867d00e6173c305861502e6468c90a80250912192c0db87bf172a2d2c5c9843f05762d623dfc6270c46083c123464b8b9e182c30a8c27184a2efc60982bb17a60c34170871b0e421eb439187050f7e0b342df864a8913175c15991fd243d10fe1708c1a887b1b7436d87950f4e19a434c80a9091210f421f801498370a0494182cd03ea4aa25ffc7ad0e092f863c386de93eb05dc18046f1815a09e233ece171636173c9558ea71d5227d47558e8502da093c60d8e6d03ea3a7c02381fb1d6a013c70282950c2a181c162830519c219f417989a90e22016c3ca8d4f0d52118408a80d3021119f630b86f1134e30946e8805b255a353437c84610e4636bc3a8867c8de3185c2f58dc90f321eb437892ad1276302402d85fd17c211845ff52ab99424abc65085cf0bae0c94159526b8c0e0b128fac7430e2e1a528f6c6e123171d943494e8f9d3e39ae0648e01846609ca650c0cd04f127d615791fd13e9324e03880c90466494a648d2b50e3919ce339874298eb182c30a89a912b2259417092829837385c4d281171d0927d675081ef1d4d2626481893b17fe03c44fa4903920603bc07a8a549207262407b89028bf717ec4a4c61f0f321eb43d545cf98ea306c2e789491cda05cc8d18e6b004a0a74700494999c2173c8be8ca11636324c0b991a3004a252464883251c56045c7474c91a31638546488e8ca317045c14e81df1c3d324e67085cf05d21854754918b192636c28c5c5cf19c20ba44a4861501ea309a649c463058131d663a8c1b0b9e45f46508b1b192639b40b991a3004a39e41928e7503de38060ef8e709927173c670894918ea45f46508b1b022e3a3c1928e8502e6468c7468025192307bc0ef8e8898eb173c30a8c9310ca185c63a917d1942385c0b98135030231f425f8e3a9837185c60d8c4f80e603740a481369837173c8be8ca11636385c75483251d4e07ec75a86070581252630a894905d226a25d4c5b31d6d1c0e2d98e9c8bfb177421c84970bf919e633c874e8b9f2c6c2e787031d563c6415e8325177e189c3118f01183605cc90a8ec5049206dc5a547038c2a0bfc95083151d5119d630a831305fd173e2e7918b0cea1c0c18a8c4e8e0738042e7cf190cea2ea470386750c2a324c58d85cf0baa182c3118281059a1c0c3dc86ef0f2e0a340d781bb190a14a42a78dc90c0e32426e4c5eb0bf519d68c5860b0c2a0a1433a81af1b920bfc703926b17a537266e48f191c0347d40bb8ea89bc3080c8f686dc9b930c5433a8eab18360c947804c1b80e6189c30b862304be05cc09c9215004a00640e3820f04891bfe3d687548ceb38042f982851636182c33a85e3059a1c0c383870d0f721e7439186ef0dfe1efc14682a5037607ac0e98c1b058238aa60dc60b2366173c2ea86232556306c30b8dc9097e119c6f052ab8c2e371425f84671bb5306e2b285288ceb380433a8c250c16304c8d992ab0f75304e30b8c09097e119c60946758be62c6c30585dd0cea306c2fd879925571eb4382929c9837173c2ea86230a9e157c2948c1a8ceb177414286749c030a1458d860b0c2a4aac70085dd0bde19d461352ab850a185461385e30c2a2c6c30582cd0e061ee437792ab1e324a8475452ab8b9e175430a8623184e0a340d781bb1be2181c294518b8c2a0c1417f8c8f1bfe182c14282cd0e0e1e7437f87030f721bbc7038b1b2556462c0f4828d184546c68d88702a56b1e743cd52b38d3e02a23a4c7ad0e914ac62f192ad85020a3a953c20f1ddd45f618292ad254e458236cc6d922fa09a2928c19524a24762650d2ad1941491e02991d903ae491c75252af86263aa2956c615255a0b741748d14a55b185464982e1189d4aae94e92a986121c6638c8702a54f0b8c61e52a585020a32951c07304154a860bb8302a53f063c1064e4d83fa0c9490a8e4d1caa)) (q (ReplayFast.packedGroup 6 0x2d430b829923062b5c62a429982e600243db923302ca02d4027829902ea3aa475280a90d321a743d387870d721b6c399876315ae0a8c0948eb51c990a8e30b91830c1618541518ec31d0e036c09682c70592381c7978f2b0afe0ed41d98dd300260cd419b84a70c822ea41014ec39d3a3b0c79a42a39dde19ac77b82a31df93b0e06d82c702593ad6094812b01b60b1c7484e879d223a541d683b48d43191491f46438d4202a214cc17300121edc9198165016a013c30b81751d1e3aa47438ea5058e02a434c869d0f4e1e1c35c86db0e661c4c95791831d6a3b0414c80db024d0a66163860b0936065c79f8e0908f619148b0829905e9065e24d82c70c1618542bf847d08fe0eb46728205040e0ec47058643032d3b0674b847d1d293ad67a5847d1d353aa6754825504ae2b5c79a4ea98f6e3bbc56b8c129c93304c7244ea5816a185c94491d125521c0a74dc617239d3a3e30b8f2f230611f47954e878cd611f477b4e6d8afe3caa726c0db1d15392677782571e69380632284ce853315e42be82989b5f045c0894c5580121edc0b98c4d826a4a5475b43b58afe0ed2609c25524011d0690d8f20833349cc3a041978332065c5d4c59722992b5e30a928c875b09541638011002604b41d6820685330a8414c914c957f1e5477f494f8d2e02a24a1d2ab049e3bba42bc85704b6097476e48579dd2096479a4703a3063cfa183c67f060d0a8e322847d099d0a7e14f829722990a6e2bf8cca801300240b981650162013c7428e891d2e01ac14d8e6d05463a2c1078029033a3a1c0f592af1d3a096c38181cf018202ec7248e8c8e0702d429885331d360e7c1c141cf839e0762151c009016a185438180091d2e05cc74286170c2a498474a847d0afe374c32292591d210a6e058818f032a083c74540098bae304c14d800905b60ae4151829d10ae253c06d825902ca013c55f894303223ad255fcf211e220c946258e8f185d0a8e609829b00120a742eb82db0572215c4a7804f01824abc1518f4b00d6096455f8ef7058e2aba55fc165016a02c430b820f041600a410883c123ae101c79f42a3809e096414e885701824abc4a7806b02e6059405882a3157e19142048ec0957f48646a782110415253e12c817302ca02d405886151d66491c36987950e222ea41794857853a09640b98165016a013c0f781eb129e3acc7548ea71d3e0c941158e0110ae36bc752494f83d607bc14e82591286253c79083251e21250e30a82a3058e372436b83251896315409184bf13fe05ec62646d79dda08ac76142a38c2e250c61b40099826496400481ef1e323c0419282a2801305cc92c8eab18262afc14d918b1e3200240b986d71d5521ae2bf8eee8daf185c8c18f2b08fa2b5a004c1731d5601ac0b280ad0162013c0bc83251c9a030412692af1e6a10248eb821104163bbc00482131cb2494c762429b82e621ac14d92591d550a6e435830518260a6c0f79259054702b413c8f00853721ac55f8c13016a175c30a9259057245f495380db00d6059405a804f0c2e0a6c79680c3080202a434b86990d361e943d387950cfe199c35c87330da6076429891831e5611f4094813b05460cbc003830787060e1403042a3815a02c40278015075e00b401783c30126396214dd18b1e320a8c14d92a701b60c1402791a303b21b5c3b292611e56101423e8306a34702d430a85310b6e3cd42998f330d7f181c15f43079c0e01ac0b2804f0c161a7c33786bf015204a4060813b255a0c1c00a871b066a0cdc3c8c7ad0f2217328c5d2a701b60594027918b1d6b3ad40eb518b816a18548bec25b0b663cd275ac6d70eca1ab408a4abfa4b23cba435c3051826175c16d829d057221ac4a78abe9d1f01ac12c80b1009e0b1c0918ef7041e082c60d818f0422398c0eb80bb005e01f48c586d6957f185455f82e1155d253e05681ef04f23c42435d17d053a468c12c830502e602d430a894f10d6191417084bf1d6e30e42db854106f6137475a8c31071a3ac2435c61510d605cc0b2804f0c4a185c31191831d5e10141d58c65243e02a491c869b001e1e5436981d703b63a3c29883f922b20fda90fc173016a02b40618eb11d771374685c39b0869253e8d181650c2e185403580db08fa250c1708123141e05ec4a78c81097a48e406180572306316c1cd8f3c9287036c03581650c2a310c26284bf247230e4232894300ae30c2609c1730c2e175c750925905723b747728c13243e327e30b861523460b741718cd0982702d430a8ebb1825312e30b86151896342c1748c9e9d773b9492c8edd02e63a8430b86150c8a3aec76982c719a2487e23e926c9d773b9492c8edd0c8a097490f81731d4201ac0b280b50162013c30b8615041e082c014819d04220f0475d8ee108fa342c76d83251dae030491252b9809e07ac019805ca56f0b1c17752af816a4a22909d2130cfd4ab605680b1005a00bc01a8e59255a3c9a953c0b1031e065495352ad87ce024a768cefd04563b42747c17303de07ac7478ea6a55709541258f00a55302d430a84071e964a362a585b6a47f15fc79f522583ea475a0a8c02f0062393c0a88e70a43f185c946520184ba3bf28f2c04f23fe1d9436b81d7001e00148f251ff809e1a1c356923ea3a310248e851a38c2e185463c82e1186d3b0605482f30d3a3af63c387129cdf) (q (ReplayFast.packedGroup 6 0xed606680b6800f185c8c1806b02d2013c05486990f4e1ccc0908615000e19ac26582c719a20ed40b4806b02421a643d386b91d85132e34e87870ec61a643d3873302d2048403584cb052d19ae1c2806b02d2013c054869b0f2a1b4c34c87a70d72048430b8615065e00440098383025a14c40ed81cf05d2016c4ca40078c2e460c34c87a70e661ae40b4812100d6185400386d7058e3344095813b17520ed61da866a975300245d48f248daf185c8c186990f4e1ccc090806b0c2a0a5c7658e62800f1a643d386b90d2e1e9433f8169024201ac004804f000e0044030812d025207ac163813b0dae2ea60668ba89d9719146eb4005809e02a434b87a50cfe018400281ce9d4b03340c34e59824201ac02786170c16185405983fd1d4a3cbc703816b2306105479588570e2602a434b86990f4a1e9c34586b90db61ccc76380070022004c19a8337025a396477782c90afe374c10183b30c82165c1e3914c9cb3306c1058e5904220f2c0404ec7876a0ebc77783cb18363962762c61723063cac090806b009e1894311832f000e0044198806102523c9c0f981eb02763ccc76283990a46012c64983f706e119ae3228f3e8997105c31286170c2a188c73186450996106c1d78d710cd6306c1fb4e639e7e3bdc1d78c1b0796398a752c04f024210541fe806b02d2215c0548e0b0d3a1e1c3b18ea502d20ff410f8e011d2d382e34c87a70db61ae40b4806b1d360a5c1d68e0a9d4b05a41fe8ee51c023ba2705c6990f4e1ccc35c816907fa02bc059812100d63a6c14b83af058e0f0c1e283cb02563ce4734813b008a024a5d4c32503092c7672c8c1b1ddd1d0630b86cf80ee0f02332cb171636168c590453784a2096c76b45359cc2306c77a44c79dfa306c734441d8712107210fc16900d6087a23fc0af04ed0a7e0f7826a852f1a6c3ca86d31dfa01d490e8ee905b6215c0278ed103d606440eb829d1d39087e06d829d2471048630b91831cda0a7c7a58f3f0242030405d8f111cc647f47978c1b1dee065e2bf82c719c10486736829f1e963cfc20381211e5e065c77b857f043e3b943a086ec843f39b414f8f4b032e3bdc035811f0c2a087c78881ef163a19942638aca843f002430a8ea50601065e004804f0c2a01d490e91df1dca083c18183010422096c0c7819d052a0c1476581eb03ae1b3c3d286e704d22ea2090ce6d053e3d2c203806b009e05a412e80a90d321e9c35c86db0e6604843db8ef70afe0b1c0cb8207001e049a090ce6d053e3d2c203806b02d2013c12e80a90d321e9c36d8ee502423bdc2bf82c7032a081a090c29f1dca39b47a5840700d605a4027825d015211e423f81211e2207bc03a825d01521a6c3ca86d31c16182c92a8211041a063c0ce81cf03ae3b2c29b8535052e087c8a6412180ea1a643d386670d2e1e94345829f00d6013c60d820b041e398c108818f005e0c1c03e83a902420052760d1f31db53a3e03b88869c130cec06483fa910f102c06880b6853f185c8c1829e8e2747ec79a4307805e020214fce8f1cda11f47a1847308f647440b5806b0012013c1838ef304ae3b044438f2b195202a434c869b0d3a1e9c3ca87870db61b4c3898e09053d32a60608ca8910f3bcc30a82c70c8a221c06780b69d8339b423e8f43060e3bcc12b91d102d601ac02780af1d8202a40608f0b04f20c9478d4ec19cda11f47a183071de6095c74780090c2a1a6c3ca86d31d823cac1818301052a45847048ee09d831a743c38713015e3d0c12b816b058e1914178830524c939760578278860f39b423e8f4323a205ac0358e5d1d820c1a72ec0c101763c2c60d8e5c9d1f11f479e80c31cda3d0c239847b23a205ac035804f1d1e0c1c779825701521a6434d869d0f4e1e543c386db0da61c4c14f8eff1e5638268fe86ec853f095c00486151dc20a7c795830306020a548b0429f9dc2065412b8e0902d601ac30582c70c8a080410382f50b2215f414f4307809e01d490e820f1dc200a40c7819d04b63b1c05481eb00661a5c0e787a50a620c1a747c47d1e7a030c7368f4323a205ac0358009009e18547608ef304ae02a434d87950da63c84747830306020a548b08ee1055e3c6a8b0c04f23b207bc78d83131e153c8623e8eff9e860b1c322861519d13b060598e6d08fa3d0c8e8816b00d600240278615243a083c770818f033a096c76380a903d61a6c3ca86d303ae0a541818ec1053a3caa75ad2730db93a961898f209cab030405d8e54814302840544e878e7e107a736c615082a16ca654d1fd1e151d86313862300ea082c10780b7033a1d8262ac21325252ea68fe8f108ec3032c1244299818e02da050c69b24e60182004c615016a05cc14c80bb018600247258eb123ba16cc62a4009816a185c0ba92611d0e4a2405080091e5e3cfc7a582c7053500260508e8724c205d430b86150ec2332c66880090c8a39b2004c76102ca05cc00487b724663a1c0ba80a1016a0a6406192891d861aec3ca86a91d3a036c7a4804f0c2e044c1cd805719511d860ba80b50532030c05082c717523cb2050c0b500120a6406192890f6e3bf40ba8eef1dee191474580db1dea3a1c0508165009e185c30a84cf07361d8469c879500ae47aa743c0b50532030c9308e8717523cf2743c47d0532030c7a28e4d816a2ea60568eba8547137421a42998012) (ReplayFast.packedGroup 6 0x3d2c320806d23a21aac3c3869d099602a2350c0070c2a3adc75083c704563a7c75981eb0c8a2c82265c0bb09950f1e0038c4c852f0f1c14b8e6d0f6e0eb430b80b3001204e401285d70c17077c8af82b2875b001c09a80091d623adc7479294852f001c1e38059016639b4004861710ae182c09c802501a603741079183052e10341d6460b881a3ac21e3c0b31cda002430b80590d421edc609860b0272009406e83c703c11a7e0ef869b052a2afa1e3c5310f6e304c003805901860ff409a804f0a8a0de435c806d01521a5c34f87a50eca19fc3c487030afe0f1c32285aa8e07030c0278e9d1d063d3c0188117071a017a35cc6151dfa3bdc77d8645071a354a350c0591cda215c06180b30012185c3058139004a034c06e820f23060a5e1fe8007026a013c14b806d01521a6c3ca86a90c8215fc7708e950a6a39fa320c04f1d3a3a0c29a8ee8852f0ff4059804f052e3b4c745806f053a02a4917927c8c17030c1fe80b3000e04d402786171d6e460c94a8eaf0456306c105806f1d3e392c10880a900660f2c92580808b4b05b474e8e950a6f15fc7454535853a49ea265d2151cd1131e03983b4875b001c00480bb0186398490a8eb0866f001c00486171d563bbc090c07302410a5e00380090c2e3abc7798121a47a04e202cc16d02e23a5a003c0090c2e048400380b90182030c14b83371caa3c3c03891dd19524a3c8fd86ed1dae10343b08eeb0afe2bec02c81f30b4a34ca19bd1fd052f001c06081210a6e0a5c1d683371e210eb609080070a6e0eb406180090d721a821d6c6170242132c14bc121000e030405d80c30a6e14d430b8615052e39547808f171dd601c4788921d0c8a3b5c58080070182048430b861500b207cc2d28d38852f001c05d8b1d000e02ec0618537098e002409080b90c2e185430583ad0c8a0a5a305c121000e030405d80c30a6e103429acf0f1e5a3d2429a87331e8916961ce8f148a6f4a6400380c30176030409086171e1e3cb429a84cb858e2b1400381210c2e01544aa43c9827606120dfcc9f1895001e00381bf23a23d2c20383c78c2e1c0a0dfc1bf000d0cd60c7820d0422495214dc3c30861080630b8e56800f001c09086171cda0804376829b15fa07bc760429b800e39b410086ed23f60cd4035811f009e3b5c14d922d01510a6e004804f0c2a1a6c3ca86d305363bac03a820f060637240c7829503d6075a14dc61723063c2c09084ca840339b409082010f6e14dc1e385a505350f1e73682010f6e048429b811f0791080672c8e6d10ae0804090806b009e182c3898edd0a6e0f1c0f780750a6249540e78211253d182e736885700d6013c05486970f4a1b9c10081210c2e185430585a51bae3334170826f03de3b92305ce6d10ae3ba410f8e9c8a6f185c3898eef230614da1e4cd4f0791169630b86151d9508060038e6d1e023c5c788816900d6013c12e80a90d3a1e1c3b182008a6f3cac265c57f1b9d0f26090861719990f1e30b86151bae373c2d18dca866f3c043998f16866b215c29b91fa800f048400486170c2a001c3db833507fa132c94491d1066e1c4c7a280d1016e23242d288c0866f47441e34335a3fa0cd400387b70242002430592890d420f2419b86408d433cb438980d11d1e21aa19bc617058e1ccc43b83368c83185c30a8efd1dde1a8477a460b882a182c32086b905361cce30b8615058e19146684641882a10347a4460b881a3bd219bc0b701a23d2219ac33523fa396219ad1fd066e001c19a92891e5e0f263db83c782420a6e30b8ef71e96460c163829b1e7d0cd6035804f066e001c75480a90d321e9c39987b70242185c3058615078e0f247038eef0e26460c19a8f2a87930cdc00387b70242047c00486170c2a033405b8877119219146a743c7a5120cde8fe8e59000e1edc20a8e49024201ac02786170c16185405486990f4e1ccc7008e071dde1c4c8c18f2b1e5e0cd62bf8ec71996374c1d98335066e0b2432083c707924532700c0070f6e1054724806b009e02a434e87870ec6048430b8e0b1c023bdc1638ccc9cb305a40b58f2e975302bc8ae4007a3fa001a095c25323b1001e003812b1e5a034409080090c2e2ea49448713230621ae79580b70c2e01d443588c09753001c09586b9881a3cb2095c12b0c2e06fc8e88f4b080e1c0a0dfc3fd251104ae00381210012185c30a81bf251204ac7728ee31dd21a8632280d1052f232405b412b82d201ac0278007037e4a2442b80a90d3a1e1c3b181210c2e18548c1812b052e0b1c66586a119a10a5e0048297075b3d1477b80d10dad0a5e0b4820182423802095c16900d6013c05486990f4e1ccc36d86b90242185c7a482971d3603441638195075a0ebc43b812b04020f0c03d813b0422025c73441bf82d2001c090806b009e185c30a80b3082a215c05486970f4a1a2c33f86cd081a3d147718f490c8a33441638ef50a6a08ac107820b005e3b2400d8025031e08440f592b9037e01f4077813b02063a024cac7a70e651b5e03a80b68cd701dc1df4007882e0484035804f0c2e396426580071e5e3b740b591831e564a2442b871301521a5c34c869b0f4a1e9c3ca867f0d721ccc3548ec7065e00440098ec5070a0e0c29881cf1d22016c08944cb8c2e10041ff8702800f396409080090c2e18549448857000e3b9477486451192)))) (q (q (ReplayFast.packedGroup 6 0xbc234bc0db02ce0654035824d00a61a5c82480c723a608446f0469781b6059c1dfc0c100a6484c92d42f182ae474c108912f04061b6c3d386990dd20efc13486b7225904b603586a0815312f405490c721863e0c842905f00da0b1c0b480db0d2e04b4093813b00da093c063869d21ba1b6c3d3870f0d320bc234ec06d00e2081c10281930422494c8504697858e01b412786bd0f0e1b7c1038205031e064c108922b21410bce06d81690182013c163806d049e0bcc09690dd098b48e408a84c50d5a169417a42f3809e01b435d86bd0f2a1e1c35486df0c96081408b8211253640a2054c4bd00a60964179829d20b241947b6906300d605a40f782c7032a081c36e86db0f2a1e9c34186d30d320764298907b018202a41fe83bf20f2032c8ac9075006a01841c282a28c83010408142f384b2014c1798f71211a422482c80c103de01b40ca816d23b2479436981170f2a404c36e929b0422080a179c25900a601ac0b482f3058e065410386dd0db61e543d386d30e1e476495b8537060a0af2179c16904b201c487290631f1e07bc06091e5018e045c819815700824a6c049859d0d3a0bcc0c484d909ba0fc422d810c897b1a9434b84bd0c82431c8618f83210a3fa4127806d058e03040b4802f042a081436d86e10f4e1d9434c870f0d2601f409d90dd05e30304027824f01520efc26290db05e21ade182869b89ba0622320c29d0c82416225ec6a50d361a9434b806b02d212f486390c31f06417c7f4824f058e013c06d82150d6e081225ec16900d6014c12c84bd21ca4194163819501b6081c35bd2370db912f612c805302d201ac25e82c7032a081c36e87950d521b4c8ec81ef1eda036c08a44bda0c63e3c06090f7097a1adc26f86508d6f43dc12c821f07fa100487a80cf1a1512f60608259097a137487a8401043d0bce18290f701b60964029816905e60964262821e897b096410f84c5097a3202355c45902191a9686c9103212e43c47d38fff049a01ac0ca81ef0182085492e82028d3742147b8908d1fbe4224029825903de01a410a92508d2f1a5c34d46a1825a1a7e346820685e70bcc91b87108d3b124455b469b892231da34bc697210a0a7482c469780d605a432090c72186417c7f4824f058e036c10a812d040a1a365f086bc8c8301ac12c829d20ca3db48318fd303de03041638195042a4974103460b819e10c22d2c7650e2914de87e81ef1f3914d6867829d20d5132e38b8738866b0804089861506261bc418041bf8d161e9435b413980d202f410e803900f9044e09c8113000e38d4716806f02e647e40a4813b242a001c7138e1524f23844709824f00a205b401b81bf00fa1a343d386990152101471d41bf800e084410a92a31c4504e60df811300e6185c2eb81730272009430541bf822601cc30b81730272009410781130bae0ae40038e2d02e6485408f85cf037e08060038e2a837f0c940df80070c4a188c70f8e351c2a388c14e83ab0afe0804721929907ed080619a8c46832f06ec8a54113852e080408987b72522065a1e3c00722b5065e0038e35032e390a1e0c19b03950cd630a833505c231920cbc007032e388a105c0750c4e188c902820a877f031420080a8875b001c71343378d3a02a2089c0071c5a175c15c8e6d000e185c30a8e1f1c2a390c8ad8e3b053a044a19ac617187a30dc1d58c32853f001c7214297800e385a100c0071c590546068840d016d04d65e980808227191463c4059800e38d2004ce23000f001c00480591cda1bb202cd1fd000d002692c80078c2e01641d6800700b23a44755861700e6002409c80dd1cf6045c0698025052e0efc09a806f02263b743db8eef066e15fc389829f02a2013c10080a8853f0ff456b4201809e1a7a089c0591d22044c0a8c16f1e5d044e14b80591e02001c7488eab0c2e01cc004813901ba39ec08b83bf24b619fc3d286a501a6013c08940598c2e460c00381351cda01643db85a51cda01643db83c70c2e01cc004813901ba034c14b83bf1826013c0a88e951cfe3bcc08b806d040202a48e88f3e8403013c8f741519cda01643db83c70c2e01cc004813901ba034c14b83bf1826013c0378151053e02a20a8c007026a1edc29b804f0d361e5435481510afe1a820a8c69b0f2a1aa402786aa80b3016414b8e6d10ae0cd430b8073001204e406e83bf02a20f0410041519cda215c14b83350996054414fc405080e3d2a0a8d2a3042201bc30b8073001204e406e80d323f204ec1df804f01521a5c34d87a50f2a1a2c33f86a90a6a0a7c0a88e891ce201f408b8e4f00ba08c4945429f80de013c05486970f4a1b9c108829e8a6b013c7468e750a6a3b5a265c64109950cd60038eb7078e3a9c7578ea100de101c02c81ef018201d4003804f01521a6c3ca86d31d0a0a7419a81d68d5736bc74146a19b5e39ca29bc5371d390f067708e951cfe07bc14e811723c90efe00492151ca90cde95589431dd50a5e00381350c2e39b414b8713066e15fc1d6d1831e550cde19b82979cda002431286170c460a5c35087b7098e0eb41e3841700ee0efc1e08e09016d1a8630b91831cda0a5c00484c70d41190630b8073001204e406e80d3000e04d4027806f080e15fc7698e731d16045c14e81110d561e1c34e80a90176485472844cb80b2185c039800902720374069804f1dfa) (ReplayFast.packedGroup 6 0x5740484bd3832a2c76125894e960345ac28847a58256479c43545198f4a1ccc28c85da95f70ce41b94ad7832600cc1018eb500b92b1601c81930f6b01f48f68202806f02a43da80371f0607ec867878721bd2afe91a926e8f0f0c5493540379fd202f410a8787205204f401b807d0d1e49cc7c1805d022e417a3c3d0cf1fd22afc85080bd042a092c18a8f83005e1e1a55fc0bd042a25561258193129f497410149438c3e1ee6390830a8f6b02a40ba87b52052417c7c1811713491ed67708edf0d310cf619e85da8dbf010c11e83ef01291ade02e91e310d51a4e18a864182ea0bf2177c6570c9909a633f8205a45249ba054c113015208143208269211a43947f89103032a1adc81c8255058e0a540b482070dbe3af417783050dba49fc0eb8f07022614dc7c980bb03d607cc857910b058a180c3d6813b02b2056c34985218c7a084429081c88f5b1ccc15c46b7827a0bca134c113015208143d690890c823fb487890631f1e07bc14a80bd049a05a406d8f8f23ca045c81987b50322429c023818f0d6e00bc05e8269060a1e1e3c3813b247601f23c3c18908be1e1a134c0bd052a09a43d886ea8f6b075c36ac6d522ea04523d6c205032a0934320811301520a543d68fdf042a080c7b886dd03de1ebe93f812a8f5b065412687af0dba48d493f81d703de3e9c0f781690f5a3db23d7c20704060b1c10a8ffe8c83081408980a90c820a54881908d02d243941638255032a081c36e92350f5a4192320c205022602a43d790891f1e09340f780c10c811ece21a869f08611a6602081570d3119068788169052a418c8f281172066055c320828905711ebe10281130f5e02a2387c207249e1c3a3d7c195049a0a543d78fa703de04ac36891db249e1a1c101821125364124350811720e51ebe14a8195049a1ebc0f78f711eda0b1c0b480db040e1b743d8d23502291ebe0ca824d02561b448ed924f040e080c16382111ee2416494d80c102da47fc08b901285e7035c3254205822602a414a908521b2430c86382c704aa05a41798fe9042a081436e923520be1eb606d811485e7436486190c7022602a414a8f83210a0bcc82f44c582e2131235ec24b0d791a4e12a8692826b01a409a41cf80a6073a3d3c5ef252d192e12a864a887f01b421f441d8186107210fc259043d1c1603487048e03183438047a5808e4602183c069060d1e7612992448f2b184c94147938c264a723c6c047038d1e2e30691c68f1318348d94787808e0432030c04f00c10176027805c80c7013c031405f809e017a032c04f00c9162630785888b0b183c2c245878c1e161a2c1c60f0b0516063078580890b184424244818c221202287c5df0a1d14462ef8510824f01ac09341d780a6075a040c0690101080e0368202825301ac094407d80d201f21d8c06f0761076e02981da83b3014c0ec411580a20452088c05102210ebe03783ae876701bc1d9407f80d201fa148c5e305210a3e2f1828e8527178c14944518bc2114222ac5e108a9114e2f08452889f1784227428d8bc60a32103c06d040d191e30686468597184c16544878c22121a241c61109050b4630982d0859f184c16742cd8c260b322ffc5dd0bfd11362f0844c8c931834324420580da0812289c5df0a25142e2ef850a8a1b177c286472b8f3a1caa358c79d0d611dde3ce87768edf1eb43c946e38f5a1b8a362c7ad0d8919a63ca86688e631e944a746638f4a198a391c7a50e611c8639187208e1b1c8c38646f98e461be2365c7230d951ad639186b48edb1dbc3b6475b8ede1d6a3a7c76f0e9d1cf63b7873c8e5f1dbc39746c98ede1b223c2c78d0f091dfe3c6877e8e771e3439d472d8f1a1cb23bcc78d0ef119be3dc866e8f031ee43c047178e2e1e2a3a1c7170e851ca638b87288ecb1d943c444418f0e11023b1c7870ec5199e3d386668e4b1e9c392461f8f6a187a3d5c7b30c3d1e4e3d5861e8f1f1ec430f47458f5e187a2e6c7930b9919be3c785cc88831d1422040158cde0052336c66d002919a633480148ccf199c00a46638cc60052464c2c702d20954177412b80a604aa435c0db00a2485a42bc5e325491d862f2918c8e7316648b24733808e461a1ddc077077502660388098812b01c404a45298bce14a21dec0770779082603a8208841b01d410646538c2a194a326c6150c99194630a8650891b185c246448f8c2e123a245c6170915024e0388092812301c4048409780e2025a293c5e70a4d14be2f3852e8a57179c295452d8bce14b222ec5e908b918262f28608826701cc099413780e604da248c6170921083e03a820e8e2b001c9384713800e38ea388c0071c711c0e0038e308de3001c70f46e9800e386a372c0071c291b860038e128db7001c70846d9800e38fa369c6570c791af636c82028d73166431e46b78422071a341c6830f2a1bac13746a98dea1a963c686e48d43030492d469f87d6136a34cc0c700e2024c04881850d32167416982408d3b240c5df4699818e01c40498091030e06142ce823b0cbe451a34bc59d04811a4e03682c7040e1b843b286930c96000c03e43c984061b6c37087a70eca1ba4349826900fa0c141e4464b80da05a4163869f024d12f62ce83f085e305a4029829d0c9502a625e80a921b2440c84b90f11f4e41cc029824d03de01ac0ca80c102ce1a5c08b9049018e)) (q (ReplayFast.packedGroup 6 0xf2401b84cd18960192331c78d01f700940814065a12e019484781eb21023f7c0178253032a0334192866301f6017c33f92751a9d198e19280cd0cc503ee7ef802f202641641c28253032a01b4029829d01aa044435386ad22ea199c8ed8337065e076c1fe80fa80cb3f7c0178253032a019402e82070cfe484409582dd211e0c944884c4b81923ab4003891703d64204612908e863f0c7c31e4c338cae19421e4c037019a0f223d6c02f07120f5402f867d00fd0f2658e84cd122e07ac1298195006e30cc1e490bb22223ffc1928c4b2092198e15e87ad0276198a625c13d0cc739bc3314c33800e0f2479490bb2222309664982330086025425d8c25189630ca612c32704f50196129806d00a61b74927927324fe20ac02e8065249a0ff401a802f070a14c48ab9000963b00dc58e80cd184a3e726d7cdaf1055353e6a7827297a7094c0ca806d00a6492493f8bd29b9305d418c8253032a0bf414a886b0d4e36be139924f1a9f08441014b1d963a3dc269cc325211d34ce24a874498970c7c13d4b1d87923e9a562c0d10861133601b84cd11930c6465047b582ea06123c3c2572491180e18283250a6a2322290c6590c9d146618c8278899b421486190d907930b1c4ac40a9896e18f201bc037015243f21dfc04b06dd03ee2988382815300dc87480370792423a01bc0a901f600dc1df90c68877085c56243bfa1ca0654846806b04a63fc47838f0b02ea0c547c980bb005e10ec81c906502ce036c28c84cd0276198c1088217215e011c6259105077e49ac88543bf84a60e2c1df8060899b05d40ca825300a606240c284dd015e441c88484cd080219fc92481cf00c219a42988385065e0e0a28cc315032a094c7838f0b03d607cc857910b058a1464301813b02b2056c2908662887710ec08b906488773c24782843b03e61e1c8854663805e02ec3da443b827a035c01780bb032a01ac129805300ba19fc340921124ea198c351812b249a080c10385f509d6085c164843a8f670a0416547b190ae46a4165423b87aa01fa01bc03701f608ec8448fdf032a085405e8f7103de2c7211dc037049a014c07d80a907923fb405e8f8f03de08ec831831502ea01ac0b381172066499c7f6802f21ea1ec4398867f00c20e141c4838d21e643e4024833908b6459c1b783730b32458a3d8c40121ed08ee7c781ef017a418c017805d0cfe48a41214037a10a00dc86140fb8152016407d90c704763e4a3d2c02903951a660d081ca8477423403590e51e0e1a64832903902ce045c01887b10f4a07ac0f990af221608ec1ce840d0f65342e93791750cd91e963d28ccb852a1a4a654c0c7030931e6206842e8f67031c3d947b1862a05d41298053220e030c63c81eb03e642bc8858ca900be19fc3d887309953441c1c28389220a148c64fc6070aed31e6061825300ba0efe266867e81f7016405480fb21863bc47c783bf0d3240ca134c26925711a660ba8698877f422406b906302ce045c1df43e9819605841f4809298cb49a43d44317862e0b1207dc0c701f5313618b863c9897116c084802501be0734609c51d0bb52b5e19c836e8d43073411ec02906e103ee60980fb03de0f247b840fb98260654125805901520b6c11e8ead1ee205d418a81850d3204ec809803120b2045c06a8ad70d4219fc34092750d46081c3ca80fa988f0934299917f03b1304e01b90848f631004884469f8e623a1a29bc13b021510f63b285a8879300dc054823d079207bc0ca824b0a6e0c5421e82bd04063db414a86dd02ce036c3d8443d842a3d5a1e4c1ef032a014c125806d0a6e0c546098f6d1f5a059c0628faf08024acc6e8843d040508f611e869f006e02a41e480cf018206546258c471ff1312e060819504960c54623817500a601b48018fd302ce0bf414a812b23b64acc2009004988f085458e44cd832a311a1e4c23d0d3e00dc05481750182065412583c91ff205d40ca805300da0c540c58fd309a2059c26e9003200a1004959833723b61d8c0eb8295099a18fc17f43c98182092c0368215005e0f22619c63d0b320722346c1270d1a081a11ec69f018200dc0ca806d015205d406389a5047a30cc4a7d041022e41aa36fd1e1025508f606381750182014c125806d062a062c0c284b502ae05744a786df008608f236fc0c7000e00c408b8e9309ba137c83c907b0c7a05ac20086df20ea49241c4927300c108f606380071cfa403426e84df20a218f411e83c31cfa1344003816709be414c31e840107de1cc4826873f0839311e9088bd383ae0a5417e494f82ea031c18a818502ae03044a7811717a6084c82d494f818206544a79020987b10548ab443b81f610ec07e4ad78182092c1098ad6986f179415f46bd89be18f221dc857087619bc377469f806e1a7c35e80bd1ead1af60ca824b00da3d5c10a86bc8f5f1ebc36e469f81521a7c0628fad1f3a304e0638175062a499234fc0c7015200dc6098f79008630dc10880951f3a08ec7198059018e05d418a818b0d3e3eb47b68315032a014c125806d02ce3ebc20092b323b6075c14a82bc986f0654125806d0d7b080c35e86dd060a49fc0eb8295057a3e7211ec23d01290fae1f580948487059c06d926e847f090c31c823e98674a6c0ab82110d7a0c140c24c13832a253e1258213129d2f8619c839906e508ee02180c70476) (q (ReplayFast.packedGroup 6 0x2afe02891f0824f059c55f86bb024d3956025802a9ca313d42ed4e4f84e20b4c2ce80870489392e29685990b36026270fc4111c3d39260bb82fc9c87117c232836e9c7f465438e4e3b82b618f271cc2e9227645048d54e35985238ce554855f183938c689f86469c5b139428647bd89aa1db43de4e2b8cba18f2713c5eb0bf9388e06e8132820f043400c81069c3f0cfc1c1437585221724288436d86da00741ba4e1b808a0f8419d836e9c2f1d3c3d54e15897e125426a4e138b1a1a32708c7490eea142c2e3844c9c170b841674e0986ca1172703c78f0f0a161a700c3650a5937863839195256137263a58706890b12fc2424daf80d601bc32084391a9f1d5c69cc74b089d312e2f591a4986f1e648d24c25a56a113c2de91a4963b253c1474ac5820211724aac4f309e200aa334c4a10cd1253e2df91a48c83125c320491199220c2a435c17f02f602da0a2c0f702891efe3c2878e8f5f0b6c185470fa4d21b0a36ec61f0b72469235ec7a9050249a416846a385020b4234dc19d04191a36037806d0c9519ae4a491a48cd301ac03481428cb74ad48d2464b89ce161a320c439090d180e03784070e610a6603882988a6b00640e344d9808a024a266c2c705e90fa633586cf06760632179d2290d1508e62f381ca846f00d406081fb07160182119c59d07f104b6254848a81fb03740b981490265027e05f803b07aa0202032c48b23ed01561098954806f00dc02a915f21d101560328037013e03f405c83e900aa030c05d84d9025a001c1798ff904664a6c0ab8041047208dc0c4810d0bd2136a179c94f025b001c0968fdf05e61334809412d864a001c0ca812d05e63f4c06d84dd031606240ba813b0c963ffa179c253032a4a6c0ab8211047208dc10187af0cd104b60ca84dd031606240ba813b025a4034179907289b3400c88f8f3b000e0c9483c811720a24a6c0ab8239046e062426c86bc8a330c9448843e981fa00dc7ce80b922b909ee2a385da81fb03f4003809f04a6019401b83e9099a404c28c90991a7209ec06680b51d7514662669013000e094c69c8519212e05d413d45199a72146213dc27b211d1466066909b08024164129819500a601b40b68dae84f73ab40668185031604ec0ab815b02b209ec7ef843b2101133608b905887d300dc04f8ca104a6065418c83e887d713e42ed43e9864a0fac8884233819a4a6c0ab80410472024c08684b70bd21ed2096c0db022e192c8244111897218f207ec09f04a6065401b80cd07d203f402c8f711c66133428c8253032a014c036816502ea3e9c7b68faf058e036c14e84c5025903f606681951ee2044409d80fd063208ca088c1111f3914660c2818b0276055c0ad81591eae10ec7bc8f9d04f70334162865b0c7a08d413d44cd86323e9c1f5c2c70e1e180a1f4c037013e3e747b883251f5a0334129819500a601b47b681671f5e10046d742f18682176a04fc09f219d08ce0ba926482230c9434d409fa2be00da04ec06d04aa1efa032c037099a019405c809f013a3e3c06180bb21ea3fb48448ef31de204448538c9300860fac43541118a3204420a8d1e103b104460f5819121e2418c14e82f123ce075a04ec065013a02e42668037163a001c06180bb04663ab484c8fdf0222404c020929b02ae0fac1f4823709b61ed40c441118a6a01c4088817502a114d6756800703d64204612908e8223425c82c829d01aa04ac8f381108467019458e80bb013e02e42668037046614d47ff8dc91fa514d60ca82c7040e1b7491a82f11fa5146618c89108467019458e80b9099a00dc28c82330a6a0c6420c423383d64a6c119915f216914d628c8065163a030c00384cd013e00dc0ca929b02ae084411c823704061b7491a927f02560a5432086690a6a4442334c325031230dc26d46418c8244b228cc065006e19a405c85188cd32c7400384cd032a019404e809f006e19a40f586a32222410485a82c701ae324c09d868c8d471a8c06b8ac51e52309485d4ac5832a0b1c10386dd246a0bc4325813b1926416a351ce7d184a4082334c065163a030c04d809f099a00dc351915f2082035c0188669222121ae0af82790f6b0cac191863c8cd3065402982c7040e1b74939927f0cd2018c926832f070a14c435b47af852a1eba35bc40d07051a8e0ca912d058e081c36e92350c830bc483c441982ea490a1f5c23907d503f67d382f31ecd0196266803700ca312c20c80fd21d109a6066831904e503f6189826903d607cc85390f91cd624447f690f5005e03f481980470d461eb487985230392072c10880290e0a0e1422d837281fb418c13481eb214e07cc87c83131cd63fb4844813d01ae03f4320886a84d30c4c844906304d23fb401786b70c830a5432046a3862604ec06687b484d3418c06d8167062639ac13490a6883301948748065211243c40b484cd04b2312c0358ef31de2014c01b891703d607cc85390f9184a3fb46a78de10d4600bc353917524ae1a1419b807f00be0ff41e1838508322b1487a4de182760c9439982b90579353e7788ef3214e30947f690892066035c09e80fd0d470bc483140fd805e1a9c8ba92570d461a1403e807f01fa017c10883470392148c8794c2581923092625cf8f00cb00dc46480649223034413c43c987320e0a032c3c9212e01940b8909a8f1b0c941394065963a) (ReplayFast.packedGroup 6 0x184c3e7835d04461fc441184790435088e410822304350d764128897115e2274111841b092a134c3b48f1d0edd088e2c5914f1dbd086e24e85e10f9100de3f388a502321fcc111835d092612e47628037118a20c4142807700ea07fc87481ff08fa319201bc07700e201d40108073105a22cc46080370bc211f410d435d85aa046432e860900e201cc1ae816290b713942ef914c86bb19743e785e50c7a046405980b101560d742d8864d0606201a1aec0b3015601dc03885650ad2167c21a835d08b60fca42cc07700e612bc2474845908a3f541e28fd0908b0f2c1e79076903312ec1ae480784ee0cb23f9c02103bd0d7603b807106ba0e8c1d083f286bb02cc055807700e2008c00b835d06e610d41f9435d816602ac03b80710b323aca111c105023221a4111835d10be1f9e05880ab1d5a12bc0c3435d88c60d723e4ce6909a90d761ae87e71032217416a8861016602ac011801708d221643e484bb10b610bc1b787f188360d1c88c47c98bc2125475a861300e201cc0b180e51d510d7605880ab0276061a111c11906ba06043f38123044620621aec0770f9104160828866844701d4039908703fe2192082c1191062088c1ae81050fee201c2ee807100ea0084039849b0246086e1428613210e3f6c82b821b0c3e1c34166829d03be420a082c831044604641ae87f70fe222dc0ff8591050a01c400f801700ea12946328feb027a041481847f19166088c1ae87f70c2612942f785dd1d8a19aa2e6c5cd0fdb1d3c22643a980e2007c00b80730212058a1aec18111a1088e4188ec90752088c42085dd0c260d743f8849522721e643b785910fe50d7642084d10bba184c038807305aa12e40b180e50fda125473f84b9016602ac03b80710b16165c23c83f906ba0fda3f6c5dd108a21e489c42238752088c3f68493093a125475688ae8fdb1774309807700e238143b684d7082e44ec3cc876f0b16165c23c87e589760fda111c119075217bc2ee861300e201d43f6849d0fca46943cc91b90ede215c11182191fd53b7e2cb8478875313443f382d507513b2609d84d1114938162ee86130f421eac89d8eb4984b048c16648cd89523ab2452c0b10156061a43cc79923724ac21aec35d086921ce413828e90ab163c416483780e2005c03a80210396091a414c857104f1be43d191a4903b01c403a8245047e166c764480b8ef21bd23e5c27f01de0a3a3e3c27f051d0ea630985dd1d6a20dc43087cb1dea4ac43e386f910ba187c420849510bd0e9e1d383a91c091c062ee82e90e0120268b48856823304641604807908223123edc7990faf46e442b47d389ce14323e7c0b100ee185418181128f8f12742ee87ab0e8a1d3c61244798b22229208cc0210cba077c77882d5062a060442a884f00ee0b5418a811303020c9432e85e500e201cc2f181190972210431e81630b16039423c87c7103a209c4148613256212548b447c7802e008476f859b039511e62c5827f0bc6005c0108211038e0a3c37c88c50c22187c03b8075092a21e440581b71dc2233423c81ff214d0466038801f002e01d401080730212058c31b8493097612bc12281c70232202445787db104e03d40db9009202a0a7480e411984fe04643e7887301ea0a3c7718ef2823309fc08c92b1051a1f4c07a87c5036e1f1a3e9c807036e209208cc6110bc61be408c87d301ea22743eb88248fa71be430887d30f8e1f5e2cb861e82331bdc3a7807700e204643e287d70fa61f1c21c81b708a640841e78fb882331bdc3a786b302323bcc403805b08d2225a42ac071003e005c03988550f9620dc43085e305023bd414786f70df21d3c775810910ba058c24e84af089e10e442f4eeb8c2601dc08985e50972210431e885f0b163baa2c2c1ff0b093bd6038807301ca03d40b184b910b9210603b80730956123a3e4c12d10bd1f0e3e188410f9203dc3eb484181e203bc42047c38f861f9407a87ec823304647b2829d1eb93bce21c844e9de302ac0588467030d3bbe24f87449dd7125430f4ee9889e3b961478ee38df21d42770c07100ea01cc7eb907d042a41fa76fc07100ea0c9411f4edd802e00840e34ed78cb21942751c279047d3196309807500e60b447518c649da70b4c038801700ea00848bd8239048d3b463c787790a153b2e27785da9d93005c01081ca892301dc03984909d8f184c3b74ec591ca16444184ec38abe2042760c6131d353aee46d858d11c93ade33d82a69d431be4750467b8cf61e8a75ac59110c93ace21a83f69d630a048d34483897e120a756c07700e6123a33cc679089d3aae05582769d5310e469ccd390e89385e70b844c9d4f17742fc87990eea1dbc2e0850c9d431e8c2fc4e9f8346078274ec04501293a6e2c881ff0f5249a41654e97835206ac2ed4e9580da092c95943c986720f223c6c0cd0f193a4e1de86cf095a1232748c1fb21a93a3e20684309d1b05d418c82fc8593184c16487909d1715746a44e898aae15446a14e87a29217e2742c4e70a213a0e1e583c51f893a062ee8e7f929244ea73ec4150c9939ee06780c71f910d061a0864d0a8e0e0a02ac57f00a939d601783cb00fd39ce23e83ae824f035c08b81269ce3011c0844e6f8a96078a0ccc199083d39ae33e807c9cd31db43d54e6381860ffc55f4e6181aa036c7db4e5981c2450a72bc71b0615))))) (q (q (q (ReplayFast.packedGroup 6 0x178c346860f0b1620bc3c7806900da1a9411381b7101d1a36307858b0b3623643df868c9fab0bdc3274fd1804a00640e54faf851a172c2264fad882616c244cc19511313e9e023810a9f17125c7c54f939f1e37bc2c98d869f1f163c2c68d809f1712942518a3c9a8b26744bf834d131535066a28e891a81275e01789d6826b02fc20181349f07126c8de4f798bb60cf47b8c4f700550ebe19883c5075d39ae2a08b5a93af02ec735805c936326c47b889c70376275a7b8c1b7037227c24d8c9b1137e06f44d945d18ba217547b6c1a503c13d9e0c3885f03093d962c9850a9eb317b427288650bf13d3e24b843908993d1624b84391e893d2e18f82c49cd339a426b4f49852a39227a2c74908993d0e06a926e9e7f12e422e415d82ba18f20dfc03d037d3cf62378f3b896e117279cc24d04a63e2a79ac21d01013cce27785268ce71e7c2ff431f864e0c7a210c67308413cbe0ff91349e5b1be41494abf8bf246ec1474003818207bc1268731157e19fc001805c9e5706540e74f2984a64932793c21d24a93c9693f81d89d433a843e34c5598aa0022790cfad079e3d62779c4971de5209e41392b09e3716fc1474f178f3246e43e34f158bf219bc3cb4f1189ce16342864f0f89de14a2762cec51f0d3c2e2bb857509de14b2784d1b90525382625b8e089e0f17ac3234f058b3a023c1fd4f018f323bfe8dc828c9dfb06ec42b487990f217fa77dc1bd0b2a144a77bc6f325613bd61a887250d013bc62cd917a9dd70aec2174ee18b3618f2764c0f508a9075695c867f03aa1cc2718c80b05191b5636a81da8ecf38c43b34ec583d23e5275ad1b9051d3aa625d81869d3712bc31e4e7fa0763d840f990249caf3b8c9584e0583de07ac8564d11849a073a0dfc0bf02d604f423e823b037e035a612d16f07052d6e20a838291ff15148e443bb86760eea06bc0d7027a04a2470c1a503bd2296028816f2565226612981da912f05b408a4867895a1eae1db848a8eb70dac023852c8e1324442ff43cd8bda17bc2de8c3305de0b6c1e6870908be337c43f8ca3198216b44358a2112b61294078830b089e1d2c38e4709904630fa1e6c5ed0f5637dc61985ef05de1eac64782fb0e12225c16d85bf0b7a16e42ee85ad1b9e219c53d8123059a1c1c385870d0e961d6c30f8487074a162c47280b70b7a117c6d683cd1b0e10ac14c9162879b0f34226486785de16b4472886a8f5730cc17785ed0bde1eac64588670b5a05d444c82fc8f571c2444b82ef0b4217743d584b1096612d44528b5a8f5730cc17d82f70b7e17742dc82db112e3a6c38482ef0b4217b43d580af081e16b42098b8f1b9623840c28d83011e16748b147ab88be30cc17d85bf0bba16e416d88971d361c2417785a10cae18542de918311fe005c01180711062231445b88e111521eac119859d084e0d141b985e70c7a113416b87470fee49a461248ff98660bbc38482fb2306117c2df85dd0b720b6c44b8e9b0b4223fc5ad886b11492d6e6cb88e11abd22962ee82ef0b42381461982db0bda17bc2df85bd1a2203c45ad844f1b922292702c99111c225fa5adc5dd16b6395a688ca6311c2291a5adc5bd0b721d243b7844f0b1e03c452348ff89ba1eae2de85b90532458c1f9858b0b3a0d143d587ed16ed1c2644b8c3305de168416d85ef0b7e16f42dc85bb0bba12a4756848d025a117c08f8177074a104c16687070e121c345ff874b0f0a187c38d858b11fe3a6c2c4858f03fa344417b84dd061633fc5ad8cf9016e113404391be9a230bf45a08c631c9e02da47fc5ef11fe344c4118c8e91ff1ebc619489785de30cc16d85ed0bde16fc2dd861d0926117c47f848d023e0b343848bff0f0a1c6c185889698cb104c1a183bc91ff23fc24b849b116e36a452b85ad10d523fe6e58d97118a16b4252886b14c523862dc85bb0756163c468c78f0f0a1602458c7810ddd229661982db114a22c44118c77187e12a4246811f059922c661982db1a0e12a4246811f059a328a452cc3305de0b6c4528d11112216b465182cd024621ac51648a598662294177489798660bbc44b88a590460be464588670b5a22660c180b6912f225c61982ef0b4234444488c510b5a0bec05b8d13194616042c183ab074a07fc67c8b5b096610ac043859d07ed225e17785a11866226417b8d07025a225c689489985de168463b812d191e225e1d2858090d321a444b88ff01ea294244bc0ef01ee2612434c93713e203c45fd48658f321dd428548618ea6050a40cc5931031217e32f917886eb0d2c1ba84510b8e172c288880b051d0dd63a687510ef21be41ba485d869620b6273850a904b16f42df8ee890470bdc76b48219c3e122a40cc3490aba142a1aec4ef06b91fce16b859d011e09123f8c35506c600aa3f3c2e306151f3e02280988f93178c40444d38042077c08c80b300ee01d42d888671022238447281d308f34304867857f21ad10be32e860882a31d148ca828c820b0544030403790fe00dc233810511d50d762b3852684470b6c327421b893a178414282e91d8100de08288eb023202cc05580710046005c32e8037114a118c3f384690c122064217836f043622c444c88bf1142125c21c8347089a3fdc3a3919b09020f2c88c421b823219742348037114a118c01180170c1220641b780b3015610bc3f382d50bca) (ReplayFast.packedGroup 6 0x2ac058818aa59b01cc03881629cc701bc73151a78bc6469a36ec7a30db94b2e2ff92b521b617143a252c9893e125462e5179a2f20fe28a2c7a923364512963c33b07794b162f5887296db4b142c7859116d94b165ca85971b154b0e6ff859117314a7694e858f0b222da2960cdcf0b222e0295fcdfd0b222e5a95ed29d0b1e35b295dc591168144462e59110a57316bc89352b7836e0a32612c4f309de30921aec59906b94446888845ca55f31cc24c8c5ea55b06bc92f52ab8342071a954c11f090d374e30686111ba54a9e0db91d2a54b17bc8dd52258c22489294fc76f0e360c328b6c1bd22d94a766c3859717214a5e250849f14894a5619d84e0a5231954326528f9bde16545c8505fa0be16e42e28872a51b06c4945d14b0f32172477f52898b7e38c2850d0a10bfd4a0e24f84951ad51b1e2f186c70d96465430f85c5051d49f624f91baa4f712840a0525b836e496a549c1bd03762a4a93cc0ef21b135ee93c8499092a35ea93ccdc1093e35ba2f8c4bf0be149d627b85daa4e306f40dd8a98980f2fac24c8c06a4db016c08e525da4ba27bc24d8c06a4bb125425089eca0bf177482f4d71a4ba125424f8d70a4d709fc43952658bba19aa92ecd7d0932370a682d0d103de3e7a67ad25d19ea1264682525d892a127c67945fb8bba17ea92dc5eb2301417e8dd87450b7e417a92cd1a5035e42826c2c5eb0bda3612929c1b7160549461a2924d81ca1172925c27f21b535ce6b9849f094229024dec4a7137935ce6b984a714d1491e9238d7d094e29ba923c49f0942292a922d24517d6129c4f75245893e12844f45243895648fe025804708b948f62f1876e8cef19dc2fc4e878b1a3a1c416523b84be0c3291bc5950edd1fb63f6877a951b06f40dd8a8ca38312ec8e05233892e128c6b3516ba2d620b2917c49709462fa28a6c0f5089d13fe27f914ca4331be490c522d86961132915c04b06e517c62d185f10c8d489621c8e16a43f09fc3c88c36a43b0d34708521b8372452a90cc5bf0519485e24b849d180d485624b84a3093a3592909c0f521c9481625291d0a40303c44a051ff8bc60542577c1b715dd47f67728454a3f3172c14851f1893a28228f7c27f0bea19ba8f6c1bb152147ae30685eb2375478e27181af0a511ac638e86b10239385e2f08e169c0f381c89d485d8aba21728dec5ed237947860218098a3b306f48e9c27f05193cb6796861e9aff1e3c3c28b8696cb16345b24b8789d2168c2c04b298b22163c59443db80f60f6a5b3cb870b2a164c5b34b87970e165c6bf4b658b22163c5b251d181ee4392527d1d123a628ec24f8a4ea3a712842538d56a3a3128c24e84a5147d473e0218092a37f33c42538a288efb1dec3be86f90e9e46fc14851c784be0902872c82521c9436617190d8a37f172c2294e2d837638b28dec5510bf140068008452a377178c33551b3867e10441de51a38b1a1dba780d16b0a19381e13f8f0091a3183c273858d11a123664268e0711b1463630a85daa317102c21a5187a5620a3c13f8c3a961b158c2ab8b0ca30342848d2517f8aba2f8a8bec60d1cd145e6367840b07f52b1601386ce8e0f12dc1b38ac48cb71c1c2f5865aa2cf0b4c71551658bba177c60f516185ba41da8afc6550ca1456e1719076a29f3c2c2975139804a083a874c0b521d144be08f86a2a25b009c00e8108a2230394147510b84fe0a42214c429016d442607a828ea20f17ac2fe479b8f3646922fec0f50bf9192e2c6864aa20b105c757510381ca047c0b1434386861b3a87ec6590c993c5630784e90bda3c5287cc6131d63178c75850f785c206c48cc87b2a1eb1d3c3bd50f3a56246ec0d850f1882643a20d5c1ab033a14a2874c20f00521b3a1aec35f06b943968d290038f3246e43a49002a1bf172c22750dd819e10d286dcf010bfd436637987c6a18f1e642ff4f1b8ede1d143cc91951e3617e2799c5651e65430e2d18d48a177168c6f150b58b4636a2857c0f701ea2422853c5a3184142867848798a13710e4320919d0899426607b8a60a12f168c3c5508f9c7e0c3234fc0c50d3d423627381978abe065a843c01d0395421607a89589c5717947155081886e135a83fc6a32352215a2c4c4e90b4616223dcc7b90ea141f602583fa9e2f3c5c89d507b8ea21be43e35077922244ea839c36920d707142965065950203dc6d950638e0e417e8ca828ea0b717742f08c02a0b305cc05b505386d20fea3cac2e10f294126306876f0f3206c281cc7990bf140ce07b902988aa408677182929c0f178c703501d815a083c0128132a02713bc410500d94f6163453950098b1a3692703c60f0b1a381a801c44f2003172c14746bd8c261af2703c4e71c0d3fc630685eb0cd525264a485fe9fb717ac2f78bae977f184c3078bbe984f18343078c269faf30742c68c229c7317cc71c409d82d202723d3c6130f4d3d662a88f589fab031413744cd84aa1332623c1f1188d3cd601c8f3490bb163442e4f058bd2176a745c5511d1508ee05f823a890b12542424419818e10623d6c0bf0f5910fe12a843e8e0b00bc38243af87fe0eba757c4bb1e093a162c68e849b5f125c6d7430781760c1a42ac06b0c2e01bc8c18eae901f185c09b802723ee02d436781770225174632c8fd48a7f14fc2e847bf8b2e2152352c06b00da1a8a346c8e3109a)) (q (ReplayFast.packedGroup 6 0x4f568dc8613050219bc3b78493222119e633c85f8a7a73a5c1074fd58a960782266c2511fa905a60b484cca6a7023c9a945818b1a1602991c58d264541ce2ce9072905b16344164e018b32380279ac0bd1e69106618a8418a74f12a4246538b895e4e2a9cfc59b274d4596306939e9c77178c8b241d580a607521d3c06f074d131602884c487eb0b5471d43f387ea18dc1f953d1871200d402f508fa11e4ac291bc5df246d4f3e13880b6a79b12643a253cb8b161d129e4c0f725614f1e7c193c5a32e4ac29e1c18327754f0648885f8a77f03bc43953bd893610e4078919f889e467c7c153bb85f202da986d30d26f54ee62b18b1aa76f37f42c78d8ca76b083c12353b380e201dc1fc53b19c3e1adc1f852d185020b843794c07a5a2301a679c4f106b6149a678ccf119e6128c67d53af892e128c44f53ad8a5e14a4278836ea44b125c91253ab8e421f9a9d4c5d905653d163cc8f45165d34a6694849d094634829d3c4f3038614a20d5c1ab041d4e960b99142a6fb4df468d422583fe0892917d22f17ee12645f34cf1892e126467848b19162160a949c3ad25261b6a9d1c28127214de60db9378a743084c184539f8c26183c6724cd18c22184c668539d86b61172663d39d198e1264659539d892a127c6584cf78b2e164467b539b83fa1eca9ccc17526ea062a9cbc2e125bd4e0e03b9382a72b127457b53938c2e4dc29c8c2e1059931561d6811318aa1ba2560cac109462b0a9c7c49d09ad4e3616282b0a71704c4246538983fe0b2a9c3c04b0a4d4a4e8ef9293042a002211dc03b04754e160bb91428a6b009429a5383867600aa9c0c5dd20914dfe27084f1067614b262ad1df18a947a601480250c2e450c8f480b50e831d0408946f38de60a3223dcbff0f2211ec166505b8bc6416a9becceb05ba32629bdc2e106154de696f8e3f10ad45be2579351091a0ef4098916e825f04bc2464eb78bd63adc6255371a6da176a9add35b26e130c61708c30a5fb127c97e535f836e41fa702d35f1eee381484f5377836e215a9bac0ad0601449e8939122a6db0a1c9ba4f158bba3c529afd36d26bd4dd6144802aa28317ac8a0400380a6000a9b9c2c504014dbe24f936ea6e332941748c52a6df106c26b5127a24e1914889536d83ea07a47c0439388360e4a9b5cfa3220207bc86a53698512176a9b3c28121b54d96662885718094d8e04787e48d7b178c35e536185c20b2a9afd0c51c0a3e429aec28b067904260248108a6b70b8c1708c40a6b3037c2ed5357815e02d40c5535582ea0c029a6d34d218a07cc7c85353897608ca9a8c4af09154bc63ed81b0a5db4bc424e92eca69f181c88c534d83e207ec7c0534b97e2106c5f14bc7978e20662738818a69317ac2f78c96a51b06f4946534783fa0e942c3458189ce1602992c4132649154e2a98df8a68b15742af8adca68717ac6eb53418b420bba6d8c60d0c1e36c299fcd970932357a8f6c1bd23d94cf65cb81bd18514cee24b8b809adf158457e47bb8f7619226b0cd6f092e12646b04d6f9b32128c6b7442b8856109405b41518bbe054299cc4991aed4516307849922894a26944850ca66f176c7b8c4f51ee14cd61ab845c8d43012c350521b89ce163490d46738ce61432742c49d15d538c67188e84a29316348a4521b8abe486a999c3a5091d4cc6062841e8e471c8c34546738ef219ca997d21d0f311f4e3e985fea65b03141289254a43f17bc90f51498bf21f4e8a487d2a6573b8c2295329869a0d2c692532795c6126457c532580ee02da85dd0bb1bd5442613f9108a357127460047bd8f7a46aa86fc0f50e8a469c3a590dea51f4a3c2c8858d17111d9e3b384d4a647139c2c1531783764c5a8b5c60f22d54bde24e92f6a643127424a8d92a33b4674779531f8372243298ec1bb152d4c6e1a58f4ea633118c6cb5317a3a6202c3e95315837a4c4e71887d28ee31ad43b84dc58c22183c6e253118c22183c6e7530f86164c3671f828ea61746e4357453b83a614ea214c01b004a0422211c423085105460de815096cf03d490a4b6596ca2d9a984c27f1dc94c1e07a91fca28346948a08648a60b033c0c580b508653fc62ee8ff0a6072cc45ea826515514c0620d8d2ca5ff01140b14ee581ea3b9477952fd883639a297dc7f10a4d4be61a28f4ea5ef12546cb52f586c614aa978d2f11b3d4bce24f849d17cd4bc62518d78a5df183c3b752ed893e357a95ec0f51de5485613f91a6a31f13bc2954d57a42a355a39dc73b0e992fbe30792a496bf463c8d24b2f965e165c2c78b74965f35742c88b5e96532ca45f78b2e812b058c06380949b23006c014836e9aaf355c24f84951aa9355e6ab84991b213d167a292bca5d716f470b4dd38bce3b2a694cd1d093e34a236ec60f1ba519ae36e86f9051a17142df866a890710e424152cba53a35f62f192ca9a7f35f41a38d3ea5834b043b752e99b5a16445bb4d958c22183c6ca5053897616640459052a5cf2c1c2b18d3ca5cb12ec2cc801d01160da48bc52e39e9e302a970c27f0bde0a926e0c49d092e370296fc26506113ace0388077015602cc759509b892e426a96ec4951b31470606791c0991b17ac2f785ed19194b6e2ee876ea5b3104c9484c098c22183c60452d79552158c5f152d58ab23082969c5dd12912fbe2cb8beea5a3127c24a8be8a59f) (q (ReplayFast.packedGroup 6 0x250e9ad937c923f44ec64449019a0228bc07b8bd691e322444c748ef91de23c44e880f5138d23c607780f1165523be48f88f101ee246a097c4af025d23ae25d83f091cb3a0c82748db91b641441e78fc891b70f541e28fc68783179c1e0410b8092042a1ffc3c507fd231612d81f3000922fe486891301ee23ba45dc1bb1611107e8fa841e916f17941628e28915f0cec1b948a9915242e486a81eb1f4522a645481f303da3dda454d09f03f23e02450c90114a603d44f9489fa69a4daa448d0af240227ea43fc1ed03e63df2418c4391a9e12023f0ce7f0fc23da40f7902c9023038409947e1a04a07c47ae47df9d8a1f8484e87df1d8a1f8484e8f7490130b8c61847fb98e2331416e8d028fef2a7c5468ad88fc33b140fb81f903da3dfa3efc1f11ee51f1600d802906e51f0625284a71ab51efe2c79144874f0a1416e8ec08623128c8dd42df8c26183c43d426781ee50f2073c59901cd098e21c80f1089d06ce89d919922690466077905e81cf12dc1b293b2812b046404a88a101ce226c2b1881081e712d436940e78b3202c405588eb06be109c75493b2812b213c04a8491023202c40558311030a12d43e280e5259a0b5c3df889f0bba01dc03880750f8222443ef88c5115221fc41887e101e6039c24c880904c6099c4a18213043a06cc16f83a71fd91f1624888c51152126447281190b1e417a188c09503020c443ef80ef0fed0c4600b801f012a0604081807100ea00841888321064a20740e3945d205e405c7de8f5f03f608743fd4311802e007c04a8181020612447b188af06220c6440e903703f61f12457c077208201d48188073202240f4163887790ee21bc1d5887a812b0254450cec311b5025605880ab031602544278491030e0b5403b807100ea166c122832b066a044443f87df118a1ff445b40958f7e12444028119016202ac0c3818b006e0254427489f8c22184c43b40958fbe0b5400b80731fe2417c07280f5012a208c25c88ba900b20144508495113d201624c849f117d1ff61408ee48fc322bc2ee929e8f8b005c00f810300e21ff43f088050f8a1fec077807b1f8122be22f889c8f7f3b7c3df8b68913b4ebc457849911393b0e761811891d701dc038835f07e504664759461015602c408c818aa04b07cc0fd90248233153c7758119085d3d867ad81f71ec1406610b82152031518623388eaa8bf0bdc61948d18bbe23428a8c59d22a14fde2508942a61b0a04986509d83e607ec0fc909c9d671664759835f2765203693493de900320349fb81ff1001517641888e503fe21faa2dce1f0d6e0fdaa2cc029004e0a2aa2bc5990a4d5156307858f094e1dba98bc58d262d50de36b8246a6731874941c55f286d370e6e1849b092e285a6e1ca19094a32ea369c6150da5299e53384a11b85286e24f84a7143536f694193391b7941ae2cd836b20d5514e12380c9012503a614180e9051d5146250876ea89f0b849f1937aa8970d3441649458712512a47ac927128a03dc47a4eff8eea3bfc2e4850ea4a7164c9444c11954a30440dc8b2c8f4b012c3d2837295272a4c9298b82a89b172414654398b2a50e2a25cf3700965112a24d25700fd4f4606193d0a88f0674a00516b8b1a45aa9e0c5ef278151162f385e915f5510e52c80f513f1133606284cca8830a040ff82d0a87f06ec978453b8bea14ea8e3c2dd226a0c240fe91c6a87b12948d341118bd20b5c088543b81ca21e2111c5a1044550e60de9288a69f4d3c8984e119c2240e211ec01b047950de0dd9288a7bb166c8e250c98b3614a233dc2e90bde1564851867b0361428e0e993dc87df179c0ae83ef0b363a72762d0a31d8a3dea851d0a303de07ac85850a3a14607d486443178c0a0c5a946c5eb0b2a4a32a1ac6370c760912a19c7410676044aa18c2e9050a0b2aa17c5990a5d422e036806b21153bd601a8331079e3bd4a16c0bb00c150ae32885aea85350a485c910103d24352a14d42903ee07b48625429a15a07c484f54278cb24eec32854238bc212943b745518aa2508c58f542596262aac0de8a98983f06dc0dc8c1e8aa350942a88b10967b509c5d381b71679509e0dd81b9164515462a88b16a84b15642af8deca84737cc2aa8df8a84315846f9541f805e01f2a0ec49914c5506e9ac81028253036c09454199d2e0832a0bc5f70aed50564078296a82700bc02f5411850a0b328eacb3125622d328d4d1a905993c06025802b06b63c027ecc06d00d63f62266c25123aa13329aec029004e4d72a07c403043a4cb2394c7290d2950362cd8526a81713bc2b28528a813068c0ef540783f23d7229fc53f239214b2a02c05100a60aa2945c4a524c94a2694585bb25114a2e94585f8a43f178c90f43ff87fe107a780c04b03993a9e07884548ebf177c75385bb0b723c02264c4c9025248343af540389361dba824c5dd094e41228ebc0c50802475a4a4c5dd094e2522a00c04b27054ffe58d93fd8b1e2b9a9fdc173026505760af815c8143013c05053f9834a078a9fbc07500e208fc3fd53f58a8a0f229f9c16f1e850c7618e83110c794fc60b78114a7c74f8c38d53ef895612329f6c2db0ca138c60dd8e30a7d7127487253e985024b129f3c6c924f54f9624f876ea7c72ffc9ef53e181ee1f1a9efc28105994f7614282a4a7b712e48c853d9894a11529ebc5d90569) (ReplayFast.packedGroup 6 0x76c7dc819b1f75003e02a80b91ea2013c7da8fc302da068c924927f246a034c7dd829d040e003c44b40d3800a3d4406980331ab5034e0028fb51f8605b47a8804f00aa02e40d187310cfe07447e28e7b2396034c7dc41a3800a3f0c7da801f00da01bc0068fbd1f8e068c7dc819d28023f140ed81d10cfe484410391cb1f75081e14e81d683b73d440f781df1f75074602a8f51053639ea0d1c0051f6a3f0c7a881f503463eec14e87fe83473d7c002cfc300aa00147dd81d103b63f1473d801f00da3ef40d1806f1f8e50047dc800b00020a547da8ea91f7e034c33f9229112d034e7a881f500aa02e405780d300c1076e02a8ec503a201b47de80551cf6015405c8f5103b61a1c33882071f9a07ec104826a840f068c28c41db840e3d420e8cfb502da015405c8f51009e1cc433f81db1d5207447df8fc5040f0a6c11b81f51f9a23fc7dc41db9cf601520e8cfb502da3d4402a80b9015e02ac00f8e471c8a3aa47df8fc1055a03047dc803303ea0284069c38d1a9d03060cd8e54800b01547da81d1056e3f0c05c801f000a087c0ed8fb70a6204cc8a1817d095e208423482c480ab1e340698fbd00ea001405b871700aa3eec12680c11ea2013c2a184111f8e01bc0f792550422034c7de8e471c8a5062069c0d31f92150c38b80551f7609347a881ef0182013c002806d032a311c74a92490a6237443b2927305363f1419c83791c3e2d6c7e38fcf0afe133410385a9060a0b845e98fc286f33d4438b80551f7607bc0698fc924e60a6c1cb8fc4853700d41c48e7e81a7001420680d31e560ed2069c40d1ea21c5c02a8fbb03de030400283790dae3ef4069853122b23f1401a829b0e6a49cc93f805d021e04aa14dc39b081a034c2988383065e0e747e38fcf000a1b5c7de857f0a860a6c1d840d3873a3f1c7e7840d000a0e6c1bc86d71f7a15fc02a8fbb032a150c38b824d1ea207bc00f8f290da2493c4ca820708620f0c1d98471024a034a1bcc71700aa3eec12680c1073a3f1c7a8804f1f9e180c37381ef06f10e7620685430e2e01547dd80c1000a1b5c7958fbd1f9a0e7470f853116121e3664f8fb48a8700147e58401080a3f249108fc6821f043c7da405580aa3f24002840d016e008c04a8fcd0a8a0e7435b4379800a0944940926680ab1c5c12f80050a863f3404a80b700aa3d447e6838d0e2e07ec1bc8adc8413084410441cf8862073c21a859d10bd190e19c833f1f8a3f1c1c383fe80ab3efc060841508223f3c7e381e10336068c7dc8fbd03ee015221fc5410b610ed67e680cf081e3dd2137c339131d073e21884b30869034e8a18fb6803f3ed464f8fb5003e190c7dd8fc1053a3f0c14a800501a63efc18982fc81a710fc06083b501a614c47a881ef1f6a007c14e8fc3052a073c137806b060a30c2137c0c1039e09bc0068f250dd5190e545801e876b007c14a8fb5004a001454f8fc11f9e39bc7dd829d1f860c5417e40d3803e0a547da8fc101a63eec14e8ccb1f85034e01281e2803f3ed421f80d3003e0ff4208840d1f963f1c7e4816f00de190c91c401f876a3f2400f8e7b05450ed67e58643004e007c1c185311f6a10fc0698e471c8a05bc200923900d61b547db8fbb01c216aa00fc3b522ea1a147a8801f1f7e0e5c1cf878d1f89353e9fa8fcc876b3ed41da8c9f82de3f2a1dacfb501a6045200fc01f000a0ed2545c0251eb91e3611b8fcc8b5715242ed443f887e00940ef843f0f1a3f3c12e85aa8f1b10fc0128fd4887f3eec12991391f7905a6201825d249100167a880051c9a3f2405a8389071a3f147e683c90a8205a47e740059c9a3f247618004820b09640ed40059c9a3f243218105087e3eec0b2817302ea3d447db8fc300d609643c680048c87030c7a841059ea214c47268fc9087e3eec0298165016a190c08283831c3e0cbc19c8fc71f8a01bc74180352492028439381f306a23f047e684fb193d190e21f86431f750416298843f1f7605941cf83971f9a3f140f98105006a3f3c050806f1f5a3f1a3c6c1ef0e2f3aa47df464384b205d47e1410583e6096c08240c181823d422d5cd4f1f85150e76085198a8a078221fc43f1f9e05a47a8443f9f6a14640ef82951f8205cc0ba8fb71cc23f2c7e1843f27e114660cd81a31f7a1464056817302ea3edc7e18fc1058e45747de8fb91f7e08fc1098a8a887f1a9c9278fd5031e066c0d18fb91f7a10fc10882130f1a3efa28ccf5102d23f3c28c819b1fa914667dc81f90a863f32258c4b108b905a654f817302ea3ed47db8fc302d23f047dd821f0182030c7df85191f9105a67e08051015a05a40608f7282d305d47e1825d1f96191420481731f6e01ac0b283370c863af438b85ab0a62079474f829502d23ef27bac3a305453dce8ae8fbe8a8702d42a185b09ebf50240368fbc9ebb0a540ef4f2b812a02da76fc0c301413b160668fbe83b705b4028829d0daa492491c927f001e076a36ac00b001a1b52584c06d032a2c246884ec388023f2a0f3cd4f03cd395619e8e549d83391472381a49d5332841928fc09cff030c0304d5ba3963ee26a7c2af1f81311e0368f2a986339247db4b0983de3d4254fc4091f95231629981f1039e01b40068fbd188e08448ef41cf849a014c0e79255031e0654108820d1f79041629988c50002003408249f39bc24f7a4c7c3991cd5)))) (q (q (ReplayFast.packedGroup 6 0x418e9e28e5498a70b4c82882d71202314c140863b091a047c83194109b9317bc8d288270f323724617cbff1f9e1e4a150c2a1194e30bc2f98bb1142209fc4a893bf194a402e2338188854318740c482ff08ce0afc1508b9b186a31047e4d0e721c90a861508bc522b62f0a150c10704fe439c805903d05420b8c7e48ceaa1cf439c50b80f511ed439e07b80ef12a5438e6608a2101ee2f0286fc5470b6137fe6ff858d1be942c6643858d191d42be687858d1a2542ae2d582b4a14b26742c689a4a147343c66d8bd31be94276328878d82ee1e3212cc4630aed095612c8255218141d616b8188a0db0b5c1698188a0a30b5c169904f88be0622820d1d1144140de632848aa06736b49028a7aa0633b8c14850258b1e308a808c39f072e149a7f9c48d0ca246347f7c17710213f969fd93a69fb329cc60e8da523a237ca7eaca7319b6343c60e8df51b4a37749d180f727ce1c2a7e7c11f09193f368d98fac9f97174c7e54f29a8220b2c12191e71e513f2e2eb93d29f9321cc5e249039206123a3c4c2e90f113a562c98e9484c7125c1314fc7893a48b2418c497106108962c882249f8b157ca1f4fc388064cc27b9c0251ee5051625281449f8312840a14e9183de3a42305c39b0c1539160688e449f7f134428c4fbd896e4cd27ddd20b25253ee605d94129f6f00bca164fb58cae24ea7d6c4ab09151cc60ab87309f5301a47ec447b8c2611ea2e6c5e10b993e2616993b49eff1634989466b8bc619aa7bac40326593dce00c916e9ebf164498a4f5d8c2e176a612c4f11849120e24b84829eb30a1c93a4f5186721172305c40d0c153d2606384d8872b0e5463c4f2b808e46d2793c215283d3c96022833b07c20dc2770c0bd1e4d1b5e0bb86d68e6b17fc3cc8775256a177482f92510e69384624f834d1c213b162fa90a29d871774a284ec183c24724279852890cb17ec2fc85c110c915a62b4842e835b07740d64ebd89661b4a754c59d02213a762778e009d2b128c90e4e8b89463fc22a1c5e10a853a0e07886789cf7179c7704e7388260bba737c11f274d398607b93d89cab03dc25281409c9b3d641a291bd0f324f543cb4e499bf2168c6fe4e47895a16641dc835907f1391620784349c6303849fd4dc99a0603dc5184dc1836e06e460e4da18bbe178469548a188b622826adc0cd0315353ea2c82f09a833db415a468389ca1a0a69cc5e11a7134462d0864c854b46bc1524cef8bde17ea665c2db0ca5327e0dd8c469933184c1428790988f178c3c7861f0ef21be45fe4c318b2a06f43ba91b917fb51342864bd398962c363d1872126f51f6e3ed8c4a961312742f190de953f4ca469683491abd2a2e6e493de931f03bc07a8a28930f179c8399392927716b4326493986be50ba481c48b026d23fe7d583cb1f5123164229074914301248968372912f228444b80f101ee24e244bc98701de2ff243fc0c7012d1ffe25290328f1b0bf4328476785ba0ba4677473f880a39ca39ac7450b82142a398c0c70082024a38bd35b1931154e25f8766801b00342a986e78aba2c322a9c5531be5143e0dd850f05251b564aa852a8da306ec140925e8d7f178c8a946938d26438c85f81eb1f651a4e43f8f8903f24292343c34d1c611a0e1a68f6486cf0d9c79d46718b82452a321c4ef0ace4bd2301c5bd0b72129469c450f9016143a28cc519268516a688a90ed058e42522a1c4a501e234e228cc3cd1b7d0ed6013801d02050ec61d880f101ea27da1d8ca5701de30021cec379149a03bc5fb437981e203d44f642b1873e151470f429b920624ea00fc01f1fe63f941098fee84d72a040778c28846f18ac31c832c831b109c0c6421fa0da410c08b8f9e842f35b42c98dc6841305cc0c3420780d2092c10a925483cf17ac22e83451d0d076e13f93be83b3129407b8e5708a90756354828c83a3166c29641a3a2d24a9a0c7c1ff2861043e6e092dd1b41032e065809081a716749b140618bb20ac202ec40102e21cc202ac3e12529007e00f90e7042e42c200fc21d042a42aa007c4ad07f500366a08e8b1aa100161f08e9c800301540668fbf0002093c7e1824b1f7a09447e7824d03ce3eea000c05500023b0c73d4003873e39aa000c0011f7600147e082af0d2500060028fc1062a3d440008fb90322015405c8005001e003433f921103ae0a5400181d91f6a034c72481d502ce3eda001c0011f720644007800d0cfe48440eb8fc1000a015405c8f51009e043c3988315000500360008fb903223d44019800f000a3ed402a80b9015e01847e08e7b019a0a6c1c68fbf1f8a3f343c683c90a62344466586d48003003c02a8f51003e39ec006867f05363f1400091db00ba01b40378fbd288e3f1a02ec0551f6a02e44528fca8003003c02a8f51000239ec006867f05363f14025805d0e7e03347df80051f820c5405c81d903ae14c414a810f0d7e3f344628643072e2d6c7e7405d9ea20a6c7e280550156007c0c78339005500360028f511f6a3f0418a800f00aa02e402792110006327c398400380d600347db8f4903ad0006007805501723aa47df81a3060a1a0c007805501723d4402e878d0002000a0d1c00f000a3ed40698c9f00073aa47df8fb500063d42069cfb500aa02e47a8806b01463edc7a491e4801f01547a881ef1d89001602a8ec5000a3d4400781f503de) (q (ReplayFast.packedGroup 6 0xde644888f114b603bc60242e799c2163c65b42e5996e164c66d42a181ee418a14dd39f25f50a0e025852317c1046e1ce898301ee24ca08cc407247103a629e83c880af0a8416b846708be046414d805713ee03a4532890714b223dc51140e997a6370c7e48a1680af0a6c08c846708be119415082d700ae03a44948bd3127d03a6074811b17861c5c5dc411ba77a2f4c60640e998062f4c5db405786f203bc986851924f2370c17282e700ae330c4388cbb0bd64694962879b0f321e5c3d085cb05061b1437f913f0d66051c08d80bd098a48e478384070901015e17382e524f203bc98690e5104a22046568ccf1de61d1c3a8913f0d6a1be408e811b01d2015c26292390c8e101c418451981de150c28c830b199e1c6c3a48ef286f30de448380f721ce196c091898286f30de44c693e912a50de625290e513262574779828102461d1c93493908537046422f846508ce0a8416b82d30c7618bc31c8379053615ec25280f721ca1f0c32882db0f72264c4ae8ef302462a2a3dcc0f7094a439415087b91a6e333c95886f70d66047402d8afe8f7303dc3dc8ef28f8726bc67593bd1bb115ee2bd82db1866451466293c71b3515ee4c5854381de146466193c71b311466185871b0e3a46e495a8b1c853730042528519120e224407887c30ca224cc494892d05b6048c14d854305f6249c83b9410853710e43088e17089a426c3a39269059e15ec14d4543868a0d1c497842b19520fea28cc519178a24a45dc865104c60b6c3dc451989a2150c32882db0a3230349de893e8a87303c9de89408a33150c28c89112349150e77981230e8e1d3c93487a1129e0b321bcc2d713ee119c16b845f05420de452d8a1714b2150c1d888fa8a870f34413437989a2150c53288fd143214641bc88268a87125c2a18fc91445150e47b8543120d23de72b8ef28a87125c15fd0e501ea241208cc45f08ce0a8416b82d302320afc5158a29145e279447c849724250afe22f862f0a860afc9028cfb12be340c64e80ef101b1944140812325620b6c8d4454388be2f345ec8bcb176224ac30884970872194409182630a860b6c3a3919b24d2121c167857b18450afe22f84670c5e342468089071a363294779865102461d1c16d880c82330b4c16b82bf02322f345e58bd712561c5e0788e2682330afc08c8d091a0232949de896882330afc31f85eb023225844af89510d8f125c21c80f7233d04660778119104e18748728c9c857f28ac5148a2f13ca441c47c42a185ae0b4c1508c490e2e41b422f82bf0d8e28c45178a1113ca23e4140898f25891b1e22f87170233046436384a512be2f2c64e8d0101de4fa2363c60d20b61d148ca8ff1120104666818a8512d62f64252811888a3129407b86c71ca90afe836845f274e047c16b871705420afc22888f7121240f4478865b21cd242607880ef1c62301247bc8f71212439c07a865b14b5114615f906d08ca312422f905b05ae1c5c15089ff08a2242661689fa88a30b5c38b906d274e047c15f82a1189218ec22f905b08ca27fc31a845114b6289451c8281104e4ac42f786f50dde1be4507877924d21e8c53f82cd0bfe217416d854f173a29d2228cc4b258a196c3cc85cb04fa285c509874908a20d2c7ae9013143923de48488f30cb623da81ec941126212947f849ff88be27fc7188bc5180a184c301928a9c6318345e985eb25162eda4ffc63b08be417c2528db518962f4c86c92c50f4630d413e87210616208416d89fe857f0b5c624863b20da117c23293a705a61c5c1508a85057e20841628e30920f241ca2180f101de300a718ce3121390afe08382ff057e4d6c81e9069120f263448380f7127d41a681e9069022e3e628a2c0ef11e124064808ca49b6f17ac9324c2d97a6278a480c90125622f5a542ca85185a33ac6db86130f2932ce65984a11429437e30992d284d709ac4d550ab893e129c536509d8c6a189c8555077a33244ea828c2dd28213f5625092d29d6345fc6144dc9893a27ba629c0ef094a150c2e591a698930b4c16b900a930f17646a047fb850206ec7bf4795894a03dc75842b19b6a12746f542a1854218ec75686270c72122c19f8795056211a44108dd31892502a158c7950ff618ec24582a1067e3ab45ce82b1057217644c391b2973b18ec245833f1d5a189c31c8b9d1ba63c3c624c1c526d92e7631d848b08220cfc16986390706404416293a88cb7196c9d1479585ae18ec38b905105a61e524ffc6350c4e16ac15c4795891a047c4ff84671fae3f542c690af1bfe2c6c67081bb0f2927fe7eb861d1fb216348198dfc8ff70b5c31d848d0e2e0b4c4fa47178c7618d4317864d1fe6122c20990de85430b4c31d862f0542427424642a1a0a2187416b82d3054227fc5ce8c4905ba0b8450787fb01ee4394805871698930b4c16b905105422e744ff863b06161c6c5ff8fcf27bd2e764ff82d305ae414415082ff173a2ebc170818913c22e8c2338107057e31244934b9d93fe0b4c16b905105420b7483b89ff05a60b5c82882a105ba0bfc083906d08ce24fc4fc8c53180527fe16982d713fe2e748058bd6973b0b4c4ff8b9d17b20b5c82882a10be618ec8d28c2f985e1e62629c2bf189303c481e49ff85a60b5c82882a10c3a18ec6298dc913fe47446244c5385a60b5c82882a120da119c68d935b18a5) (ReplayFast.packedGroup 6 0x129c6ac48af8c2622ba698c5e91eb934ae19a8fba9a4f17a49b84d1d80ae091a64ec24112c2091264dd455157629325afc5eb092a12fc5af4c5b9e56117262bc4a51b91180e0788602985f17dc61784650605077673681dc985f17dc617855f06062c1c2308af31c6a2f7c48c4c2f8bee0c0c2328c2e988b129424b8a5e85d7215c71f82ea985f37742fb8c1d060626745ef84611b492f7e24e921295630b848a0492b849e0172468c60d0c1e37c2457c60f19b120262fb8fd88ffb034c757804b115d151e2a3892b1a391e9e13f92ac8f3b02241b846ff892e10e499592b08c8f0a146a844fd85d249a427e94108b7f1c8451944fd823e4fba142c3030b7e0a141668cab18b2354c17487fd0f322ffca08811f27de13f22dfc303050a12e42ee82cd0b7e0b5465586470dfe354c17487fd256a2f8c3d390f3251a047c0728b5d27de058c0478d3511a22aec69246ff8dfe316a323c2cd1a8e315c5ef82e903621e9c3d0811f0eda4fbc0c08d311c2a34ea2dfc2cd0c8e31649e08cec89fb28dc0918d34850b35446968cab0b7e350c62c8809195613f42df8c59050a17ac51b8be30ecf03dc55f44fd9a5a32ac2df8d430ece13f43ce88099d623a242af82e9050a17ac8d288731d6e1e643cb80f517fe1bec79492e08f3b12bc2df8c2f036114063ce92e089fb32ac2df8767050a350c2f58da1181e140469a8439092e13f23b3cd43195616fc37fcb9f1f8a2ac22dfc2cd1aa514061668c590bde17e42df8cab0a020ba46a945019a5a0a142f78da1059a354c71c8d350bf21e643a48f4f092e11ec28093808b7f1e6437f8749181e34ac698849708723bcc7a792d30b7e03941a28767097632723fec5f9036217bc62d45bfa56a1e646d08c0f11a21dbc2df8d27157634723b3c7fd1a85191e3238c450c8e1d9c64d46478c8e0b744048c5a9a530bc48b94d2189323482691c5e927b5347e25085fa90c313942f685dd1c99121e43084869a3707fc9914781a856193a3b9c7730f024c8a68cc4b722f50b3616684630606350c6558d510bfe1e648dc8be31dfa2b72608c0af016a0612468cc1111a2348a1e7c659063219421e2c3cf1a320f2c1e28ff69a33445c1ea8ff891ff23fc79083c507aa3d5a1e7cffb223e0f3c88c4d09a74a058a680d3850ca133ee8e981af146533ae1a28cbba222487a648d35d06e120c61408830946748ec54947d38fa6308a4b6c2d71921025e064809692670d344b648d18b2634923fec59516b916fe24b84a31a3d151e25284a314650b361668d2c8a0b03bc77b42cd859a1ff428284ad0b7e19542f2864d1fe6151c41045bf8b7e18542828cab059a19542f291511a8634f45ae8595093a303c4998be291370b6c8af45cda3664d422dfc46705990196032848e8a0b0b346078d2d1a4a30442338d3d12ea2c245f142cd859a354227fc59d22f513f627f84fd0a0a1732166c2cd1a5a32ec6a187fd181e208c62c85bf1a7a127467d92a517c516fe44d84ad030632bc41042cd995634b43fe8cbb095a350c6d08c0f19d634f424e8d010b7e12342458d4b023e0e942c688d10f52168493482cc9a030c0c6968d4319d634f424e8c0f0bf633ee2c68d4a86130c240fe825f0fe533ae1e68ced1136303c61982db0e1200347da886b1a9628dc2c6928a997734b46a18c0f197634a46928d51153e3044667ce170b7a499265dcc0f1a4a35441e68c1109464992657cfb5284d32b62ce91668fdb128c1a68a8b0b7616f43f68f6499533a5481c4ca5a20a135a64ec2d7011e4d4c0b183a525511ff66968cab1a6a2f8c3fe8974992316740478246989305f4a1342cd99960b32616ce95218d30462c98d428eb70dac3ad845c813302643e7804108b9224607a8891051d303e3098caa97c346dc26b42cb8ca2193416d85a1059617242c14bd982e605240c241dd83ba153247fc8ff1ea92f36771910a8cf316e42e18678904f03d44134bb983de41825d8c1e91c392e76255845c963b166c0884aff85ba4e8489a4abb8c224f323dcc27f0f712a4e16b808f0b3a0922545c5931c2113fe27f8e16950b116c0844a5980924bfa51cc5ed0bde2aea51acef3035e4082517c61d205128ae0f18a2989e6066c2944a2387960c1a509c7b7047d28465498c1093ff01cc82c44cd88061332181c30313cb4d146a189bd8ac62c42181cd5128422c7a17ec2fd21fa0c0a4c7ce6101ee40c24c6c06900de3f7a4c1cb9904ca3462462c265172d211642288c51fa60f5483c496b94f6163c52349699f4e042c29649618086072a4afc49f1379080e22d8106832b0654129820292a742ec6f24951a156291c2508d78929f104c1de4941815a02d421a40a98bd202a249fc05100a64182499c1bd0f9124ae25384a3146924a61d8890501ee24f234fc4030d3d249e80c8000922309d487f490981a210d2480ce491c0514662ec854c8617047c28c42a5854a0c2a47ec0ef278d23ee7718ef291f330049de893c826f04dc8fb8027016a0e0a478c5df22d522468dc853c91030b748d8905090630b7498747c381de4ac4985926c8f7317bc55f479b9cfa0e0a38bc5dd1e35196e2df8eb48c8f2024657462f82ea19422bdc5671e1d120617084808a8736b42c78d5e8a7b1c6c9f6830a8a334f8c185405785a6015c83a44c589d214ea240c30b192206c21cec58f17e1))) (q (ReplayFast.packedGroup 6 0x2c6495245478ac6151a054c59d0151408622f8524a0334064a0e8a46a033129c24d8d6c9ff3308c5988bd503662f022b1c52508be158a7fbc3cd26913f7e7f78c329def17bc25381db12fd26f62778f068ac7158c29281dd0a9e26f42778f07157a2c6c77b92e715ce4b5c2f793fd24f93ebe7c7929d178232dc75ac49f2549359e6118b311782063c61549bd8aba26f262ec4a709363172500ca5f093229024f2c49b1acd14964f284ef0a4a153c96b8eb503ba13bc86481af14013ad62a790c9035e07742b18e07157914962928d2d0a4a158c579498f8bce166475e4525a5ae27942928eb503ba31645ae898f036e381a75ac52525ae158c4f2898f83ba153c75a898f093a128c74583cd234a1e643d18bff0e422af470381af1e1e166467c8b6915fe32da745cde51a1a31fc5c281b319a9263e7c78e8b0bde323c5a08591131e19aa7c7c6130c1e338275ac1dd0a9e4d248b28e8b0c3a3ad4703926b035e112c78785991fbd3ad60ee8abc9d1746943cc8749237213bc932858b0a4e3c3c1a281af1f5d14962928be30a4a2d740ee8c591c0e333e0db8adc931f06bc6678345231d14964c78525012a38fc5f2cfb510d52f7659b8cce931f27940ee854f131d2e7e9e18c32931f263c6118bab13ee2cc43078f8e931f13bc4c781af1e1e162c5cf498f9c0e3fe44c78bb38c1e323a5cfcf0f0b323f64909894b164f17bc952926b0c1e03dc53d4b199a9616445ae454783ba3162292cff7035e279427785e703ba153c58c8b270a8e404c6118be5173e164474583450a4a48945ee8617095e3ad460a821b17653a2ea2b8e8b17b5404e0d78d9b83ba28067038c588a8f07740d7854f0a8e0d1496b8c0f131d151ea2b929d0a8e28047f88be49403303c2ee861f0df2381c50080f723f2366a58cc1dd2692158c7fb81af15522c64703894a9ff30d141a3945718c6381c5f8498f931e381c2e58c8f168228342c884a51b353fde4f2854f03ba3c3c2cc858b231e0d147efd1652692333c8d284a30f32318c6c78b691b0e2ffc0c78cb6931f381c4c78a0c9fb312942518a46966f170c2264b27966e381c5934fc9894a47c27ddc281131d3e3e2c884a51d0106ce0ff81b2862317bc307913b240a381c3d18a73035e1c845198d811f1e0c42439c5ef04fe03d44394fa7a332063a7b2c6130c1e2d2a7abd03705dd3d5616b8e7a9e530d64a2b4f1b95e615646d44c57873a308a5efcc5713d612845fc41dd83ba2f7c726d2d515512f7e1bd92d703bb077423081dd08ca3c6c7268bdf15e63c8690989189e370dec0ee4f019bee163c6c14c65893e12546b64c4d81fe040436a4c2f8916319432641dd955a077430a8c2f0bce025427793691e0238c4277854f231e149c9ee8c4c9e0f0d94a2b4f01812a07746178f1b1e0e03d49f590e525ce128ca2f8fb5079a209c7808cb69e372bcc2b18d2c9e0f24642b189749e03179c2cc8ebd00ae21ac16c4ef78c1e4ee46074e278972153c2cc8e09285e03fc7134ee38bce3d74279916e9d6f12d475ac65f23213ac62cd885e9d13265c24e898a9cc326942c889248b7b2fc461183ab181507760ee845f0b7937ee2518d6c8b7b16f42ac8e611b5237ec2f58559184226844138cde9cc316f42b18c2f1cc2166c744856306f634b44ba8d5316ba03d492d4e618b7a158c7308e8986f62f8a730cc2f0a9e13bc2de856306f634b44ba8d5301ea17ac92c8528963303d48c045bd8b7a2ab423281dc8b7b2c640d785bc96330dec58c4e5595be129c4dc4dd9894626da58ccc2f0a9e3c3c2cc858b25ae2b9c5908af3094647aa263c0291bb10a6e2cd829a83bb07745568461098d16f65548b210fb62b32263c1dd17be077458d8aad185e16f41af93fd1632077472681af098d16f60ee8e6103ba2c6c30785bd1c9a30bc2a78e551cda149a730c2db1cc12c662a785bd03ba17dc58c82c51d120b6c18987df1cc13a26617854f03ba16f472691651caa14a4736c5d9057139562c58e6d1ca93986590866522812c662de81dd155a30bc726854f115224e458c859b1b42432258cd29d0bba45943b78799234a3fc458c45bd83ba47242de4dd9804e00748e2859b1bb116f67308345185e153c0ee8aad127239342de939f03c116f68b2929d0b7939b62ac8ff11bf516f67f885bc9cc30774617854f155a24e4726852f2366162c31b848b0dba3fc49328e578bda37ea72acff124ca2c662f68b189c9b39242ac8da9093a378a5efc559134230846d48bdf1bc53926583849d15e5316e89b8a96962f37dc2c88b8e955b2ab456e85591a912ab62b18557162d07761bd81dc898f19ac7f88aac83bb07746178e3f0bce153c27790c9038a02542cd8cf326e24e4c293836509c2044c9cf802b26da116c07181750702131c2d986ed0a99077661784ef0bce02542a78e490a6a471471f8c4d00963c040ee9370989b179c04a854f0a4e188c31b8c5a861f0c3c6264e49985e13bc04a854f0a52463c3118e3f1c630d6c7184e3f8bee11ba718c4ef06d6349a713c54f19e6179c04a85270baa316a695cd2b0225384607f8f3e8b7b49942de85ed1c2e36aa6ecc0950a9e1fc44aa85269b93473c1224da18bb23b0415a42fb85f61942521c4a3148535fe2c783ab1afd366e07b8d389b33127c9324d799d2e09026a3c59327c934ee254863c9a6f) (q (ReplayFast.packedGroup 6 0x545ab41b59a1e0a1406c85ef0bf21e643ba882d068a3c440d784e70b1a1e0c8dc87f720ea06d40dd8bc91d2a2a342308bca836b17bc2fc87990eea2b44235881881b306242fb82c3050a06d406c85470aee2a1c2fb828508de12e454541b5850a17bc2fc87990f06183c85281b519de267490d928312364a0c8738935093e24ba0dac5ef0bf21e648dc87750c1e2454486882d05da140c48940d9836a0a142f785f90f321dd43078a9108c20c449478b4919de3c4406c849d14210c467448311180240249414ad99952439c5f84a9188c22a4254ec5ef0bf21e8c39087990f0646e467d90e7154d2a467248bef15e52a2e5888ceb155106d614285f705862a2c4b381b50a8e15dc543c05b1f4506d623082850bde17e43cc877523721fdc3c18a87036a33f2545c5ef0bf21e643ba91b90fee1e0c56c8a87a1ce2a2a0d9c1b3150e44245488f2f15852a1e5438f2f15392f467048e01121f040407f89548367243c0d9890a979f3824700810101fe039c4aa4b49850a17bc2fc87a30e4242ec5a4848915912f1e757938301a52d5e5518ca915412b560dd82ed12261f2c4dc4015a3764764176801495a7183c969439380b60e4a545c4e70b1a17bc546846115a2065c5e78bc915162f2a568cad519522b4a546c4e70b1a20640cb8bc717912066569881915a11fde3fb8ad916ae4a9c5e847f79e222a343fb81b91649328e4a58c3f18de03d443c4b53934a1f2c53d4b2b88be17346de4963a3264632494c58f16a519b69228cee8b0324a41d8898a88ef183c2f782851d163a0c83c859121762d3223ad15b1b6911164b38bd5104e328a220c58f19f10cce14285ef0bf21e648dc8c1d22122672176c58d22761e5c30785ef04fe11148dd41b5850a17bc2fc87992372258c8848bd081b3183c1428cef0bde17e43cb86fb0f321e0c5ff91b90eea20b478880d916563cbc5db40d9a3b2005601f8e1309ce183c2f7827f0f8e06d490f94050666036400a866d1ba2110423a84770b02192c828825705d9439e2c690e6a22f165c251834717b9441e2c7897ea20b163c63150e7a292139c74390d9835e0d1483a50c7893e33ba85dc2dd0e11290e2c894508a0733bc2498502947b290c51e4cbb934a076c53d45039c0e0d142818cba868339f41a04be5919a2f92793c0bb1e4d19c62dc8670928b0e144a24f73804e3dca17dc65705f53ca62788f28931b01ac4c650ab82b61164083509d8c4e188c9da42078bc64f5205ec0bd040d1b462af86d08aa712542a95079893a17ea21fc415087d1a7e128869e899305ac26446718c3219c20edc5ef03b525161c6894487df031c1f750778bc647ba3e4c6130f9141d64b6934726a541b616e8b4a99d717fc3cc91b90eea183c2738ceb1059251e4a380ef14152fa624d8be88cf30a1496986791b293eb67d683bd016a388c9f75063850a4c446ab92d29aef35dc9694fdf9fbe4e9a4bdc34b069225ea830d31125a5416640292d29dc301a4770466f868a20b2222c5dd09ce3a1c222866ea07b31fc24e8c6ea06f264424a89969d0733fc6378dad16ee06cc6604a6f9b4e12746ef49a98b86183c6d88a7f1d0626a2533ca67092a126c5375031a2ca4b4a52fc4950942297a810d021094a125c503502198ce126c5024c7b98d6127463d4b3b9392128459d4d9da64236727abca1f094a32fa6bbc2850c2616e42e1860f143e32fc741895894c335dc5308499148935de24d84a71ad529ae94b8a6b094e35da733c6130c1e3d947338a1f00f632d26fdc6230bb50c466f78d0f1b4a0c4460e46038bba180c9454b03893a2c0a645c4971bf50a16142846119153a265f78e89093a3d5a5f7d021214a26945f7893ca043177489d88730f32308c7eb92ee9eaf21cc60a4e4d82624e9a645cc8b06f60a12645cf1b19163d5c4398e4c9fb3126c63b4fc99f1e1dba500cda50abe2bca4f2ca01094e27927abc9a10ab2246277bcd6d1cab163c6e74d55a8222ef263ec0e51739294e24d8d549487125451f47c194a61f045214be797ce27ac25189e897cf12942538be694ab31f452a84a3148931f625284a71ab92b967ec8c7c937f26fc2538ae49c4f31842538a0a991707746458abc9c23129c5394dd983ba321c2af8abc85fb103c17e4dc99b92295c2508d9e9b9312742528a6c9ac716c41774d5984fe158a69bcbab240a2832645c5591915320e13f8c3e98fb357c2538a5698db17bc2f68c8298d3184c3078aca97f348cc6ac84991b2529065208bf898bf38444aa4bf99a6e2942529c7c114a52b8e9798bf909462faa52dcc7d093a31b2504ca090942129c62f4a4b95c6296c2518a4a95c712942538d62944f46fc25284a3144d26de7e48c69094228124afc95f15c612844db4a41894a128c5204dbb8b2237c2504ca03093e2822535d29714d52ab672a84a51bb10a161428aac9b370d947134d2f8932127c6dd4d2189523d5a632cdc90481158e25280f723f9149613f8266850b14942b181dd0bee153c14284ef219206bc6cd92d697b7031c12245478bee0a12292d0210ac617dc0ee85470a9e149414289bd20622f6c2fb8285137a17325edcc651a4234ba4f3cd25094e28da2a3c54f0a4a158c0ee85f7050a26f4818854717b6129c4f345478ac6149481885470a9e07742fb8285137a3bdc51b50318a8e158c5f18563181e) (ReplayFast.packedGroup 6 0x17749c087450bf61d2c2f68dcd134636ac1318a78956336d46b28ab11981274e4e984a509362dba70bcfd9141936e666d85951699367625584611041364e65b84a31981274e4e8849713a5334e24e8cd29aeb335424e8cc092df4bdc6df84971b3d23fe2c9861e8993036c26448db8bf21e6491b8b98908b236c47f8117108924ce4b7893312e535a68c583f892a7359424e89529acb36d485a8dac9a77185c74d4d2fa8a60902441c83303fe220a689c97f0b26267267ec6171a7533ee2508d6499d705bc8494cd9924a16544ce4ca5a7a608fa472c57711c9328e2f7907898bb15dc62e48e586061b6246dc8db11ca413264dc3150225322e206843498e3105487e4c61885a2f2a62fcc5f132d2fbe5f78d4a98bf106c4bf4c5d9796191a050cedf014202ec7fd4c51a7022bda5e5cbcb18a20e341c38f9a98a33e8c1c4911a988b0d942164b8fa4822e3a5fbc565085d2fbe8618d5297d3106c6c64bd3a2ee43725e5d1251f3e0e2c88c47718ee204723c7c5e10f1e1de41a5850b0b8e385a5e4c617095e39ea5c3cc8b267d2d5e4aa8d2696a70dac0808b9c94bb039c1b28c5e94a734bc6b484951ae928ee24f8499094e2972498c93114a628ea3fbc7f7094e2fa24e7c9cf094e12644e949cf939e126c5b04a1996a6129c24c8a1896a732c424d8a1496930bec25482ef00ca104c1de93a7004e04ca4f6cb4913da125c4f54b49894a126c5fb4b2b93f6129460249bb9376125c4dc4a51988a364c24d8a50947f126c24c8a3e961f4f4c4b643b98c3a2e1c1d293508263122c24683b9026200aa56cca930fe63abc069819d2272500221bd36f086e44f255bca0d18de48145d54a07836e2ada501cc5d140612645034ad598e212945074ad1894a282a4e4d43913912a7609182f4952b183c88292d295234b249574a8d8b1a163c6304a8b938203dc5784a878c2633ba534c5c708a519de072867694870d1c60749e980ea01c412349658e0215e4a18493589ce3a1c86c8f108a7713a42d1853a9263163c64d476784fe1d9a3bbc777289524be6ce9321092e36e2402c841100924366dc849b14d123ce2fb85749033164459847f793d212644f647359f9e49ea369c9f70936302a33bc3451739180e7ef85da8a07183c52143118c1e17748d141b58b323c2ca1741b38bde183c2fd4015802a323c00a81b312ca245c14285ef0bf21e5c37d87992372256416e8311184506ce0d98015050a17bc2fc879923722d4c61141b3836606d414285ef0bf21e8c39087970df61e645ff91b9002a308c8e982850a060c44953906c8a072a5457f8aca836700540d98c2289130bfc78c41b38bee0a142f785f9036a1e648dc87a30e42122416181b3002a2c6a244c2850bde17e43cc91b9036a1e5c37d801509120c4406c82dd19b112260da82850bde17e43cc91b90f461c8467d8015221212247c984b9161e2cac39a44899b46036457841b5802a344a06cc1bb23a5005600a894b01b200541428c51157a2d042ff80f38f461c8424440d9850a06d406c8015175617fc3d187210f421acc5068abd061a03bc85081f50239036600a828501b2328c5d540d981b2005428180d90b360b5c0da80150bce03cc64b8bd3187d140e14285ff0f421db4281861d0b1e31fc63183651949140e5d582850bfe1e648dc860f0bba1dbc2818c6306ca31fc61f8495256231f463b4503893e31fa06cc285002a2af45d580d9190d06d600a8c5081b3139c2c681bb0ce500560da80d9002a0a142f785f90f3246e42ee890528aa25fc281898b27c224f2281c93d0f8e11de0728e0888eb13bc7824445919e19a43fa41b581b20a142f785f90f421acc3cc91b9036a0624222845f0b021f1c9368be2888b03642328188836b270c3e58aa881b3036400a82850bde17e43cc91b9123206d449292a7127906d64b389190bce17bc2fc87a30e421e5c37d879923720b5c2cd81b5096a1b4c4d682e3127a0c462f791d30cee07a497041b5932e259c307893d19f625fc2c78eb481b3036414285ef0bf21e648dc81b51ff2442457992a716ed06d60da831101b200542f384b505ae166c36982850bde17e43cc91b90666442423a41b581b206d2188c31106660c445ea444199422a4a188c0d9050a17bc2fc87a30e421e648dc860f036a442423b8cfb0a864bb48dd41b58bde111467f40d988be03620d9d1d3035e06ca06cc0d9002a0a142f785f90f3246e40da8311066745845e04311850a17bc2fc85f705861e8c39087992372474c3e381af01ca38240d98e8b21763eba0d9c2d70b3606cc18641b58c1e2c1c55487c701ca38249fe90c715cd036622f80d88367097c70294090481036625c8015050a17bc2fc879923722f5406c84410f8e0d9492640d997aa343400a82850bde17e43cc91b90c1e4a943e3849f01ca382467c401581b20054142899d0bde17e43cc91b914e61f2c60e40d9802a0a142f785f90f3246e43ba860f0b1a3c4406c81b315aa23cca1189308367036414280150bde17e43cc91b90eea3c4456a858d0c1e300430189f6802b036400a83331b49005614285ef0bf21e643ba8f110b1a00540dc928301b217e43cc878316622b6460040d988be036200ac1b501b20a142f785f90f322ffc8dc845f002a2a740d940158bde17e43cc87830eea20b4788858d0f2e1bec5ff91b90c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c402862323be06b43e78107253a21fc02693691fca295444e8a98835b0a1c0d64a5586fe00aa3e7c107050a0d146c887cf0a3e2bac106801f11de294e811903b03ea3da2402c26309de459494e82850a5a0d148c48fe514aa292c54c42638bee2a9416a82630b3629e2131c1611d6a098a28dcdbd1ae2425c5294263989a17dc0b0857504c618ac4c942638bee2a9413182d50aea05840c09165253a12e414285dd17ba17fc3cc876f100a146c5d94c4d954a17dc0b082630302459416a929d09720a142ee85ff0aea1e643b788051766146c1948bdc8a37188c1ad836b0a36349a5d9cc4d1e7d2a962fb8aa502c22ecc75ac65905ee1e025d9c2851766368694e916512a12f762f385290baa18f25d9c45f04c52df69bf8112956f15d48a7804527592a962cd82d314f309042ba89cfa73e083a4c9cda10a51098e71f81810bee05844c988212622179c311859b283215d42c5945f10fe0a1400f89cf04c5208625488209327264c479852e932706046c889930b360b4c107824093271f3c8c48d9102c20a144c9851f1fca083400f89cf28be1b7453c499382c2517c8c485f70aea4eb400e89930dba1f3c6c88345050a083452a801f1731264e254899294ab17ac0d887990e922952548cbbf165230549f28bf083672a9483c8aa282c305845938285156e2ecc0d98a9125a506ce2e681b296c72a443b74b618cb2348a5afc49f27012c9e8828c8e82c3058455b8b270bde0a149888b5e964f2c9c0d98015156e12bc2f3859b22f6459414285ef02c22d7e33a93ff0bf50d0e1a1849f092a2d82593cab702c20a142f7929d18d217ec33acb07093e2b9a21bcb2917e230042518bdc82c32df421b81b3002a058459385ef050a17e43cb86fb16be166c9bf867516c5366625c81d1121e11725bec1610366185c21b8015164e0a145af859b16c73ad458e4b5f8bde17e495a8d6b15773d9494e85dd170a3bbc5b4443788be05821a1cb7d15762d8a0b0c1b3002a36642cd85e7164e400c9bf82850bde17e43cb86fb0cea3adc3cc8749068645ec21b834503a2176427984ef1f12134c0aa816101c6420221bcef720c50d0e98882850bde17e43cc859b04fe17741a1834503a2138c2778b5f0f210d0e14285ef0bf21e643a4843706852d7e14285ef0bf21e7c3bf9093087236d45af8d5ea127375c6e7853b1b950d0e1a18d6c886f0a142f785f90f321d24849879f0efe2d7c7a78dbf1b9e14ec6e5857b086e34d25afc2850bde17e43cf877f1b5a367c6cb853b16be36a42bd93009def150c7a78ef68ceb044c16d92e1040249dc33a83aca127375c7a78db4a103166c279895501123e22801c1b31b320b5c5e4859b002a3ad616b832b04821edc19583291c09366659382851ad62adc94e85ef050a3d9465dcb7720f22e12593cbf10bde2adc611839d1846183c6cc8c14956f06cc504c181002920969718c008ecf03dc2dec825200617e21edc5c325a506ce5048ab714122b9414283db1b5a150c0d943db8bde0a141ed85f90f3246e44b593e118ad0f6e2f78a0915ca0a145938bf107b62f8c2fc83470f321d242c0845487b72c9c61187670bde005414285e70bba0f6c169859b196615ec6058c21087213a42fc85bd0f310f6e5938aa9184600545048ae50ece32ec2f78285270230ac2fc879f0efe0f6c610934109890f6e8288eb5068a0f6a593ca0915ca2c9a65dccbb14f51d9e504828521021cec2f78766a10317bc1428a7b14da183c83c4fd981ee1c5a65dc28503652ede7638bb6952b2ddc9f089dc9413117c1428cbb14122a546474cbb8bde420465d860f1fb225464a892d2a1034914836cc230c1e0e7496950518ace463a826c45f1829405e5df92d2a013166c1244fad876a3eb27fcc7f725a53f66882858f04fe291c9df897e99fb31fc66a84fd1bd532664a88bf1182a2f8c2ff841b21011cee6118c01182a2eac3078ca287b72fc460583db0e763d3a2decc9917810f6e94e8b310b7a0f6a12dc5dd0ede4e043078d8a826b096c09a4aeb8bfe1e643a48aeb19f935ae0db924a99fb2ab45ee8c50965f177467e8b2f1abe2aec6cb4cfd9e9e35b469a9117170111362268b2f270236d259bcb370edd2dfe59889dd16821f2c4924ab1956233fa52aca551ad62cbc7a78b610b1e2dfa295c5750a5532ce32f8cfc8d5b4aec647443d887a1ab250dca1b19653e2e7c58b4c9f9f185413d4ea3970a12745bb48c5918a2c7a574c07500e202ac7514a99850a35da4c9c48d120604cc05a83bc9303264c1d58980938b2714574807b153123164628d168ee71dcc7884faf86b206d21f5c1a107d52b8657093269f17165c65b4e899d122c42797c61527a53c2e18987809dbf193473e85b09d6b233474dc183195d3a562c98d5e9d17164c6314e898b262b9a575ca970b2e2b9a570c495093e2b824ddc9bb093612945754e83816a04ca6b5cb2f0b2e16447a78d6a96df2dbc5cb4a5f924a165c4bf490d94be24326e6c42b22c536ae6fe858d1be5338e24583bd016a388c2464b018bbe2c0262fc6130c1e338a19ec23d067a13e2478c34d11e12dbe2cb8d8c86873d3c6af40cb98be25d2048d1790082032c04883f1015e0d0a3e0ca550bda1f0252ac5dd0bf617e4498ca551f161e6495a893094f34a7496949a3924e405a248c1dd25a504c6248813084c7) (ReplayFast.packedGroup 6 0xc4c11f43db88c22f8a1c7c41b06920e3a1aac40909910d0e4058efa865b4ce45f341d183ca22a20d5c2d505820cb20b0cc2303762c52096c2d51a75020e2fb8161009a0224096808309de41ac0e8835b15d24db49b9847481070224277812d03a2166c2bd804d00ae36449da80450f9e020c697412d825a0a1494e8343262206aa1a1cfcd025906ae2ff879923724ad422f8342825b17dc02682c5050a0224096856702c215ec8ef90ed09de09d488090b920a2190c7d181f510020d52096c12d0bee02240d5918f08de10fc17741ab825a0a140d58e3f068a10da0d5c285068a0f6a096c089025a0e5c828412d850a06ac5c38e3f236604b2226c4a3068e14fa1edd29d089906ae94e81ab07b510de2ff87990e924ad459785ff0f321d245ff8c33274e0b6c08f8d9327be10da226c53f04f10f6e2ff87990e920f6c226427988924b4a04bd3830915020e120808304f1022602681610bce17dc26c808910fe022423080968a3706dc85640978cf20a142ff92b50a364a7455d92ed25a619ac0db8c68811301340b085f70112179c2ba84d9219102262fb8575012e19e4044929d02c20a142ff889d0f324ad45d991b906d60d6c9b6852b26220d0a295cf7312aa34c204bc5bd0cf24a742fb8097229e14ac3158637185e418a2dec04d04ea17dc2ba8679011236441068345050a17fc2de92b51576007c70d9350868717749698cc7180e0d0c9bb8ae08b7b17fc7a290628a372b8c5949016812f19e4044804d0bee19842de8805009a19e4142896b012e331c28d8cf505c235c204bc285011219e40b085bd1ee622745a989550c2e17fc3cc91b90bba3c1404b827d173a03941478a90900b12e42cd82d70aea2f722dec5f70cf2013414280890cc216f416b8bc91aae17fc3cc87490dba166c9698ef7068a453a33cc45f011212d440286150cae3d5402682850bba358c61982ef05b6104c24585ff0e124c443cc867919e21dba402c45f08ca022402682850bee20142cd914f0b36243c16b84b52312042455b8d08921f0b5c26f8bc8900b2ac48b2929d25a6128c6c28cb713262fc23c0ccb709323332044c089009a413a33cccf712522d6226cc2c509b114fe2ee853f0f3217e42dc92ea8a7f1d2459b44498c26183c65f43998baa14b2044c161050a02241b1c61d100902260448a4f1aed0226572825b08ca2d2404442638bba17fc498825b8cf24b4c308860f181242646ca4089a7024b4c2dc85c50c1e309c6d880890ac629fa0d5d2d30b7202262fc87990bf6096c5218db0809b058402680890356414432182630af50d561aa85e726da37ea131c6370c460d541b084ef05aa179c1d493708357013423081aa835b243c79f41ab8112261c0b081ad05ee01340d5836305aa0c6c5e4828504c50d8e2cd85e71d6e175443f41ab8112261c2cd82d5009a090429f83a1035506b60d686590f0106b602681610732261c2cd8285011226a422481ad04c612bc756836288930b541938bc904c717fc3cc874925da4594969854318ae3c041318ef705ce484c14084491e2a26924d4c2d50bce3adc6598b7c8733013404489870b360b541208e9f02c2166c73681d1073214a24c3c1611d6a261a4c9c4a3104e25fa4c3c04d050a11942ded2ed12d50d8e1b183550b7925ae94e90308a7f166c169853f048113662ea8986857f17e40d88e5681130134230896b149e0134044857b0b162a62044c1611d6a25ac1428089149e150c62b9205057d022626c85b9011125ae232804c90ff07441d090c8900b150c62b826301ee25aa29fc1d109e6083a26ccae501124e044d4409786d60d6c5ab404d812e0b540268161050a17dc26c84b910fe166c8a7836b06b629e49bf880500e24db44c9853f08e9264e2f385750db20c7c4c948058b36091c4028575035529e62cd914f06b60dac2f386171ee62104840937090ff025c43f804c92a312e400c81011a1121fe0be82768b7b4db4771453f82260c4c10044d98bee21fc04b42638a8616f462b4097809a058404b84ef04c609c40e884d90a7e20162cd82d3048e01d427781d10bce41ac1ad936d1f1234c49bf83351d2d14fe131859b05a6025c27781d1009a09c426c87cf048d098e04b84ef009a058414285e70bee098c30a8eab0a7e38c48a786370bfe1e648dc845f231a117413e80e5051e326229fce3f02c2517c131d29d050a45944a8845f22ca4a741428088812f01342fb80970b360b4c138914f0aea1364131409782c23ad404b82851b41025e22f85f7012e166c1698ab70aea098e0d58246835b14b4297853f00c1025e94e804d012e0a142fb85751cce022657292d2809b058413184ef009a0b540d6859b048209240e8881d01121f3c1ad936d1a624a5440282011e092016194831502262c720d6c04d02c2098c40281810bee13bc14285e7113a29e48a7862323be06b49b48f3f0202295244ed29d113929e61b5835b09de4db4698929518aa38c243fc18108dd201602681811c7d013613184ef009a166c16982491e9207423e7cd91041d01363e7816104c613bc43f8615009a4a7414285f70bfe1e648dc889d1c62453c402863726223c1422e827d01ca0a3c7fc489d90820b7c82c487f850a45943e7929d12a120167d68b9c8f9f117c026c1610bee0134a2f846e809b4a740268a4f153101360b0826309de)) (q (ReplayFast.packedGroup 6 0x4a0c55a44b1894a3f62227c2670c06113c253c2ed14ad113e4fe82811efe06ec4da426784ce09e4259859d0cde3b4c22742678c0616343078509094e12c4a1c85250bde09fc68f826716e114969028b388963163430789c90bde09fc7af89d520f22742253c6030a12163430784a717be33bc2584509806e197c2848183195e3b7a227cb9f10ce113a284c603027e14242c6860f28722dec5a2852513bd180e09f86030cf217a413c859d096e45ec6158c97249606ec59046799846323c2f7924b1d4206ec5454677936e4b4a337c13f1855180e611943916824c7492545b9a8722e52227c9ed0bfe3004605879908721d242c0844e8a132cac7ed8bc50c26236a26cd439168912c65918b9b174a16543098fd4894f271c4f189e113d627bc2ca8613194504fe26c85eb0b723a1c1a284a7036209e42c6879917fe46e43cb863f0c1a4e04a1184a1027e12c467e8508896317a4169859d096232cc0728e171e2e1b4a09fccc1180231bc3c9813f256113662dc858d09b227da2dccc2303621e648dc8c8f01b22c6a29fc1bb1381129e29f81b1094e1e6229fc5eb251a308c90d8aa88a5706c43cc8bff0c7e4a346b38baa8a13142424a849b14d914266df84a114c5129e8dc8b7e8933492c74544918bde1e9c0f342798922157c13c8ae6892312440f381af2496079c0d78e8b251112465f88279850a09e2229c281190509e613c84a70b26079c0d7875e87b7092c8eb4279850a27dc0f381af24a5079e0f382790106360213cc1e7010609e4142845307b6117c6b98679092203bc24c860f1335126613c83db08be020c14281e71ae64b4a248c1e7010635cc1428ad314e1114e0f3808313e21f3c611860f050a252221bc0ef133d09e60f3808314822022131c05705b1096e1a6845283cf079c131825b10020f6c0ee8437250609e4309895f25a509e650d82790b7219dc33c443783ba2ed492290de87b7020c7c9427994324b4c3088cb084c7117c12dc25b149e079c40081dd04c609e4248853f0bfd098e12d880103ba020c295872c84b720040ee83db04b618745258b4904c5096e40081e707b6096c0ee8083086e3e4c248d2830cf203dc56f4437948a163413c425b83ba2fd46118b490b1a096a1edc1e7100207741ed861d086e2f9a1edc1b10f321d248dc93810b1a308c6ae8207148909e686f8a14840f03dc14985092001079e2c9880103ba0f6c0f3861504f2124424c8603040e28ec53585ff10f21e6407287750cdd081e0ee8b491f7e29842fc8e8709ce081a248c27907b6164c40081dd0cf216e40728345173a418213cc1e7100209e425384990946293c5a48a4c84f320040ee85930b720d3413c41e787b620040ee82e50922219425381e710fe201474385eb08be491a402c45f14d5079e5128a1903ce287a248c1dd0922219425384a31496120450b44918b26289c9c08ca71462340c68a944b10164f221edc80103ba2efc1ed8491248a2d243fb44918b2612421edcc230b2620141ed90df094e1fdc4fd81e79f5a079a301c5e91432286c690860290ff0d1422f9247147631f487948658b264a0c0ee85b90cf20d140728865173a1b7496948658b2607742dc834d18a10f6e2c98be727020f6c2dc480593c641245e2480185ca00522dcc5dd10ca16ec2dc8ed08fdb18343a247cfa04a2fb2337c66f173914fe52785dd0f3214fc5db472d8e5a30723bbc97d130a0d1c4b9471792f624ca33cc7170b72171455f45ad947628f2243c495147d0e3e3078d7e865b126c24341e78956079a08dc13b02350b961c788230f9e3a341c7832d0eee0a1417282d5103a19e42d68c488cf3020c14282e50bee0cb42b781e50fda3e4c98881810cf217dc16047ed8b62104c9a84679a85219e23e7ced7071d1dde041838f050a0b9430a8b650eee167c5b0818120c51dde14285cd05c919e65708a390bf519b62b781d0865b43f41c742e5871e208c04182e5065a257c7448c6925a50cb6172832d0cda06ec33893390cf23a2c623467985ca0cb433681bb249519b65d582e5065a2efc396866c8a7f177492287990f9e1fb4922932f17d50cb60418d731f2622bc96942e581060b94744832d18d2117c2ee8aad19de1d146478ab30eee2ad2196ce89137e14fa172c38f010619e419683cd0bf21e640dd91b910ae0b94941432d8cf22efc611845f06591f3e7638bb4865b0cb43e785ef174223c45d147cf8bf61cb62c98bf08cf3020c60e845f148219ce7c988af19b633bc1408a0b04ce31aa335d439152d190e0ff8bba8b7b09fc1408aae8b071e0c2c14567836e2e2229fcac9150e2ae21c7c285071d1326273858d0ce510fe74382078f321e5c1a28206871f132421f838f0a7e4a0c590453f8b26363a264c43f010637d221fc38f010606c43cc8775087e3e4c2b3853f16be13222b3cf931bba2d7c6c0453f99aa3f14583443f830210fa23ac4a308e914ae5278593148e1d9c6af44c995ce3f140dd8f11196910fe1c780831f2610fc264928315cd13662f589c3211a29ea264d2832702129c4e1443f9b02384421f44758b2648f221fc5eb0c1a3e4c2fd4437a5062ab49c043db869a30121c7cc2b010617dc71a8bf1087e10dc23a81b10f3e1cb460a838f07b510fe21b8bf108be17ac21f4475982a1fb4600443f995230021c9c347072510de0418c1c8813) (q (ReplayFast.packedGroup 6 0x35444e38d52898b25d45f18cab08ce0a042f28c0f1a7a1314676865d08c634b407a849d23fa3b9495891a71a6a1bdc37c858b025a1b244e48a3716ba242c0a383d71a4913162628d5305020b8498780f51161272610885e3181e127458c861e898b131465549b59cba16c2448c49d01ea14f42e3d1b90e9226d2262c65517c60a042628c5912ea208c231889119d9131616685c70aca35242a78add17c619544ba82cd0c2a272437a86ef0efe1bec76282db0c9e16842628d4a8b8f171c458c4631a59171e30a82cd0caa2f8c3b089cb19da0aec62c8add12ea272437b874f0dde1bec2338d3d093a03d48a68ec90b8e0d1432685a10ca2352c45882db16ba3b142cd8f331a91272e5f182810caa25d42318891912234b24e4d1091a5a4ddc9588b5d01de2c7451b49c799563f1456e46d1859a354c2f58d4317c632ac3688adc840f1d248dc9423094a081a4dfc1af05c926de1748ec4936b0a3c2e5914c916316440ff88b125611aa613286a88faf06bc3eb46a9836e08943549376927f24fc68749af9702099457e49a99f6a0bec05b499b838a070c015495d935e0ba44ae49938bb606840709400930f2dcc5778bfa930b012c02293b48fa74a243e9497d80e201dc1fb497b9f3a3e8423e8f6e92c7179c4b149738bc63cb248ec97312f624722dad3570b6925ee132892492e709944b349099212058a4b5d35721b9258e2cc9146811302244afc365285d256670480888f1707743c548839106239a4a4c5650c1124fe588826517111fc649387f0927716c494849338b364ed2498c2d30632243a494c56b1dd5249e0f0866c9237166c27981c30a59243e5ed8c649217185c2568cac91e323c470a490982e6356a478d1ad1de522762f2889c91b70d946cc489d8c2a19548a840e38512038a1c7cdf91c0637546c6838f1bf909e607b919d04f121fe1b281b490cb185c2f492432555218628b81ac8d7312ec35c480b8bc2178c600480986b20da49b648058bbe351a400d197028d1e9e6f48791893a36ca3bdc77b15da125c57c477b892a3a123afd1ab18291cee686849d19fd1b4e1328b30837306e49138a96837306e40de8aa88d4735a421646798bca3db415b46778002249c10e902e8a5714ac48581bb123519be0918c0c8cdb0a2415a43b5876a3ef232fc4b90202296479f46439bd2127c6c646038c26183c4ac45cf982e127460145b9895a1cd224cc50b0b8612643bd45ad9bd22fa46a8455f9d2e34ba292ca3b0a4914ae0de931e8a4b16b42438cfa8a274e5458545098b2a45b2283cc19093a301226cd0a7184508d62ce823503cd12c603a8071048912663a78fc686e7005c01183732765120e25d808b20f9108e00a82ed89620bb42af855d0bee13ec2a38e35123211842af84fb1bb244ec3cc87492372280472480f51d92141c88542fd958a450a176c13f0bee13ec24c82fd0bd20bb42ce848308d6108a241c5ff0f32120c1a28775105a2ffc09f849909760bf42f482ed0b3a023c16a8c2309b2058c08f85cf0f6a1fcc0fe86a319c1136607291b918463c240dd92b11595120e09f82fd09320bb475793530816118448483da887f103486e442391ca3ada176c42305fa13ec94782ed0bfe0d143cc8775105a144c6118c310b7206ec5a5843f167d0bb617e84991e76039421185ff09060bb43dc8c2a89071e648dc852b23a9108e09f86590bee108c1e781aa884704fc0be8659006e39f49dd42fd827e126421182fd079e0f6e3f9920315250bf621186590c2a04fc24c84bb05aa17dc27d817d07520b0417e863d1e46509c49d856e85fb17dc09f82c109f6072416a849909760ea40be81790846196425883050b1618c41e78ed7284e477c49d82fd21fa4c942b7866d03ca28e426c90ed2202422c8929129127e120c1ed850919d6415a284c16702d641ba26cd3511276340472c8962890750e4241943903722efc0d94423827e0b5424c84bb075205e426c84b10bee11bc2ff87990a124f3c211841101a5142625d808f09f61fcc54981fd035e3f447388163023e1dd45ff8f1118463c243519085197d14062278f2a87470e841d18eae89b312c427d928f22ca4d2439d94391975132690b8c008963060409f44a785823c8a24cc5ff0f3246e417281af094e1dd424c8bfc894f0b940d784838992308a227c029210d10fe0d887970df61e645ff85eb05d210fc43085010f650bb626c8bae84f3048c241426793ee1294600413f827e00520cacdd1032904fe142813f04f2180c307858d04ce17a425b82ed089e16748bd84a70bde12c2253c2ed04f2113c2ce8267096e17a48bd813f0c06129c273858d0c1e3a1c1a285f90f3246e413c84b70bbe44443c8827f096332047ea8a0e894f09e4227859d04ce12dc2f4917b0cdd113e22782ed0c0616343079439094e17bc59d92d2894f180c22782ed2872099c2c6860f087e2d1c68f89ca889f0bb4301858d0c1e129c2f7844e894f180c2c682ed04ce09e425384b70b1a183c2fd85f924ba1e643c1864b074a122a253c60f094e347c3218b2c894f278c0ff89c6887f139c2c6843f0bf10bb622f82678c0616343078267096214242f784a71a3e4c5c1768aec8a13099c301858d0c1e19da258c2670c0616343078bdf19de113e4f08fd51749099e3018267089e12c4176931715e512c62c6860f0962) (ReplayFast.packedGroup 6 0x7740ea810f0422186c30e808b0416144c2f581b328724bc458189868117016409a829f03ba075418581b10f3246e411b875e80b30a7c092835d09de124c6e4896f0bce3ab4087821100b2471404583b727264374829408b821e08446e491c509de16642f384931d5a022c9c9405992de0494277835d0b32124c2f3829f1d5a04d4296870f00b10a7e09a8285021e0ac46118a5b1c0e06dc14f42b183aa043c09a8d75056240f47d381b0848f179c35c41d59b92043c09a861d098a0a1441182ed048e31ec0ea85ef03fe40e432c8bff0f060b2a092c1251c910c2e53793390a0d08de087861d25064ddc1234125846e04d409293390ebd08de6ba8dc9098a0ac409a810f046e378c2ac81b10f3246e49bb875e846f372426282b112a6043c09a861d093a3c6c6d481b103d21e640ff84e90b0504d63af81350f4e37244b786170bce0b5432e86b925d904d609a812483ab376c24e8da2826b37244b7849305aa185c09a8e2b0f4d04d63d3810f037a35d414081e903fe04d416d87b0826b043c0ff896f037a124c0ea825f046e04d483f86f5023e1e14999864a853f2c1424e8af084172b1c24e8ac283ab0a0408781bd03aa089209ac10f037a0aec42b91d9026907a66d6849d1bc904d661a849d1871043e105829f021e04d46e492ed1d4616fc0f4892e853f372409a92ed1d46124c756808f0b3a0b540bc920910ce4f3a123ccd31979082e75192ed026a242c4b74135826a4bb20bfc16303fa44ba09ac135048e1e440bf41e98c3a0a7a0bfc1351d46082c0f482471bce05fc2e7828111763dfa14fc4c925061dea123c1351d46372410581e90c3a11040d787d284670a042ff90db06161e8a105cdc901a604920f4c2850f4d0706549825f211d065616e830882ff330c24e8cd6826b3a8c6e492ed113a04d20bdc91b273e15ac6c841359b920b5c249873b1aea04d424e8deb1002305209ac2d7180220046da41259b4a12746ee408b81160da41fc405986d24e4a019c0d312be160401940558d2626d43ef405393722a8c0778912806750bc2cd939f0012179c01982d30c7a0fb47c44039a0463da40f5902c8067179c2cd80091e1e50bc069895f020e0d1401c829500660134029855b15e62b344e181d91551014e6d48cdf1842076453b40338b363c3c9cf84fb20463da402990231ed200cc10881e1205a06440e086cd242204ac107903480a707ac760902c80734fe415e80151152182458f40098baa034c40786170b3600248648f070a4e06bc1a2803900aa0f1c6cb8ccd14c63eec60540398c2e460c6954009801200e40e1820e807300243db80d3101e215431386170bae17541e1859b0422279c1af8359282a1ba4378805300b2092436d833500720f7487887130e220a7c0b5813480b31edc37880530c2e08441f3822d0e220eb40f480591cd60a7a02ccf7515fa049456640098baa41cc313861701a6166c00482471c961a5c02a83348013189c312859b0a464ecc0bd8009048a08cc44383fa8013148c06983c30422324c0bf91dd02261c0ca0a800900b21c4c94c86ed06621cfc8fd86f10e6e15fc0ca417f8c2e1894291859b23060fc20bdc0b502f6009c0ba874082f7166c31285232766266c0ba833f0225034e069817b0052009c00e84dd178d05ee069808f05ae166c2f3817b084a136c907874082f7023c2cd87e501a612ec4be817b0bce0b5c2df8e5d0fe6082c26f86b882f705fc0bd82d70b360fa49c5899b286d034e2df935701a60e8c36785bf09763acc9c587b28747023c25d859b0052009c00e8f2906b22f1c8e083a30d45034e06980cf08691ece4cd84408b7f16fc3d9852326a63abc2058181074643723d9c7b30976023c54988db05ae166c2f387b50baa175c84e91e913ce009408481628b7f16fc3d9c077015602cc0c084348b7f12ec2f3859b02f2273c3f987b5279e104419a443581a64d4c1af8434861706bc2df43098616039495886ef237249a438d83090f650c2e25d808f05ae0c2c0b1480185c2023c9bd871b23722ffc958910327bd1df625080ef10021f2a148c2910efa1bdc28889f18e9e29a24f7c56f0aa244aa440c11f110127ae2f18ec693cf179c6fd852c86eb03d4517837493c721a421189069347148c1b64723805e02ec39f872300fd19de33b89a281f7006c07d478780da1e1a4e8cc95138f0bb464348b1916250924bac7df163d22c64588c1f24e22cca458cb13183e2e2a413cdbb17191d9e100861524c2044c18a82fe8e1f17dc7d780828da31c3c0a244c585aa179c30a86590d71013602684c5050a3542026c4c51aa22f8c6558281009a06bc86d404d995613143688d53009a33b45f182cd0ece28dc6a8808326ce209c2ff85bf0f45209e5ae8ccf17c501363688d53059a13146a885e70c2a1d9c51b82d50cb21ae402681af17c64d9c65546d1898a35443688be3098a35440d887992372209c0d788571955209e5f184c51aa217ac0418cab21e603947048d2d104e25d23b3cbe3116213146a8813b0ece079c0d789e70bba303c4e389cb8c3e48642fd49c78ece34942c78d4a916313146a8813b0ece404c0f34767898a35444588d2d094a1d9c2628d51116207744e38c58916313146a882851162350c2628d511c12039443c8caa939312943b349c79a5a03dc2628f171aa122c626284fb059a)))) (q (q (ReplayFast.packedGroup 6 0x502c04185ac80bb4fcc82e403588fa035a008c01100ba00d40ab8fe680934f447c04035806a4334024813b00220524841905d0006059c03e90d304861a9c906812908e211f48aa90ce80fb036c0b38003040a43447c0802f01761a2c73a807f219e0f0c19d8e42806b004409d80031f021eb403e401180220e6c01a403b85e6090a008d0d1006a00ec7c08011020e000c09d8157015500d6001808b006a43347c080ad21a24f4433f922920ba090c8418149041102b60458c8a81571eb47f340358092004476c8edb15f60ce41b783c3006a420c055810b004a037c82e8ecb0672000c70f8383187a433c1fe90d3048611f435389950766083c23c40ab8022012457d833906de034c0558535004a00440248afb06720dbc0698003015a145c27788a9041a387c61e8479122d02b676c8edb26b102ae0088108806b00440248afb06720dbc2cc807301ba255406e814912d1004623080ab21a2004423180ac802302ac868845b219a0494221800312e23e0401a93d10cfe1a049148725069e0d4c00884fb059a25e486984c324de4172056c45b219a039400183d107a63e041c4892d20be25da055c39b087d000e00190d109ba022c64580030736434204ecf3f08dd01f626e90d080bb117c08340038006105c0458ed91db63e0402e807d204e1cc40ab929b0b3a027419f83e308223d9c0b98e92813b4a6c02081570e621aac25e407d81563e0202ec00300ba02ac813405d82ae080a001c07d20ba000c8668f81022e409c22d805d020e05e4650407d80ba41740288fe7017e022c76c8edb1f02045c81388c9219602740c28d5b17b204ec0ac815b09be420c03e863c813b000c866905d1f02045c813845b009202740c0810c813b0174195905d1db2022c7c08117204e232486580511fce02fc76d8187027605241fa908300fb036c8698401013a430411791de80bb417402e813b1fce000c8668f81005e431405f8117204e01240a4908302ce02b486a889f071a39fc340925702723c9c03e909f2182084449140ad88b63f9c7c0804f218a01a4137828321ae427c702940e80bb000c866805d21aa0e847c080ad017b016c02640ad8116434c200805d21aa000c8668f81009e43147f380bf00d209bc86b8251015a13440d98f751dc21084108909f0786148c35040ad830e06240b28305099901767c0805d071a013202ec00300770e5c8664027817e107c03f4003824a3f9c1ea8345082e000c01d88c9004d00ee0568f81009e0f5405f80691db23b6c46490cb0076084404f869524ae1d0c20e84d119420cac191805d1d4a0594415905d04aa045c1179027215618f202ec3230656084404f868b21963b6476d8179279e017412a825d045e435c31e83f50826053c81390d3219e06fc841405da19602fc034805d21a500ee0458276804f432c039807500ee420c86083f3058e21ba001cf811fce431401387271f0243147f3802724e602f41ea8345082e000c03b83f3073e2252013c3d50d1e0c1c79a8211021d000e8628f8107aa00ec03492731f6e02f470280ab204e009c0278ed91db6417409a869f21ae000c197835109f6140209ac16f21a5009e813804f004e037482e908302ce1a7c00190d681d31abc08e40ad8802434a050d3ef020d022e09a80af015a0a640668fe7218a022c1088215218206a4106408b81161a3c05680af05323f9c7c0802f0332033c86880b9013e288c04090cd219e0f0c1dd408b8142409c05680af05323f9c7c0808b24e63ee4055c11720b9028605680af05323f9c7c0802f019a066486981350116033c86880ab1db23b6c06f8c4f210605ac0ea80e9033e3cac19780a1113e072c0e384fb0a46084486683d5013e1ca41a840a1826a02b405782991fce01a47c0802f019a431406790d121a6100404580a104963f2c86040e9815a02bc14c8fe700d23e0401780cd218a033c86890d30802022c05c8e05213e3edc050821d0d02094492b90d71446020407490ce83ab033486280ad015e0a647f38f810116033c86880470092381484f90cd1f6e087433e809e8333033c868847103320754841848d0c6e18ec25680c71fce04f481380cd218a07a402380491c0a427c12490cd043a0f5454741e9826a11c40cc81d52106031c7f3813d204e037c9f7853683ab066409d8135015a20420ccc0cf21a2434c200808b0172031c7f38069019a3e04862804f005e075482e820b0252420c0cc81e900fa432c495868a841700bc02780690d76488c9398691066e3edc130807c83d303348628f81026a022c7f7819902921c1408b902683ab434c0d9c16f20b9066610882152546430209ac0cf21a202bc0568ed91db6434c2008299019a3e047f390c5026a06641cf8d288333022c06790d10172066405e4135815a02bc06790d105323f9c1e183cb2366433a087c215021e427a074c3c307aa253c19d90cc817b3a447db408b819e434404590d5071a3e02045c0cf015e02f42a0808a817b02bc76c8edb026a43341e4833901d214c48b8905d017a033486240bd817a031c7f340bd819e434486b825104be434c0b78051080602e40578ed91db601a445287650b4e3f2c8608479017a3a4c4c98e04826b033c868812587123e02087c69b2181022e7c090d107120f2486640598ebe0164087873b1aea07a43548e4880b34bb402c8135053e) (ReplayFast.packedGroup 6 0x17a409f81dd18463f5c0458c2b00e22f5427f85d116622f042d081ff03721dca03fc0ab06ca0a142ff87990dc6213c0d68e01035e034c5988c23015a2f0403f8c2b098a4c0c11240ab88be38240728365050a16644fb84b7182a12841da85ff0f321b140a08147023e01e49f79178811741344fb84a11fe1020614281b10f321e0c3ba85eb184601fc60e8f11126a06e203fc45f109e0d940d68e01035e034c59885e9050a06c43cc8bff0dc6308c60a8bc12702063c0ff84951756089c60580790c2e490c723937080e301f42308be300e215742ab854f183a26f4610407d8bba0f0c425884d0c7e195c32c8c1517aa022c14a81dd0bfe1e643d087a30d8a1db4390807d13ee12848e1870909ae0c340b8824f080203149598337105616943b1925705ea3b1c2678f83024624f40768fc10442020203ec0ab0cb2022c0ee85ff0f461c843cc878317aa18b403f8c0b0e120c3416d825f00f902ae32c80150156195c02c85dd03ba17fc5e087990c261dbc056cc231fae034c40c40ab8c7e18ac31686590cae305402c80ab13ee0a142ff87990d8a160439a40ab97aa27dc600884b109a302c055829503ba17fc38487990f421e8c36287490eda1c84412938f23860c341a2841708020314260824f07f64acc03c85a5153a050a055cbd506662eaa045c659002901fe32a8c2908c201fc8bf8d9b183901fe32a8c290cae305432c8bd5092a17fc3d0876d09ae105c3d18721256a18442ee8745061a097c6118ad9103101f65e08653091616841ed83a518462cc440c858480e34fb4384406783a6000a031c4bb05ae023c0bf896c80bf3ccca05804b15ad01761cb8f3280ab048c3c940498af200f6170878a8077178c0d14035924224dc0db8914806307240188b89183a0b1401d4031807a00d40dc804900622cc494485ff0f3246e477e8db8806300d401e80490372072413a805517aa1b4c0184055806a00f4a1c40498cd62aa201ec285006900ee13a893f0a362c4201ac275118a07244588031858a42b2016c5bd051d004e0be84bb1d5a04bc3d580b6800300d401884690bce0e1414a866d0402000c01d805500260774263805d00922aac01e8feb1ea604ac0d09211005619fc016804700c6118400080f515e9017601a866d006200ec00984c713361a6a01ec03506f6004c0ee8469000637e4299803d00ba3e9201ec013006a000c234837b03ba37e42998295070a00f4877805d86ee16c2009c055006a000c14a83851f4601240098ffd007a43b202ac035006200ec336804312aa0a6c8e2936d0569004e0248fa3006a0dec018803b00060a5427d8385033a2e4c3f88ffd223600bc7db822b1dea19fc340910122424844392824d03ae004c1a883c32365012601a889f007619b49eb82b7053609a201dc03500060a54039807500ce01c403b80951ffa3e8c8769121212a02ec129803b20e244ac0b380db023100f636f8fb6807702cc1bd85b0806b0dec8e480319272020c2348b1f06f600ec49c808308d200d401884611ac100d62f38617006a00f42d78f6d0d2500f630b803d04ea012402f90fc807b3db43ef40358b422404326862b0a5200f427981e10fbd00c601d8939010611a402e85a1120200c413a80550a4100c623489390106017448085a100761f7c018864f03ca0abc17b88c51f2244040fc90ac806311a449c8083120200d431586590a5e28a4162803080bb01f43ef805d0b5e16c402f80af016a11940c5407d9272020c234803b04ea11fc2d8869303ca1744230880b071d017602e807d1f6607d485f407d83f607dc7be405f8cb2079417b942a80bb44347cb81f92165015613a85d10626074201ec2751d82148418988a8807711a449c8083273e015c864859b09de078401d803d04822c7c45480490b42240487e82c4809322a434980550b5e0c9c785403d845a25d201dc59b273e015c9da403580ea01c400f859b1a39007e04a807100ea3aac00f883280631fc40f1401180ae4022001c011070a3e0401d90cf00060e6c1cb90d1219a030c9e886890e860ffa008d0d3002243347c08003011601748ba868527a2434420682a2802300448138f81009e00ec867806f0006022c01a826f21ae101c01890d10186434c82e805d01aa05bc35392351cc605a43c3925704a2432c86090c5063209cc108822d14463f9a018c08b081a10c41e1905d011601247f3840d21a63e0405d8011204e00c4001816f00fa3d0c84186a7027a512201ac03b219e0044813808b007a4344206905d00923f9c869816f00ba01f43539083241a00d2024c3e71d1d00f682e80031f0243541c68011204e00c4061805f0cfe48a409a8f428077022c01e8fe70076102c1ef84dd086500ee868803b219a000c03f867f009101fe9148108807b0044813808b007a04f4841841113fd00f67c080bb017e0044813803b219a00f430583c321a602b403f403b815600ec7f340bfa1a202fc7c080d7219e39d434792350213017486940d78076434486680030f5a3e02056c68f246a0176008902700060172055c3e1236500ee0089027000600ec869905d02de3d0c8ba86851f723e0201dc03b082201f604589fe80773e041c28011204e00c4001908300fa0f0c1ee83e121a23f9c05f905d027a00ec03f407d9c3e0cec0459185274e4fbc246839506de0db431b90d10096)) (q (ReplayFast.packedGroup 6 0x4762055c8f50156281407a89e0845f124c6564227894606ec2c9834d052108961f2842c84470ef44814091876a0242110cb9d1e4a123a10ec34b06e9085637c944c8417215c66a420998460a14788419788c60162092c125127a42942f5899d09ce065c0074125927a08240928285124a256c97890f3035e03940418e0901a61602104c5eb186d04962ee8503120a183c2ee85910ede127c26880590f06084410483b9024a26744bf89a110ca3a72092c2850249082630185910bba40dc3b7420585760802101c0f703d306ec149850f13e21bda0ecc1a9127906ce2f186bf0f92187c12f81af0e1a4e6c12041a98376003a0d1c58d1b6d06562c9849f193d014e02980f101ea26ca0c5c4b51ea905fe0d780e51c12020a0a0c95f1d3a11842ba4123830a062a007caa9001e03940d18185001e041c00780e5030a270c0bf8b0709421bdc3648141023e4fbc57e81231599063e0c28adb035224620c2cacd005b05fc0168675001e0394554861305024ffc8d3402d801e03945548acd030a2af401686f90f4644ec58f883115b6063c2318af2831f24640bf8b07030a2af4554800f01ca00b437c87a322762c7c2f2849d032a2b341408ee515fa185c8a88a9708861bbc93481b31636063c5904195830a2af45668613001e0394554865d15b6065462d9214830b2aa4566800f01ca4ac48dc871b03b22c7c0c2865d0caa2b6c9bd8b20830b076458f85e51552003c0728acd0502184c0bf818515e6016447b8afd0c2e454462d91a6830b06140eccacd001e039455481dd10f106a64e181a91551003e007818503b22b340bf86750c262aa40f481dd157a4a947038e89035e020a0f4c61325a617fc74487990fae020a0eccacd001e2aa40ec81e9163e07742ff879923722ffc42b81af1c122c440dc8063031507a6231800e83b3003c0c2800f08463824588400f9552003c58f817f15e60164790400f88d2003a0b9c8fb0f8d003e48c8af3155203d40bf8b0702e619544488adb03b207a457e915f10460c5455e8e77001d07a655489c30d8e2b320eccaf3155205fc583865511222b6c0d9c82303d105ce48c8af3155203d40bf8b070bca0164590860d11e22bf40d98abd02e62b6c32e8203001f2aa413f891902fe2c1c4e1917718a61df42b190dd0b1601e41eb8345001e2b9a0d9c17f160e2bcc0268aa9123203d459088f115fa01640d989c3031245dc77582bb21ba3d8c5668135071207620d9c60d0bca2aa4102865d025a162c0d9420595522b6c9868acc840704b42c5921483d32af45548af326122bf400985cc82cf128c12d412982ce04a20ebc071185104c62568130839b03dc40641a981de06a20bfc17f1232073456d81d7164205cc55e81dd09022b320ebc0a115fa119c58f83cd1552117c57985fd123107561a381d188d201320e6c17f030217dc0c5c18b123106fe1a3804c8367469c1408acc83532b344e1818b261a141444d8b208317270c58f8aa901de062c0ee88791599068e9588acc833303bc93d418b9386076c55e417f88ce2c7a0b9c17302fe117c579417f82fe2bf424b8467163e484c554417382e62bcc3f3871d256a312c0c2c463163d05fe0bf89c324f22aa20b9c2e30be618342f08443160e01643de84bf15fa05cc0bf89c301e24fdc3f38ea717c21c6c1e986c50b722b9a0bfc4af091a22045664173a7561d420b8c5dd139505ae2c6893482d315c477541658ab6016c7c3415b8bce3bc20accd1b04464e220a7c39f0ae9051e4c18b20813b02740c4414389ba25aa09ed0671f2a045c81d4139923a246209ac607208503f607a8bcd1d91033670182e11a2d028622f80fd0b0212a42468147026a195c09c801503ba194416d80fd119a04f438482fb1f6a0a644d480cd1fbe028430b811f026640746e980250032053c2ce8142829f4a3c0e68677164a27342288b54828f04f407e80a108ce04e432b86511f6a04d44668617274e047c0bb80b7019a0a6448381471fca0b648ef80250032258c0e68a810cee2d3c59982a116f1051e09e86570272233432893a702ee3ed414c859d01fa04d405b80cd203a050e1318244827b195c9d3865101fa2d2409a878c81fb2f9409c40a182722f9407e80a0827311944104135919a2e7c05a84a9030239cc032412b9c02020a092cc31127904664df8f10821f18743e0410d94fa29941d58a48821726044d34109808e198a076d3870a51035e06b91c50d6d036e4e989bb13da35ac81040d78d6e4564278852c81872cf454d8a89037a2ae201ac52b006902fe45890b881773c1c1b280e7035902ae07880ef174501c61428c2301560e7405689f717820204605807111f102ae0388c010102302c2ff8799092e184496d408b8bce3ac2040cc230c1e01fc62b828500e230045f884a325a501fe03882850bfe1e6403f89f704ce1b14256848d023e16040a0407f850a17fc3cc878317fe2f04611860f095a01fc0388c0101a602b459881ff09160e942c385bb0b9241e41688e6f182901fe60e807f182a38cc0408465009902060388c010bfe1e643ba885d184501fe1428071180212746118fd715a501c6142807117e2117c60a849f20d901f661182851d0d01c6038807f1fae01f40408c2a80fb01fc60e807118460a142f4807d0c2a45445988bc10bfe1e643c18d111a3501c603f8c1d096e) (q (ReplayFast.packedGroup 6 0x8c04e82c326ae25ac05885ad230605d488f80c71e7e44646278731066242447fd83c51f3e1c8c89140c788b6087a058c59d011e1f9475783570d9d027603084b908be118401185e902b613fc21685ad060615dc160912480c3117c30a846100ae413c32c80a9085a008c30a8057209e196405484611f9a460c04e801b00320a2c68085e908be02c416085ad2122447c821810d00c2042a058d18d003a006c02b8047008224cc27c8fcf21f9027630a8057209e1964054845f08c2008c2f48f2f0c5e3a940c380c7013a50d42cd8c9108ba0d04a0d409d80ae18bc752890e80c303bc3378bc2808b24042d782c113dd010e63a824880530a4c0eb402388c217a401180e30052010c2318045001a15cc36c4045889e0faa021c02901c6118c011805700c2011422f804b008e48fc02183671e7e18dc0c4842d0aee01345e582b906264822022c5e9008a038c34c802880c3038c02280230bd205e478240458c4a185c1bf838123061d04022845d0402106469540458052189491f80e306e21d0430b9183000e0a5445086e50e2a1b84100871301aa01bc157816f080a34ac378833504620f9c79c83ad246248e2014c46101c6118c011802908be01840a78045013a3cec22e86251e0a1524058409d80c2038c2318023013a23942a48f04813b01840a7804501c6118c02b80230052117c2f480b1096e16741b389e9013a08043368f78813b1674472830f057101160a780e308c600a422f80450c6e167422e8225058a0c0c82291251f46032c08b9070808b118c014845f013a115c02b80610046038c23185e9026e092402281a70c4239441b88a93209d069e9b9863c826f015c07185e9026e3c940d383350c79069e03080e3008a008c22f85e90c4239441b8808f031104de0a7806108be038c2f48d1d27a634742ea8617213a1edc2a6823d230639141fb41118f3a3cfa030c0e308c615cc014845f01c6008c02b85e9022212dc2ce8fbd026e3c1405484f91d2e069c120896d03120c7c18d8060826f038c231800d0db104460718463001a1b6401480e30046015c2f48f05067a3cfc22e863705e20442014c5e90046038c01486231e0a05e42ce8731026d05e617881ac826f008c23180e30052162c311859d1e0a117c2f482f10c560d047e681c527ae0ae409b84f71d2e0e0c5d4823e826f38ec36e813704de03fc0bc41c58dba040471d817983ce14942d68e691bd104de10784088053038c01185e902f23c140148137035b06942d584f8826f008c15c81791e0a4f5c02b85e908b20c5c31e4029804605e478280570bd200a427a84590c7a06b49eb8023026d06b60bc80231e0a13d401481e082f3038c23188e4829f0964071c0570046053c782817909e6374c07184571cf604de0f083170571038e23080e30b36118c8a740e38046053c782851d038a11840bc8dd308c6015c0d68261173a309409b80e2835b14742cd85e9097206b47a584b084c305e423182c50046053c6e9859b0bd2116418791c9057105e6011814f1ba617a46a041758916042c88f414f8012185c23191850402044c18a82c4822313e41f5801b0abd02c61818272811b15dc6304023850e015c011845f011a02c40258045130a18ac107862f047e194418c8d5a81630234011845f01620404411818881630234231846108be208c04e408d850e008c05880570b3a02341b38047276902c6230802300ae02c402281111f9a2542088c02301620114025845b08be10b423185d920d638ec7c991650512175c2f493fb0312079c9f78ca50b5a35ec192821f1cd2265a058c02308be118c2ec906b1c763e4c8b2801d04fa015c058845d01ca011c0808ce303ce14942d68e69234e3052058c42d0c6e12e402681891f96243c19280978aee2f2a011c45f029e09dc0118463029e044414380b10c6e11842eb805701524c149ab859b0b160a240ba916526aa16cc0bc800d0ada4454892912b225216b45f7864525a635c404b8bca82f30a1c1448a5482eb0a24143864d14aa16c2088c14f0bae008c0888188829f175c02b802301520a1c0a7817502223f2c0e58d2e82eb02c41438289005618dc0ba81031ea105d6058828702fa05e4144802b06fa02da0a7c59b01620a24143802b19e6118c52a814e8163008c2eb80570162117c0ba859b163a3a9425841758bae015c01180a908be4b3c231884108c215dc40e8319064a09820abc637039627a2011c45f0c56015c011936d09620cac96740238c5a18ac2eb80570bd2008c3da8157076a3f2c48741578bae18b431585e900461ed40ab939d0c560a1c02b820f1939055e2f4862d0c56175c01187b500ae055c9e9824480470a1c01182910c560a2402b818905360a7c0ab826302ea0adc52a91c8853f18b47a842639ab6098a14dc62d050e062431585d700ae17a49da8b0f0e623d42148c32904ef118c162427385ca16b421690bd1f6243840f5800e84df4b3c015426983722e22133c5e71012304a040d2d30b8a0202131cfcb0489098604a807700ea01cc2d488772241097e30f91a70df20a041498acf036e2d3a105c20b1829097697492131cc10006411800084b707742ff400188d20b141cf800084ab0a340eb4081851a0202129cdab276e034c95f425183362582127c1ed280d092e3e4895a8487041c73885351fa200248a842378686) (ReplayFast.packedGroup 6 0x305408680a1182a03bc3ee40a780da01ac03480b5014230540538d9e816b026c0358069117202d438586c9028a214a05ac09b026d01b604d88e900d601b433486c324d21a9416782db22be214a058c4710016038403580b10fd220e4352870b0d9206643e8409b81c2026c44740a78da21a92052c5df11fd026e035806d0136028c33486c324d2382c43e40a380161fd204dc8e900160384035806901361fa4446886d10721a9438586c9028a11b4444409b91d2026c2338cd4813701ac0368e0b0e161b2442688e9001601ac03487f5119e051423688b4801723a40708467001500b607a8d9e8017026c005806b014600b440d944f102d028e005881f10da01ac03680a2805b026c016887c814720e483f81b7100500b6170806b00da0b3c5ff871b272e00b204dc09b001620d4442806b00da214c9af88148137026c00591df1f52195430a85e508c60164346815c8137026c06392d90caa17948af817705fa053469d409b801601ac037806d0136477c844409b8016026c32a86150bca054c0aa80c70c79026e037806900da477c7f6400b80de01a40368129024e04447f6898d0016457c89c9384801702d40948111131a01a4037806d1fda002c7ff93750dad002e037811100d204a404d90070242049c7e990051cb6002c05380a3014a01ac32284631126221446388ab11720b7421c81150f7e10f204dc0b5025204444c6806f00d227d47ff806f00d23f4c2db809b014e01bc03485310a9604147f44121825201bc0348111113a4d540988ffe816b049c0948111131a01bc034806d1fda02d40904111824e04448c28ca10fe5044609390f12522053c18081112522049c094806b00de01a47f08fe31fba19142318148829f43a4093c46300b2049c47180d300de01b446c41318262223a093c2d70bca118c02c81270caa1a3469d4131826223b20a4c885118e22e4320875d0e1a04de3528852824f049c467413185c221f2094c08f0251049e09381d0825301ac03688cf114e127c471887d0b1e1af44264127914e106c24f806b00de01a4036888f11da238c43e858f1c160f6439e870a822343a409040e181c2042e23388e881e319043a9814481c3042c07088e9022203c423188b481e31254346806b00de01b4320909b1b5e1d641a28785024e24f407887e305aa04a441e84bb1c56308c30a8e1310a6211c2c48f3311bd04a6037806b21360d1c234883a824f01bc03586410eba1c343ab874b257a1a943e6411190861f6423188ad01ea21d4086cde10d49042e07088d3117a118c60a8d9f0fba03d46d740e191d20384035806d119e1fd443e88e30942213435e85910b1e20bc48588a681c30b5432e85e51a76031e0cb868c8163222c44980a11119027627d80730422025e2fb803080e717dc17681dd2872075a022d1a703ad0046230802300ae12e40088463008a3cfc0b1808f00e60b0c10080c706720442039c0110972015c0228163011e118479f845f08c604ec03080230bd201cc04b859b085a080418e809d0b5a087c889895d1299027604182310a460a147d190450b524254093907080e7118c039409789720114230801100ae058c0478f510221011622d8461013a118c03080230bd202c417f91cd24c601140e7859b012d02c622d845f08c2118c01180b1008a16742cd842d012f191c1608096808b027400884b902fa116c22f805708c2197c07f8463004617a4070842d008a0434782810b05160c7c48d8c5c821b3dc42778836808b118422f84b908b600440be80e1085a015c32f80ff08c6008c2698575008a255432382c11795011601184d308c2117c04e84b908b605f407080ff08c6018401185e9021a353c79582e50089043604e80ff08c6015c008865f08c2008c2f4891b0a4e00ac1458e510ae9042e01180570bd23c14145819f1af1038604786a31d5d02c622d845f08c2004404e846300c2008c2f482c3002a250c8878f99009a0e2488980cf18f210346a78e9326a50276231801100c21184011845f08b6027416180151286122204ec17d0e060a5c30b813b23061c5437283c726a604a463c86c10e22132c1d7401182920042039c0230581004679f833908c2027479f8463004601cc2f480b1021604341b880111336147407082c10402176a008c14b00210436011809d0162042c79f846300c2015c00d89850c564a840d5410b9e7e12e4231845f08c2008c2f4810b06e208f42bb8303247e077c139410b858208042cd87b48163027425c846308c217a42ce80d3016223943da40b18e0e023c069859d00ae3534549409d813a008c00a84b908c60b0c22f806100ae0bfc4a18f19018e02c42ce808f1212481c3f940c788c6117c0308661163902c6011806105fe12e423182c31e7e117c09d846100ae08441b88111247e24247fa8a131c0a41a44eb8f98813b0ce479f406188c60182046cde303a631fa030c0230c2a015c03080150cb202a404e85e9011a166c76b8f2f126102360118061002a185402b8659015202740f385e90342072c23082cd00c2185402b8023002a1964054809d03ce117c02582c1011902760118061002a196430a8057163a02a4230842308be0a142ff87a10eda151c00a817d013a232c9b788a2813b005432c8e7d284d018630a85e900c202742e68707161e0684098409d80c212e409d845f08c2))))) (q (q (q (ReplayFast.packedGroup 6 0x33c048ce0902120242067d311050a036c14285f70bfe1e648dc80cf25a6316c0eb8203036e05e2067c285039e4b4a048c5991d3a04ac25b895906ca0242054cb771392277200cc6112805005e00b845f003100863fb8e071405006600b929d00264c4414280191f6a060408792d28033005c00c8037278630cc00b4019a8be005e4118013001a020c0d7929d26220a142ff879900e246e42ee828d04fe2d8a006c00d0cb2005c4118037079e05f42fb8c71277606aa00bc6590ca200344118017050a3a3417680130bfe1e64010805900320f6c7c989eb00e10086008800c803330ec5de8cc9197a255c2f785fc802f0604006c00d08ca04ca006c2230032185432c82d30152005c2e882ed02ce17dc0068a7300e227246d240198026005c2e882ed1b8a185432c822305a6042c0b385f7001a079c0d78018802f059c00b81e7089e2d6a00bc1670bee003411182d3282e19642ce8021064a3c8c75e8e45002e18bc73e93ce8043088c2ce82d30962008420780cf284d0086411822302ce185420a8e1f16b6455c25e86331a9d005e1698021002e055c4be422380e2059c41182cd0dce271c41182ed02ce492c13f8c6d13624efc01a41c585da17dc03889d114e6076c4ce41678266517c0b38133006e3a6a0b3c1331f6a059c16982fb030602dc010801702ae207411a8ed282cf0b4c00986590c2a0bb40b3810b821627920b3c2ed00263714142816710c63aec67741679d3604ce009882305da243403882850bfe1e648dc801305da37142fb918725a6278c2c58f93251e17a468c401980324b4a032cc3b0f96287200cc72d1c0e0892009c0130446208c17681c501420064032811f27de04cc02c82850ce5019600c80130446208c17681c50142196432890fd05b6059c257822710b20192113c4130915059e14281e71ae6059c0d7924b044b2a3464242238cb212b475682228033004c41182ed038a19644248019095a088e433848d0ca24eec1388e4f07b6407200cc82305da07145d385ef115e028460a8bed093e1f3c9324013838a208c17688af0142177432c8615003204cc08f801316ca167c69180590ca2187c16d870d02ce35545d34167915e177430f870d050a33bc9ef8c3a8027004c00c4133895e1232032c17d277500660e2816721fa12b432c865105f201941db85b1095a0be424688111c4604cc00c80a10bee18541bd827b288a3cf210bcb2910ae3e2a101c591152a4aea0e7c5f703ae381c35641c5839e07142f380a10bee196423782031fe618dc80842038cb213bc76f41cb84fa09520e2c1c501063a746ce41c5839607145ce41cb8396073e26285cc8397490c255815b0cc502d62558535016a3a0c9f741c586ca3f32049cc65041e006c0498042835b016409340898112218409541a78c2234ca093c1bd024d065e8d385cb1a71061e30a92aa82f3276c4e48b7482ef1644670408b89660024045417584b61e640ee85dd0ede4e0466841678392079a0b2c857052603d44ad4155a4862d5a005c00b1a15054e005869e829f002c333414d9b122dac0ff8cb882930d340dd8593044e17242e5851121ea059a0a2c91b041d04de4a4862b2815049e2ca8c46821b119c6eb8991181619546df810d028a341a086c991024e371c57e8c0b029231dc13f813708c6365c6668dd7181604343e1930714c60d1c2628d6c8293375c4118d071bae302c32a899108ce36fc0a2c891263104de98c84430261049e23181270263119c02c4127824e119c6df4127821a049c2b0800e824f375c60584631b2e04341a584fb024e14243c78b81042e22745318203001d049e1a585c10c321262088c9af1a0d04366eb810d03a23752086c10d02220132090d2051b2d044660581110242302c32c8615098a371c4c88afd013a4ce49098b811d52365a088cccd08ca0b946b68dbf093e302c0d78e550f91043630a811118163334026810d1f7e195c09881371b8e049c6054137810606bc41441319ada085c2cb8b8108d6062c094cd97240a298a086cccd181604a40868216825335b46df849f0f9206bc0418dc7024f4a0c0c741118222302c6e38ccd1a0e031c21181dd00c2365c902823314c50446086804c818f371c06381108243298c90284611b2d04466058b812872371a086c001002902be057886a821702a4528406380c61c64519410583a60a54515816481e3020c9728a5d0255038607a85c6818f077421140b5a38a14d411140b180b21f22053c5551c59028e072806280f72fcc4fc807b166501be18a8188801701bc005809b850a17fa037c87d0f322ffc3528071001501b608385e9283501ae0db800e80d30994007400b91d2118c036800b00d601bc034809b10861f8c41f84390659026e08588e90136195403680e10146029c45687d511fa21c2053c0a7117a222c44887d8814f01ac037806901e1028e085806d001601ac03787ef0fd619043ae86cb0889026e04d810b119d026e051806d11d201ac03780690136231c196843908c622e204dc06b00de19a4361919b090a230c036c09b00da214c03688e90016038405087e31072305433486c90e3e1ebc8af406d813623b403680a119aa23a423188e90caa01b4070886d10e222443e6406d8016026c058806d0ff21f8c3528bff11d2195429e406d813623a403680a7016a11b446a40b58142) (ReplayFast.packedGroup 6 0x3d4526406580ca029c6ea813f1b8d029e0328dd5181631dc531828502ae0482032c46700c9027e0dd821c80cb118c02c8991181611a4026800f14c6046c93686af237203843e38c66809f01944ad404b852a0052013c5e50246012c053804f016e0344013809f1c6e38747148e21049a03142f381c9042214c42f288b705820c1414a889924fe1bac136409f8bce17940fd81ef013e3b9a013c0270bce013c05385e51daa02cc789809f86f615da025c04f016e009c084819d0472012c05c809f1e1a389476a8f0301660e24789839f0099027e05c85e7009e179404f81fb03de3b9c1cf8576813f02dc0848b930172067411c804b0bce072410880a7009e179471b8e1d1c1e38bc059809f07aa38f434a85770e860e147e185411c8104262f2804f0246034606881091c3207bc75c410983ea2ec2068c0271c4a3afc0f58ed4814f013c01385e70bca15bc2a88e3d1e263b9c0f78122809f009c2f386350bca18c4027856f0aa23a7c71e8f1301a2029c766824103ea2a5a053c0270bce18d4318819b014d03462f382110392009c7898ecd04263be2064c1d7001e01d60dc8566809f032403a80b70bce15142a58e3d1e8e3d34027800f03ea3c8c766894501a209443aa8f371cca3cc474c83d502da054a064c075004e15147894075816e009c31985e70c6a18c40648f0d0212066c068825103923c0c1fd8e5300ea3272084c027019238942f28ebf03f2048a068c04b0781032606481fb0171032605b8e37004e18cc2f386350c62003c0fb8e1903360f0412881c900960fec7078c9d1c5e01d6a0483d503ba01d205cc5e5024502de1cd85e50bd2137423740b3804e07cc0f88e24814f32740e440758bca3632013c0271942174c19283190565009e013837b0bce17942bb8303094d00be0f58002804f179c2f2856f0bce17942a88075004e3c8c18986290ca200ba03ac5e70bca15441628f22805f17942d789011e99009e2f480210bce0a142d78f4d1aca009c1158ecd005e01d4211825b0f321dd43c18683014e308c0dd8664814f13940fe86330c62168c2c68587105a30ac6c783a5068a06f41fc822d173101d66f785a31be900be2f38ded050a08ac76681fd0bd200842d78f4d1aca18cc318842304b61e643ba878302c220b4a25864b068a360c1d28c1b07f1009e2f48021050a16bc7a68d651c1a01d477c80271bee179c6f685e90042359414285e50846096c3cc87752896360c053802f03ad029e2bc82850afa108c12d87990eea14340d7882d068a1e0c83a8b8e805f081c53b4027850a3be42f480210bce179401385a30af237d4615842304b61e643ba80a70245009e1428ef91c1a179c6118def0846096c3cc8475040e00bc0138d8710ce02ca013c0b7004e0324732402f8bce37bc1428e0d1846108c12d8799040e29ec09780b2804f095c05b80b901a238f421d8f47005e3b344a28403004d02ce2f38def1b9e125c2f4802118460a1470685e70846096c3cc820702ea37fc8068ce100ef3f140c240758c66179c2f285e900ea01dc05980951d5a383477c8f410b623aec7a6857f11ba239c4598c2310f6230446b85ed05020422031c0e500c505760e980670c0e40b20add34b1829055e925817f0f71051622f8020827b016474041338aea02ea084c4390211045e16b8800821f06ec56540818c2617143078bbf0d3a0a3a010c021001a062404080ce813b2ddc04e8da4815f4ddc00740ad82ee2d32040c0210102021e02c85f703ae096c3cc874903ba097496985c30892453430140818042003402c8081015a186404340ad84b61e642ee8fc8810302b4010825b0f3246e40ee805901a6020c0d7810b010102b6010825b0f3246e40ee8059015a034c04181af0216045a056d3110042003402c808784b61e640ee85f70bba1dbc0eb8f93215e429407082331981008606780210cae021c16b80ad015e26a473e8d62815b12d41d44087819e096c050800d010e02b408780f381e6341a087c25b092e33fc079c0f3001d02b699d8b76810f096c3cc8021014217740438c090ede02b4594408784b61e642ee80870c2209743b74087810e04cc12d8799004217742cc85e705f6195c050861505de043c16f92c08267096c3cc91b903ba020c0d7813c821f10ac435841302ba1f92043c00d012d008600680870bee008416c898f0061008603881e7035e0284099810f0df21e8c12d80208267021c099413d842e35f2099c1e7035e0a1496541178bba1dbc6be8c08821f48bc42b8a188217315c42b82e6810f00340509311019e096c95a879903ba195c2ee861500ae021c0f381af021639ec249810e821717747c9876f0fa62fe2043c0570b3a263c08580871822358a087c3630e89042e2598373084e25f2043cfb50b3a0bec05089a90856021c1f48dcc8213125c42d40cf801a005205fc7e1022e2ee409e4093a522024c20a893a81274a448af83150a821d8200bc00f0196341487f4013839202fa006c0130c2a196400680170316022c169859b0306208c6198e8d0125005e76b8319001a004c0ad82d30b36005c041869704920fb40a24017801a004c0e1815b002e057c1079434802f3b5c009800d03860b4c2cd82f9041e09148bb8298802700340098017098a4c44067945f0122016414280db8bee4b4c12e81d6819f004c0068017098a)) (q (ReplayFast.packedGroup 6 0x6bc031418ba3be3bb20c3c4e31a61061607b89f28087023c02b859d008609242418fd1178d060e0118da482431674259812080a7014c45f40a390ae4ac40d780a2814302840024027804e061a0bfc027048505ee0138f6c825b009c0964179804e32ca0bbc0271e5d05a60138e5082cf009c75b4163804e50620b0c02709fd057e01385aa8183009c0604157804e4dc20a9c02722a105460139368827f009c7ae413d804e4e4a097c02726b104a6013918c8247009c7ac4121804e217a08dc0270349044601388e0821b009c74b4105804e0682079c0270c7903be01385da81b725cc90a80c2817347b44c340b3809a149c5e584f109de1ada054c05b0bee02740d7846f0bee075c7fb8e07230231bc07a894a813f009c76e81c70aea067c99b409d80b60a1406781af0bee075c9a485f90f3246e442b8c3f0bee075c1428157009d016e027808300b60274095895f01ce218204ec04f0106016c069828514120164067916501b50216974876e80b7013c041805b1d3a23cc4af4077819e32342fc879f0efe17dc0eb89c914f629dc54184e90b4614e202dc0771a6e013c04180770bee16648a78345050a016c2ff87990e92021402c8455019e183c2ff879917fe17dc09e81d713922a0c4b290e2810b020c14285ff0f3246e400a85f70116003c0eb92a7015101de0078c6f009e0a1406785f70106016c30785ef0bf21e645ff91b9002a075c6da92a716ee022c09e89651981016e8198c2280ab12b4002404f8846012e643804b010a015402782ed001a016c644899f10e6369a02dc2ed001a027c3cc91b900ee18342f5805b19b249940c0805880b717ac04e80050bfa016a04ec2ed001a027c3cc91b900ee04ec3cb86fb227e2ffc238809d09a202cc635827f017232f2059c0f5016501de43480770f8e2b44872409d801a0bb404f879900b2038404e404f88be17dc4e882ed010a01540278005001a027c3d0876d0f3203bc70a8df481df46e48e98bff1bbe2e0c66a94310f2638e410c847313d5013e1768085001a027c3cc91b9009e4ac478b8c3a809f0034176809f009e1e6204fcc4b123d013e042805505da039400684ab23722ffc02782d5050a17fc3cb809f171a33746f89441023e08840b1409f85da336c2fb84fd13a1013e04f804f0f2e312a027c04f128e13f404f40c59b4a4f8453940b38bee3c5c4e8405580aa071204fcc8914ea076c4cf405580aa17dc008846e80ab060404282ed001a0a1402a8c8914ea09fc2f78437157d0156013828505a6021404f80b30b3a32cc00280c503621ee43cc80ef17fe01544ad40c5804e021404f82d301661674659800509360bb400688d1216236da059c2ed001a234414281e7035e492c6428e27151a05c204fc28505da282c538827f03621e643cb913f0922009c5ff85eb05a617742ce8cb3143a0014380878905d250c42be847a810b0bb460e407797f61f1c635405b85da3692002c0b301e600141e18077021a01342318085083610b402d84fb069235bc1b6934e80b7302c002810d009a03141a3809f01e601dc23180591322016c5c040c5a63201da04fc07708c600141e1810d0222371c2cd817b00be078c007810d000a0f0c03b811108c6017c4c8804d18ee372c033860702090216079807708c601644c88005021a04440268c73182a367c13f80f5068e47f202dc11101ea4c1c814827f140d001601380770cba016c16a80c51ada12ec04f824701a616642ea82010c0e149c5ee82430a6a342404280051935027e02d810d009a26446e38c0b030a027c6cb411180ee118c02d80770166081416a865d0222091c0c08d6d1b7e302c08d86f7199a365c95880f51321046e397810d00ee02cc775854f009a003c6cb839313210446088853100ee04340b480b2822301dc0598eeb0a9e04446e78dc7181633343fd800e822301dc2b28dca816702cc683410d88d201da059c0b3181503162318076816702cc00780c503764b44666410984fe0b8c37940f388ce01da068d379001d031e17081b2818b043403b40b380ee119c6e3807703a2016c0598b8101a635b472a805b016601dc5c080d31b7e35b4086860d0bc64bf2059c0b31bae08441828111001e06dc1758ccc816701dc31f810c80ef373c0598dd500b603140698077002a096c3cc85dd0c1e35b42c7876f00222e1a062cdd500ee005412d8d070f461c84088830c816702cc6ea84231b8d02ce0628dc700b6031c6ea825b0f3246e40698083035e02cc60540c79702375412d807701e503160628077031e06ec60540c59816375412d8799237202ce42b8ccc80ef02cc6ea800d1bae016c6058077199902ce6e380c51baa00346eb828503621e648dc80b3181503166ea805b01a6020c0d7800d1bae302c3ed8ccc814b164c3068b01042a029205cc5f305d21e243c9864906aa0a9a031c0630381029e2ca8150812f0d2c026406589f6025a02dc05b1a0e302c5318ccd00ca37549028d97014e06bc0f380b7018e371c011813e816f0a14a1d8e08814f0a0442b86f30df20b743d1825b18ed01966058ccd00b6341c531810d05c214144c8405b9816029c02d8dd500ca096c3cc91b901672e0409193771999029e05980650046029a059c05b00e23752053c05b0252375202dc99100ca0aec2348463020e302c053804d001e016c7b140a781de) (q (ReplayFast.packedGroup 6 0x36d2018c03d004e00c400685f70032034c1428a8303ae27246da403d8032003401e8027010606bc2fb81d704b61e648dc885719d100f623280a880434db44aa813e8033008404e828503621e648dc860d004e003c2fb85dd00324e0405681d726ee0204879808501ee277200cc09d00420a140d887992372009c007803d0032001402784a500e2022c8ea847716ed022e0db9377052611dc66040198c3a0a140d887992372177424b8019016e01c201ec61d050a1834013808315ca02d401e4021804e00840458083035e166c1698179013a0a140d8879923721834085803d810606bc038901902e1008604e8071007a18740629041002a0a140d8879917fe46e49e4828114f6008451640c5804e01c414281b10f461c843cc91b9018a117c660403d804e01c404e828503621e8c3908799237200f4062803119810316040937b19fd02de510808114ad00f62f5860d050a17ec00a81b10f322ffc2ee942314f628b451090f3274600f487b84470afa0b2204ec09d08ca01340138083035e0a1403892f103621e648dc85eb0c1a042c65b844d0bf633040258780813b1194013813b01a601c4027800508be282404e828503621e643a491b9004e003c2fb92f126ee06bc5bb92f90369027605681a1198101fe230809c809f009c30b828503621e648dc800f0b32013c00a816700fe27749538a0c80cb276c6119377143d013e23284a9004e17dc027870f036a0da403285171d5a04f2032c0270b323c3c410404f8bee009c0d78617050a06c43cc91b91042072c6e9404b804e00c4432808901cd00c623080e30139009e018802700ca29ca018c0cf018a012c018800d08c202dc02740cf80620a14062928f27010316250804b00ca117c6ee40b784b64ad403288d10bba209c3a2404b850a019402580b7018a4e040ce40c5804e01942528a72816f01946d2404ba51e00c6018804b00ca0672025c06500461184025404983623b0c3cc4031804e01942fb8a73006248140eb4031804e01940c1806500960a140d887990bee321c0eb8065237211840624027804e00c4024828500ca01c466d81b10f322ffc8dc92f1014626fa013c00f00920a140d88799237201940138c1d26ee2e22024c00d00ca37d2018c00d00ca428a013c06519b500860249360801b008401385f7001a01840184027804201840138021019e039c0d780b710ca00140a28285182a121c96540278042033c0738e09008e018401340e78bee05040f340cf816e033c01080e7011303c40418e9d10820222073c1af0042096c3cc91b908be082a05bc02100c200342fb8031016e033c12d92b5004217740738083253a219409640e7804212e430a85f701ce02ec0a0859910c247143ad8156816f033c12d92b50042177405b8005034e4a3c048929c816f008400685f710ca079c0a080308103215c0d780b7010501f65ce800480cb070c21181dd010230b403e8065196d01f63098081021e04642f5807d00ca33e4586825a80fb096c3cc834d08ea01f208cc065004207740408119185a362a08cc0650042077412d87990eea020427d8f930c2646e42ee882d28961dbc22592b117e9043e03284fb1f26096c3cc91b90eea043c08c81af10ae082208cc25b0f32079c0c08c2300b227aa087c25b0f321dd40ee8065023102060328d5f00ca3a54010825b0f3217746d8876f18024a0c56081dd04b61e6404080211b6220146cf818119fe019474a8c012506120457b408180ca079c0d781dd0ce2096c3cc80650bba164c92981a480cb108c03280230102043c211825b0f321dd40dc804d10ba3302040c10f0846096c3cc808100ca01c40ee8775105a0d140dc804d10ba4ce40b5861723724ac40728b9d004201640908cff161a2bda087c0710102108c0ee861d2512096c3cc93390c362ffc8dc8065021e0704211825b0f3246e403881a3256203940ee8775010218740c3816a8347019421181dd04b61e648dc8bff00e2020430e9289021e008c7ab410f8146043a040c1b9009a01c4211825b0f322ffc8dc81dd00ca068c04080a30022043c65f834b1dfd020604081a300e2108c12d87992372287c29f88568103068c038842304b61e648dc80650276008c04082071b59068e211825b06221e620b5c1c30846096c3cc91b900e205ac42b81bb0e9206e402680052636008457b842304b61e645ff807102d646e40e28857037601940519311034607020e2c0710846096c3cc91b902d6215c0dd8bff00ca028c0e189ba82d7019421180230846096c3cc874903720134002931b26221e0c3ba81dd00ca008465f8cc50b1a17ac0b58dc31b6d070e0328023084507065788207138106e60328461037201c4211825b0f322ffc8dc80a30f061dd40ee895b038217ac0b581c31e1203d465f41c38846096c3cc878303ba01940dc807117fe46e40518775038217ac0b5810e838301c4211825b0f322ffc8dc80650372028c4ad846100421e0c3ba81dd198a03d432d816b19c906e6230858100e2108c12d879903523c22096c1a7000901ce096800480cb01cc03282ed04b61e648dc81b9169a215c03841b389160012039c07300c906ae9f78004830f21045ce8fbd06ce0d149b681870a1506965f3876e8343110c0108471092e05d20cfc1011e7d06760108df4831f0804089c617062a460c08940638f92) (ReplayFast.packedGroup 6 0x4400d8021004e117c00e82c3085a2f3c06780e51e3a069c024401d820203fc008801b006e118c230895508be2f4421680cf08b6011400f80410056043494d801c8083118c00d9459025205a4011c0a92571007e23182c10037118c0648023024a006c00f845f06ca0d6c1b08171019e1c4402084ef0246477c69381c7012201dc07b8079036e42a2020c0cf021615d40b5819d1f61007e00f845f003603240118041008a01ec31b859908c21174081806d01ba13bc8d9816302f2051203dc0c90046006c00f804108c2453a022c6230731010629a81c702060414312845c803f117c01180c5004e3cfc072801b003e06bc0e38105027a075c4b9849500e1007e22f8023018a118406480271e7e039407f914f036a188c043801f0a2a03bc13e8071093e011200fc01f0da9006e064836b033e1184064836b0036011c0da845f0112008c04e80e500820084307842d019e01ec08c81d6803b43ac8d983c50255006e011801b041a117c064836b003a0494704845d085a18dc09f814702f213bc296808723c221120bcc57502f206820d3c10f033503262318461024a008c06481c9060615dc00780bd1ef50696067842d1ff5068e0df922483430084067842d21f644cc1d5812a80270b04009419d817a003a0c1c183223d066e87c805a831b128c0df84548237046c3bb40b588be060423380b4830f02f47bb4183a24611f4848417982d630844d08a7711fa337a0bac13f036505c61b08c4482d705640074167823e0012026c391009905961c4804c82b3156c02641578ac201320aac387009905361c5804c828f11c42704005891a00120a2c48f000905062578004827f12ac002413d8c2e001208bc4bb022d04ce2fa91a080170144005411b89f61c5a03dc5e300f6397a044c11b08be022208dc03d094a0212044c07109420212041c349009902067ad81f3202901fe30a811b03c5019e0de88570dea1bbc3c2926905020562027c28104fe013a024c089182a01fc04080490106127c1d3404b836e019c025412d88360132006c00d1be5004e0068012825700340a6407b801a01ea092c00d13550466006825e819b0034066410f801a190a00fc00d003d042e0068df881ef003444140f1801a2712073c00d2679038e0069064819f00342d640c5801a317a05bc00d16dd02d60068906815b003413540a9801a240204ec00d257d026e0068daa81230034428408b801a345a044c00d17e5021e0068d8c810b00345404083801a2f5a040c00d178501fe0068bac80f300344094077801a20ca038c00d1bd101960068e0280b70034673404f801a3102025c00d168501260068b32807b00346d94031801a4eda014c0f521f1009e0068252804300346fe4019801a325200acb97001b003400a8031004e0064277812b035e00f48b280e304b61e648dc82850bba21941058005092a013c038938110ae02b200cc0310096001401e80270062006404481af002a17dc01084610265008612d87992372082c95a85dd0216069a00cc03d0062009c07180310032009c07380311082185c01e80270a6a47140aa40198032003400a8a6700b600f40108b6d02e9008602d80310122009a00cc021001a1b7401e825b0f3246e40188015004e0a142fb80e7035e082c024801908ee00a2010c005007a096c3cb913f002a0034007805b0042096c3cc91b9256a17740328591034e082c0db8c1480b700f401880e3004d00f603f80318bee075c0138015007a00c403b859b00b606bc02c82851afa492c5938c6f01a634da02dc57b00b501de01e8031002a01dc1bd805b184606bc02c8285039e35f203bc60f007a005402c828500ee4e040d8879917fe16445a68965257501de01e801500b200341429349258617ea018c01500b20034142916500f200c458b92d2806300c401e8077004d01e6018800d007a0054013800f010201de069807700f1020614282bf0f3e1e5c3bf86fb01062e440408b41136e2e62041d165191a0164142808319c217ec961867b191d020e02c80828063003400a8031004d020e2c892d281032d4429d8b3480630a1415f879922ca177402c91b9006101de142807680f30a1400682bf0f3e1dfc2d78d65007a0034142800f0bee041c1609047112e26241bc853b015500f603c825b0f3200f403891b9198216049584079801a005401e8071050a27245418a6d002a00f4038805921ca484c0928988804b0094493403d801a00540138059007a021a027d2c30edd00f68b2825b0f3246e42ee80d30063020c0d7810b0edd00864ed89df13aa17c44ec4019810606bc0854015809e2824013803d0b3200541af818d00f2013c0188019001a003c2fb825b0f321b8c0eb80210302051a010d2c3173206dc1144015807a009c027845f001a00642cc85f700424b941b48617036a059c0d7801504b61e648dc936502ca30aa010c03d004e013c22f800d003200c4259800f0bee02a412d879923721d2404081b50e1e0d1401080051e9e2dec6029377198900867568e4d0041020612d87a30e42009c027845f001a006401892c3001e17dc76e91c50a6a071c4aa936d033604f40028181271a068416d8b7b25be33fa027c45f001a006401892c3001e1774027809b0f3246e43b785c50c1e2e5495b8c26809f0a14027879904b617e42f78ad4809f186c9618a832846)))) (q (q (ReplayFast.packedGroup 6 0x440c0804f1b6a018e01380630022016407a91fd0012025a031c28104fe310a027c00100960056027818105aa1974031800100220164013865d11a232246d29309002a2d9a02dc02701ea1834008805901c2065c3b4858b1bba135425f8048809700042348001009e080402d806505aa009c00780bd009612ec01c8e2b03923ddc0dd81b70e71019600082d50cba018e2b58201048e01860ce804b809600440c08059004e3e7c0098d9f2602357a02dc001009e012c0c082d50cba015c2b58bf703ca080412380cb002e0c648934057804e153c008818100b24294029c00f0c1a327c4ce404f885e0002026c027002200b447b8d9e80970004234818102fa322a024c0010cba01ca023c467000100e6000865d031e054a013c00108d200e40138599183a1674598893d001e011600080bd02ae37040e48f7b0c0e3dda013c00108ce11a40ad8026807300042348467182a009c49e80112696003c60080bd008e30740228049020e0ec4779813d00aa38ac01c8f628093000432e82d5048e08143b34045800211a42338c15004e4d2c32e87510d6a011416a818f048d011649e80110089011e000846908ce003c0088c0100b2055c04b80410e9a1de44168c22808b0ec408e40418002004432e84551e9e01cc2c04027800201142a78021004e0b5423480110cba011c0208157183a300412381bf17e1011e000801108ce016460a846909ae1dac395893d001e02f40264045800224f4234800f017a01140158fb0808b00043038f9f0057103401540418002004455182d50cba025c0df8aa7048e2a82015c00108d2119c86e4027800224f42348011020e010401580450002181c05e80271ed100ae000893d008211a41928011020e011405e858100563d82022c001127a119c020846900de181c01082bb0022041c0298a9b17a6412c807829d022240aa020c0010022041c234846717a6087a01ec16b184100b60168c148073000430386390c76008a01bc0390063093c040402b8002181c15d832523961f82014c00102760044083860705763da40148325239602fa014c0010c0e0c94529402780221602011c00100420c8471540218002044c21740198db21c0c0aa8710802b04f4006c58b003d00160088059000a003400480bd02d6004c6d4400d80023084234816a800b0004008854f0c1218ac2348157001a2f5460e84ef1e6603b40c48ca115ae001406986d2801b00042a7846902ae02f430486210c5600440068cff1a1e03d42778f331ec604bc542400d8002153c2348157017a1824310862b002201643b08095002636946da84ef1e6604dc00680ed18de2b5c65081511012030444f401381ea0384074400d8be609fc171810903da0a92004c4690001001605e8f90800300440eb805b007a00040428613000a1e52000c05b0c26000402c8013007a1784002861f0df21c3400480a303ad00260008009001a016c02c800503ae039c3e44009800a00f42f0801300b6000402c80d30c2600640eb40018002060404480090079004e01e80870946002600281d70042016a000c1d70002038c044800503350006002803d0116004c03280010012075c02d8063002601940eb803d001200143e481d700d60052009c1d7011618fc01e800500b6033400980870946008601481248027016c18480d10029002602c849701410016018809b03ae009c042803d000a1b1c02d4005800a009c02a805b010a00f401080cd02ce0612002c09d03ae009c042803d000a004c32c81cd00b500160328009024201c40eb8027010a00f402d93c904f21bdc02a86c9000a047c0cc812480430084092803d00b603d447b80a08043049402c803d004203d4013819a8043016c092803d01ea016400088f70052027400981888037138ca0640018042016c0eb8281002200f4043801b0002196430a800f0d0e00342cd81251dca007c0bb89310ca1006e0eb805b0c26006c268801100b200c482d80198e8a465405780148003006c02d86130062075c000803d16120492000c001003613440eb805b021e00c43098281234e039403e85e30f5249a40d58175023e4b1c9ef84131995000600d84d103ae016c08780310c260a042f1861f0e421ea4934808b23fe021c008803d034600040d4800c8003008c00a805700b6075c14080310036184c268810f23fe06bc2cd8001238e0062011c05b03ae0a04018801b0c26134408791ff014e2bfc00680010031006e02d808703ae01c40508011007a119400d81bf0dfd007e16a814101e500760df8f4e803703d4092401380aa0582008c463003a11841818463003a003400d801100c2075c00a81bd009e3dfc010401188c6004c008808903ae007400d80ad0032019413f860d0136469a009c01d08c6118400d8577002500762318461003a117c70480cf085a006c09282c1043d007623184610036007c2cc8365003a0b04059401d803a008c399846308c2006c16082011ba615d2011c01f08c6007402384610036004407f80bb0582080404f401f88c6039400d801f016e117c0628019021e48540eb401f88c60074230801b0b36004439982c10402374c2ba845b01650076230846310fe117c230801d08c6116400d842d019e007c78f90b70056374c085802300c2075c03f8099009603c40d2402b803a03ec00d80df051500765e7846308c2) (q (ReplayFast.packedGroup 6 0x5cc4a58c8702ae00a2011c0010022002c00685810036003c30380210576009c4828a0d004629cc0dd8149012e291c11780fc80470004007800d0016241405e80110b02006c16981070c0e0084013865d0b3639ec7b4815914ee012c02a88f71441006e000800b001e003415d80270022006c00e802313ba28340db8905026203f2011c001001e003415d80270ac61ffc13f81b7168100760008011001600342c0800f0576009c52b898b18de1f2c05e86f70d66047200dc00b002216040078027003a0a4c37b86b30036262c05e811c803700041a280110016003400d8581020e003c30381bf004602f40b2814d12fe41542cc8f3301ad008e008800b00361604013801d05261bdc3a78ef3037e1acc008800b0b02008c08e897e80471664011401d80020d1400d800f001a181c0138011035e06dca178b77037e2da200dc00f004e01d400d81c90022002c083801d0b0205347ad401d800200340e480110016041c30380271d9e408c05a8869035a23ba00dc001001a0724008800b020e0aec3038027003600743e2802d204602ac434823711dd00b6000800d0022002c083800f057616040ef8030803b004400581070b02407a00dc0010016003415d80270186013c6ac89b080170004233800105aa00343038021004e004432e80590016091c01c928f0036013c3e48cc0803700040058039001a181c010865d05aa091c15d8027003600744a5899d12b626944928067043626b200ec001001a181c010800b0cba3e3c01c82d5048e4a3c01382bb0022016407a80da803700040058039001a181c010865d05aa091c0078997170a377423480448017000401d802d132e002c029899c801700b40088059001e009c00586ef0dee1d3c00d892514be06dc125401b8002003415d894b0022262c3038021004e19747aa859b0282012c0208611087226841a2801b20ed002e0008027001a0aec016894b0022262c01d800f0c0e008432e92a7124a3d542cd814100962684005874708d20072005c5f5001e074c21c86110b36009c13f86fb005e41dc09982a901d603e427584ed02da002a016c0010022003415d8027005a1d4437c804918de03d49588c3e809300b43a886f9002201240268d9e809300040078027005a1d4437c92a70076003415d8011009201345bb859b0096079402d404da212009a024c001001e00ec008804908d210b405e81bf025a0db47d54049801e009c01687510df2004406c8da4805b000401d8011009200b40268da51b3e014e2348001001e00343038011085a020c0ab812d06da44c2026c001009a009a024c001001a0aec0138011009a31ba016c00100760044007800d0c0e008415d80270cba01247aa859b0282012c0f28469005a4af402981d31b5100b60088d9f005a3bca02dcda903a611a4029c00f085a02f40968f848093000401d8011004e014c024804d16ed014e000802700223304026c0f508d20632024c00f004e06dc01d8597002202c201dc0010022016416a800f001a181c01082bb004e19746af8c6312fe03d402680531de63b240a080490b1611a454f8d811cf600ec5b440538002009c00682bb18c625fc0088d5f01ea41ea011c0550045013e01380110171008e000800d0c0e008a026c61b0b8a170c77480268067000400686070cba24e4019404b8002004402f805d000100be000800d0c0e009c88591e320ed0036000865d0c1211a4026800d0022041c007802f009e04d2017c001001a0044083804b1ec639e432e860902ca40fc141901b02f600ba025c00100a62fdc02584671bb9012e000804b002200342c08107001e2fdc2b480270376025c80d87a5207d012e0008011001a1604083800f0ad2012a029c001001e10bc2a78bf70ad20034008804d020e014c025c04b1315014e00884d100b2009c029899d00af02f40094053812e07a2027c4dd001a2f4a026c011001a1602025c0bd1ec5003600080930019007e01691fc802b318c0a48c86801b00440c080590096007c026800d1982007c0258015009a0004008818100b200343068eeb0a9e009c0278d5f00a636940ca800e80a700044948060809f0004775854f0022060402c82d5004e197401c8dad16ee049c0ff804f1b490136000804b003e183400a8eeb0a9e00440c0805905aa009c32e895b009a00e44d28925024e07fc4ce804f8316091a026c0010a9e004402c8027009a15ac6898052809b25fc008898b00b2009c2f180cb037e45f426b858b0ed21d24020401f935a33a40c0801100b236d400080270502184c2f1865d01ea004c77292b1000e007c8ca93ca80970004008818100b20b54013865d1b3e3354140804b133203d400991fd000e11a469f8097048e377a025c181132e000401380111b3e01642f1865d01ea004c02692b1000e007c8ca858b0fd90036000860d004e197407a801311e2065c003800c802b012c2d08015009e00440c08059004e015c4bf8cb71abe318c07085f305d21eea02bc001004e114c008818100b210bc02b8d9f132e00b40ea91fc80af00042a7804b0b42005430680110302016401380630ad6015c007819500b63692031c0270bc60044096917d09ae162c3b480490e92154c00e85f318dd013e000804b02fa0b5432e8039250a201a00ac0111b6a00544d6818100c5005600080151359012e02589ad0096) (ReplayFast.packedGroup 5 0x3e840b781150d4e495c4ca8e1f1f3a04ec00b83af047625ec0a58f52804b004419c83bf04ce48aa005c01b000600440128e708007001c0048f770402002c8ab801b052a008c1c1832f1f363dac7d08f63007e01440b780d5022a1a9c0a781910326000c74f8f8c800f001c00480310016455a018c00f0062002405e80170196059401b4031800e002400d8941006100de0048e1f0022003425d88eb0366162c2d792251aca4472005c01b0016013a018c037009d009e01d879a803700240078047006201ac00d8053004e265a00dc05f00ca005c0238031182a00540378043019631fc6ee827f0022006a037c1c9006a28440c3403180d600540238009001e004421f807300de00c40698001005e227a037c07100aa01ba039c059085a005c09680cb02b6015c6af406f805e072401a806f030d000600080d320a64a1a038c7fd0391009e013800480d70024023806b085a005c03881e5000501ae007801503ca12ec100806b02a6023c069859d004e22a4227945a80d700bc44f8e050ae201ac8e28523276101c6038800f1b06074c6314071825a02340074035839200d403190ac80df3704134406d855a057a035c5990ae1019e21481e0800304dc000400b80161bf2032c00b0285018e005813880c3002c9cc405f8016328202ec00b1cb9016e00585b480ab002c220405392920002027c6790001013600593568097002c9674049a5220002022d15f000101063b08000807719540004039801633fa01bc00b060100ce005896680631594000402f801609d2016c00b057900a63038000804f180400040218c0a000200fc77109ad00760058bd4802f0004234800b0002402c000800b003e00b401480210aca011c00e8ca11d5e246c0f080168043000401680290c0244640088f1f003e046c01384bb1c3e00841f94029a23200a4892402d80163e7c007802d224a07ec65090fe805b000400580111e3e180401682d702a60db44d1851f07de3284124402182960082016c01f003900a60a68f9e804f000400f8565003a054c08d40238706004489640218306051200fc009033a3e7a00ec00b02722442002c00b017a00147d1401b9b3e025c6cf8059003e305200ac00b008e0622006c18900170004234801d0002006c169800b001a181c0108027002219742c080151cf6008c0198a3500a9008e000800d002a181c00d859b004600440058581020e003c15d80270096079401b81af0ffe06fc6318d8302d6057200ac023004e00a400a827f0ac606fc04b8d80802b0004008800b001a160400782bb002a009a014c001004e008c008800b001a160400d800f0c0e008415d8cad00aa))) (q (ReplayFast.packedGroup 4 0x45c4ad4005808e0044004860d000a001c07a85e300b20034974800a801b00440038581000a03d401c80590012183416b800d1b4a166c0698cc10a86031a006c011001e00e40dd92d1198100260088005000e03d40018db4800b011c0078009017a000c615800d00b6308401e80051f65001e0038003001e30ac00e8bc1001202f4358937a800f002400b8047001e004402c80bd0026047400f80150d5e1acc98091b90e3e001c6af8293035e015200bc011008e003c6cf80590012015a002c001001e00240ac80110b4614c46d684d9134a03d405e8005035e0a4c00b8f690dee05fc3a7818d1b0d001600789a5017a36b407a81590a6200140338f68800b1f7c7b4805d0045000e0028002800300a4000401780420002006c001005200ac006400b8072002c94f400d8002011c016800500c20134004800d00da0ae42d98518801b000400c91f32865002e01c806916ed001e01c8b7700d20c32002c001001200ec30a834101de0aac0224003805a00060048001007639f4001804906fe16c2001c0010082009c2a080488003011c006800900c2000c00d82b700ca017c00b8005019600040218006800b000c004806100360adc2a28005001d001e0178034800700340048065000e006c00480030402002c02580251f360a547b18f6b01aa) (q (ReplayFast.packedGroup 2 0x44003859b000a000c4d6860d00b224f400589a5001a034c16b9107018e256a006c011000a000c4d6800b127a1604986895a8017001401940078022000c002893d135a262c4ce81d9000e25fc6a284a30149001e002899d127a000c4d681d90066001c031800985d6256a003c005127a000c00a89ad0066) (ReplayFast.packedGroup 0 0x1008e002c0018005127a26b40038925001e018c0db8008800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35667 : (runProg 6 (evenMask 217) (s35667,get4 s35667 0) p35667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2224 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35667 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4136 u84 84) u93 93),Z7010,(R u1 Z4 1)⟩,⟨Z1044,Z4954,Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3114 108),(R Z5871 u117 117),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z270,(R Z4415 u93 93),Z7314,Z270⟩,⟨(R u57 Z1242 57),(R (R Z5054 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,Z5493,Z2316,Z2316⟩,⟨Z3352,Z6152,Z3352,Z3352⟩⟩,⟨⟨Z484,(R Z4746 u76 76),(R Z7695 u28 28),Z484⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5171 u84 84),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2566,Z5615,Z2566,Z2566⟩,⟨Z3579,Z6500,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z800 80),(R Z4857 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5289 u56 56) u120 120),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2740,(R (R Z5740 u56 56) u120 120),Z2740,Z2740⟩,⟨Z3801,(R (R Z6808 u28 28) u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,Z7089,(R u65 Z29 65)⟩,⟨Z1092,(R (R (R Z4976 u56 56) u93 93) u120 120),Z1092,Z1092⟩,⟨(R Z2054 u56 56),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3195 126),(R Z5982 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4528,Z7495,(R u7 Z306 7)⟩,⟨Z1360,(R (R Z5077 u84 84) u90 90),Z1360,Z1360⟩,⟨(R u62 Z2364 62),(R (R Z5517 u93 93) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,Z6244,Z3390,Z3390⟩⟩,⟨⟨Z606,(R Z4778 u76 76),(R Z7757 u28 28),Z606⟩,⟨(R u80 Z1644 80),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2599,Z5656,Z2599,Z2599⟩,⟨Z3619,(R (R Z6560 u28 28) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1858 108),(R Z5316 u90 90),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2825,Z5772,Z2825,Z2825⟩,⟨Z3863,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4276 u90 90),(R Z7131 u28 28),(R u65 Z66 65)⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨(R Z2105 u43 43),(R Z5429 u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3228,(R Z6026 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z340 7),(R Z4636 u117 117),(R Z7568 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5104 u84 84) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2405,(R (R (R Z5548 u56 56) u93 93) u120 120),Z2405,Z2405⟩,⟨Z3449,Z6360,Z3449,Z3449⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4798 u76 76) u90 90),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5219 u56 56) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2645 99),Z5693,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3691,Z6666,Z3691,Z3691⟩⟩,⟨⟨Z887,(R (R Z4917 u84 84) u117 117),Z887,Z887⟩,⟨(R Z1923 u117 117),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2942 57),Z5821,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z3962 u56 56) u120 120),(R Z6891 u28 28),(R (R Z3962 u56 56) u120 120),(R (R Z3962 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z164,Z4344,(R Z7225 u75 75),Z164⟩,⟨Z1183,(R Z5032 u117 117),Z1183,Z1183⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5458,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3315 u120 120),Z6084,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4700 u56 56) u120 120),Z7625,(R u65 Z430 65)⟩,⟨Z1557,(R Z5140 u84 84),Z1557,Z1557⟩,⟨(R u80 Z2500 80),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3524,Z6428,Z3524,Z3524⟩⟩,⟨⟨Z696,(R Z4830 u76 76),Z696,Z696⟩,⟨Z1752,Z5260,Z1752,Z1752⟩,⟨Z2682,Z5715,Z2682,Z2682⟩,⟨Z3753,(R Z6737 u68 68),Z3753,Z3753⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z4937 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1957,(R (R Z5359 u90 90) u117 117),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5843 u117 117),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4052 u84 84),(R Z6929 u111 111),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4160 u84 84),(R Z7039 u75 75),(R u1 Z10 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4959,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1997 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u123 123),Z5930,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z290,Z4431,Z7337,Z290⟩,⟨(R u121 Z1277 121),(R Z5058 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2321,Z5498,Z2321,Z2321⟩,⟨Z3359,(R Z6184 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4750 u76 76),(R Z7720 u111 111),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5176 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z5630,Z2579,Z2579⟩,⟨Z3594,Z6511,Z3594,Z3594⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4864 u76 76) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1831,(R (R Z5300 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2745,(R Z5748 u117 117),Z2745,Z2745⟩,⟨Z3824,(R Z6817 u68 68),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4228,Z7101,(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),Z4981,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2069,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2069,Z2069⟩,⟨(R u126 Z3200 126),(R (R Z5990 u28 28) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4544 u56 56) u120 120),Z7507,(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),(R Z5524 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z6256 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z621,(R (R (R Z4785 u76 76) u90 90) u93 93),(R (R Z7766 u28 28) u111 111),Z621⟩,⟨(R u80 Z1651 80),(R Z5197 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2608,Z5665,Z2608,Z2608⟩,⟨Z3641,Z6578,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4900 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R (R Z5323 u90 90) u117 117),Z1876,Z1876⟩,⟨(R Z2849 u56 56),(R (R Z5780 u56 56) u120 120),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3873,(R Z6857 u68 68),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4292 u90 90),Z7139,(R u65 Z70 65)⟩,⟨Z1128,Z5010,Z1128,Z1128⟩,⟨Z2145,Z5433,Z2145,Z2145⟩,⟨(R Z3233 u64 64),(R Z6036 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4648,Z7586,(R u71 Z363 71)⟩,⟨Z1464,(R (R Z5109 u84 84) u93 93),Z1464,Z1464⟩,⟨(R Z2423 u43 43),(R Z5560 u93 93),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3456,Z6384,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4809 u76 76) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1724,(R Z5229 u93 93),Z1724,Z1724⟩,⟨(R u99 Z2655 99),(R (R Z5699 u56 56) u120 120),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3708,Z6688,Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4922,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1927,(R Z5341 u90 90),Z1927,Z1927⟩,⟨(R u57 Z2946 57),(R Z5828 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3988 u76 76) u90 90),Z6896,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4364,(R (R Z7248 u28 28) u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,Z5036,Z1203,Z1203⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5466,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3321,Z6100,Z3321,Z3321⟩⟩,⟨⟨Z446,(R (R Z4723 u56 56) u120 120),(R Z7646 u28 28),Z446⟩,⟨Z1566,(R Z5146 u84 84),Z1566,Z1566⟩,⟨(R u57 Z2518 57),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z6448,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z4836 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R (R Z5265 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2700,Z5727,Z2700,Z2700⟩,⟨Z3759,(R Z6746 u68 68),Z3759,Z3759⟩⟩,⟨⟨Z971,(R Z4941 u90 90),Z971,Z971⟩,⟨Z1965,(R Z5365 u90 90),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5850 u56 56) u120 120),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4071,Z6965,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7058 u28 28),(R u1 Z16 1)⟩,⟨Z1076,(R Z4966 u93 93),Z1076,Z1076⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5397 u90 90),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5956 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4460 u56 56) u120 120),(R Z7357 u28 28),Z294⟩,⟨(R Z1312 u28 28),(R Z5063 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2347 u105 105) u111 111),(R Z5504 u117 117),(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3376,(R Z6200 u75 75),Z3376,Z3376⟩⟩,⟨⟨Z514,(R (R Z4755 u76 76) u84 84),(R Z7735 u28 28),Z514⟩,⟨(R u80 Z1635 80),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2585,(R (R Z5644 u56 56) u120 120),Z2585,Z2585⟩,⟨Z3609,(R Z6524 u111 111),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1840 u35 35) u44 44),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u62 Z2781 62),Z5761,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R (R Z6829 u28 28) u68 68),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4244 u56 56) u120 120),(R Z7108 u28 28),(R u1 Z37 1)⟩,⟨Z1108,Z4990,Z1108,Z1108⟩,⟨(R Z2079 u120 120),(R Z5419 u93 93),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3204 126),(R Z6000 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4564,Z7520,(R u71 Z324 71)⟩,⟨(R Z1389 u123 123),(R Z5090 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2386 126),(R Z5534 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3434,Z6276,Z3434,Z3434⟩⟩,⟨⟨Z632,(R (R Z4789 u76 76) u90 90),Z7810,Z632⟩,⟨(R u1 Z1666 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z5681,Z2613,Z2613⟩,⟨Z3661,Z6594,Z3661,Z3661⟩⟩,⟨⟨Z866,(R Z4904 u84 84),Z866,Z866⟩,⟨Z1894,(R (R Z5327 u90 90) u93 93),Z1894,Z1894⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z5785 u117 117),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3877,(R Z6876 u68 68),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4308 u90 90),Z7158,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u44 44),(R (R Z5440 u56 56) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3260 u111 111) u123 123),Z6056,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4664 u56 56) u120 120),(R Z7592 u28 28),(R u71 Z370 71)⟩,⟨(R Z1472 u30 30),(R Z5115 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R Z5565 u93 93),Z2454,Z2454⟩,⟨Z3500,Z6400,Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R Z4813 u76 76) u93 93),Z683,Z683⟩,⟨Z1735,(R Z5234 u93 93),Z1735,Z1735⟩,⟨Z2668,(R (R Z5705 u56 56) u120 120),Z2668,Z2668⟩,⟨Z3715,(R Z6713 u68 68),Z3715,Z3715⟩⟩,⟨⟨Z917,Z4927,Z917,Z917⟩,⟨Z1935,(R Z5346 u90 90),Z1935,Z1935⟩,⟨(R u121 Z2951 121),(R Z5833 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3999 u76 76),(R Z6909 u75 75),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4383 u93 93),(R (R Z7255 u28 28) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R Z5043 u117 117),Z1222,Z1222⟩,⟨Z2295,Z5472,Z2295,Z2295⟩,⟨Z3326,Z6120,Z3326,Z3326⟩⟩,⟨⟨Z453,(R Z4734 u76 76),Z7654,Z453⟩,⟨Z1577,(R (R Z5153 u84 84) u117 117),Z1577,Z1577⟩,⟨(R u121 Z2541 121),Z5598,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6470,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R Z4842 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5270,Z1761,Z1761⟩,⟨(R (R Z2715 u84 84) u120 120),Z5731,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3764,(R Z6773 u68 68),Z3764,Z3764⟩⟩,⟨⟨Z977,(R Z4946 u90 90),Z977,Z977⟩,⟨Z1971,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1971,Z1971⟩,⟨(R u57 Z3029 57),(R Z5859 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4092,Z6986,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,Z7084,(R u65 Z21 65)⟩,⟨Z1083,(R Z4971 u93 93),Z1083,Z1083⟩,⟨Z2031,(R Z5402 u90 90),Z2031,Z2031⟩,⟨(R u62 Z3181 62),(R Z5974 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z298,Z4488,Z7383,Z298⟩,⟨Z1353,(R Z5071 u84 84),Z1353,Z1353⟩,⟨(R u62 Z2356 62),Z5508,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6226 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7743 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u80 Z1640 80),(R Z5186 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2590,(R (R Z5651 u56 56) u120 120),Z2590,Z2590⟩,⟨Z3614,(R Z6536 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z830 1),(R Z4888 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1847 99),(R (R Z5311 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u126 Z2815 126),Z5766,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3859,(R (R Z6839 u28 28) u68 68),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4263 u90 90),Z7122,(R u1 Z41 1)⟩,⟨Z1118,Z5001,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z5424 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z6012 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z334,Z4587,(R Z7529 u28 28),Z334⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z5096 u84 84),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨(R u126 Z2393 126),(R Z5540 u93 93),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6350,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4794 u76 76) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5212,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2634 u35 35),Z5686,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3670,Z6628,Z3670,Z3670⟩⟩,⟨⟨Z877,(R Z4911 u84 84),Z877,Z877⟩,⟨Z1902,(R (R Z5332 u90 90) u93 93),Z1902,Z1902⟩,⟨(R u57 Z2938 57),Z5817,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,Z6887,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z160,Z4324,(R Z7182 u75 75),Z160⟩,⟨(R u7 Z1146 7),Z5019,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2175 108),(R (R Z5451 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3294 126),Z6068,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4683 u56 56) u120 120),Z7599,(R u1 Z396 1)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5121 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R (R Z5573 u93 93) u117 117),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3517,(R Z6410 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z690 80),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1744,(R Z5243 u117 117),Z1744,Z1744⟩,⟨Z2675,Z5711,Z2675,Z2675⟩,⟨Z3738,(R Z6726 u68 68),Z3738,Z3738⟩⟩,⟨⟨Z940,Z4932,Z940,Z940⟩,⟨Z1948,(R Z5351 u90 90),Z1948,Z1948⟩,⟨(R u121 Z2962 121),Z5837,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4019 u76 76),Z6920,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R Z4396 u93 93),(R Z7278 u75 75),Z247⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5050,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2304,Z5487,Z2304,Z2304⟩,⟨Z3337,(R Z6132 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z460,(R Z4738 u76 76),Z7676,Z460⟩,⟨Z1589,(R Z5165 u84 84),Z1589,Z1589⟩,⟨(R Z2556 u117 117),(R (R Z5605 u56 56) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z6486,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z787 80),(R Z4848 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 Z1797 99),Z5275,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2723,(R (R Z5735 u56 56) u120 120),Z2723,Z2723⟩,⟨Z3780,(R Z6800 u68 68),Z3780,Z3780⟩⟩,⟨⟨Z986,(R Z4950 u90 90),Z986,Z986⟩,⟨Z1975,(R Z5375 u90 90),Z1975,Z1975⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z5866 u56 56) u120 120),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨Z4119,(R Z6995 u28 28),Z4119,Z4119⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4139 u84 84),Z7022,(R u1 Z5 1)⟩,⟨Z1046,Z4955,Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z5380 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,(R (R Z5872 u56 56) u120 120),Z3115,Z3115⟩⟩,⟨⟨Z287,(R Z4416 u93 93),(R Z7322 u28 28),Z287⟩,⟨(R u57 Z1245 57),(R (R Z5055 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2318,Z5494,Z2318,Z2318⟩,⟨Z3353,Z6168,Z3353,Z3353⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4747 u76 76) u117 117),Z7699,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5172 u84 84),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2570,Z5616,Z2570,Z2570⟩,⟨Z3589,Z6502,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z804 80),(R Z4860 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5292,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2741,(R (R Z5744 u56 56) u120 120),Z2741,Z2741⟩,⟨Z3803,(R Z6812 u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4212,Z7093,(R u65 Z30 65)⟩,⟨Z1095,(R Z4977 u93 93),Z1095,Z1095⟩,⟨Z2057,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z2057,Z2057⟩,⟨(R u126 Z3197 126),(R Z5984 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4532,Z7499,(R u7 Z308 7)⟩,⟨Z1361,(R (R Z5078 u84 84) u90 90),Z1361,Z1361⟩,⟨(R u62 Z2365 62),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z6245,Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R Z4780 u76 76) u117 117),(R (R Z7760 u28 28) u111 111),Z609⟩,⟨(R u80 Z1646 80),(R Z5193 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2602,Z5657,Z2602,Z2602⟩,⟨Z3620,(R Z6562 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R Z4897 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1861 108),(R Z5317 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2836,(R Z5775 u117 117),Z2836,Z2836⟩,⟨Z3864,(R (R Z6846 u28 28) u68 68),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4283 u90 90),(R Z7132 u28 28),(R u65 Z67 65)⟩,⟨Z1125,Z5007,Z1125,Z1125⟩,⟨Z2136,(R Z5430 u93 93),Z2136,Z2136⟩,⟨Z3229,(R Z6028 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4639 u56 56) u120 120),Z7572,(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5105 u84 84) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2411,(R Z5549 u93 93),Z2411,Z2411⟩,⟨Z3451,(R Z6364 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4799 u76 76) u93 93),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1704 65),Z5220,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z5695 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3696,Z6672,Z3696,Z3696⟩⟩,⟨⟨Z897,(R (R (R Z4918 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨Z1924,(R (R Z5338 u90 90) u93 93),Z1924,Z1924⟩,⟨(R u57 Z2943 57),Z5822,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3976 u76 76),Z6892,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z165,Z4348,(R Z7232 u75 75),Z165⟩,⟨Z1184,(R (R Z5033 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z5461 u56 56) u120 120),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3317,(R Z6092 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7632,(R (R Z436 u75 75) u105 105)⟩,⟨Z1560,(R Z5141 u84 84),Z1560,Z1560⟩,⟨Z2507,(R (R Z5582 u93 93) u117 117),Z2507,Z2507⟩,⟨Z3528,Z6432,Z3528,Z3528⟩⟩,⟨⟨Z703,(R Z4832 u76 76),Z703,Z703⟩,⟨Z1754,Z5261,Z1754,Z1754⟩,⟨Z2686,Z5716,Z2686,Z2686⟩,⟨Z3754,(R (R Z6738 u28 28) u68 68),Z3754,Z3754⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4938 u90 90) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1959,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1959,Z1959⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z5844 u56 56) u120 120),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4059 u90 90),Z6931,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4164 u84 84),(R (R Z7043 u28 28) u75 75),(R u1 Z12 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4960,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3124,(R Z5942 u111 111),Z3124,Z3124⟩⟩,⟨⟨Z291,Z4439,Z7341,Z291⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5059 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2342 u105 105) u111 111),(R (R Z5500 u56 56) u120 120),(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,⟨Z3372,(R Z6188 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4751 u76 76) u84 84),Z7721,(R Z491 u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5177 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2581,Z5631,Z2581,Z2581⟩,⟨Z3595,Z6512,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1834,Z5301,Z1834,Z1834⟩,⟨Z2772,(R Z5749 u117 117),Z2772,Z2772⟩,⟨Z3825,(R Z6818 u68 68),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4239 u117 117),Z7102,(R (R u65 Z34 65) u67 67)⟩,⟨Z1103,Z4983,Z1103,Z1103⟩,⟨Z2071,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2071,Z2071⟩,⟨(R u126 Z3201 126),(R (R Z5992 u28 28) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4551,Z7510,(R u71 Z318 71)⟩,⟨Z1368,(R (R Z5086 u84 84) u90 90),Z1368,Z1368⟩,⟨(R u126 Z2380 126),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6260,Z3427,Z3427⟩⟩,⟨⟨Z623,(R (R Z4786 u76 76) u90 90),(R Z7768 u28 28),Z623⟩,⟨(R u80 Z1652 80),(R Z5198 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2610,Z5666,Z2610,Z2610⟩,⟨Z3654,Z6580,Z3654,Z3654⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1879,Z1879⟩,⟨(R Z2850 u56 56),Z5782,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3874,(R Z6858 u68 68),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4301 u56 56) u90 90) u120 120),Z7140,(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5011,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2154,Z5435,Z2154,Z2154⟩,⟨(R Z3234 u64 64),Z6040,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4652,(R Z7588 u28 28),(R u71 Z364 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2425,(R (R Z5562 u93 93) u117 117),Z2425,Z2425⟩,⟨Z3458,(R Z6392 u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1726,(R (R Z5231 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u99 Z2658 99),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3710,(R Z6708 u111 111),Z3710,Z3710⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4923 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,(R Z5342 u90 90),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3992 u76 76),(R Z6898 u111 111),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4367,(R (R Z7251 u28 28) u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5038 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2279 108),Z5467,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3322,(R Z6104 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z450,(R (R Z4724 u56 56) u120 120),(R Z7647 u28 28),Z450⟩,⟨Z1568,(R Z5149 u84 84),Z1568,Z1568⟩,⟨(R u57 Z2521 57),(R Z5586 u93 93),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,Z6452,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),(R Z4837 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5266,Z1758,Z1758⟩,⟨Z2706,(R Z5728 u117 117),Z2706,Z2706⟩,⟨Z3760,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3760,Z3760⟩⟩,⟨⟨Z973,(R Z4942 u90 90),Z973,Z973⟩,⟨Z1966,(R Z5366 u90 90),Z1966,Z1966⟩,⟨(R u57 Z3019 57),(R (R Z5851 u56 56) u120 120),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4083,(R Z6972 u28 28),Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4184 u84 84),Z7062,(R u1 Z17 1)⟩,⟨Z1077,(R Z4967 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5399 u90 90) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z5960 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z295,Z4467,(R (R Z7359 u28 28) u111 111),Z295⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5066 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2348,(R Z5505 u117 117),Z2348,Z2348⟩,⟨Z3378,(R Z6210 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4758 u76 76) u84 84),(R Z7736 u28 28),(R Z515 u43 43)⟩,⟨Z1637,(R Z5181 u84 84),Z1637,Z1637⟩,⟨Z2586,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2586,Z2586⟩,⟨Z3610,Z6526,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R Z4881 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u44 44),(R Z5308 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2789 62),Z5762,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,(R Z6833 u68 68),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,Z7112,(R u1 Z38 1)⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨(R Z2080 u120 120),(R Z5420 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3205 126),(R Z6006 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4576 u117 117),Z7521,(R u71 Z326 71)⟩,⟨(R (R Z1390 u75 75) u123 123),(R Z5091 u84 84),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R u126 Z2388 126),(R Z5535 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,(R Z6284 u111 111),Z3437,Z3437⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4791 u76 76) u90 90),Z7835,(R Z646 u93 93)⟩,⟨(R u1 Z1668 1),(R Z5206 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,(R Z5683 u117 117),Z2620,Z2620⟩,⟨Z3663,Z6596,Z3663,Z3663⟩⟩,⟨⟨Z869,(R (R Z4905 u84 84) u90 90),Z869,Z869⟩,⟨Z1895,(R (R Z5328 u90 90) u93 93),Z1895,Z1895⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R Z5786 u56 56) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,⟨Z3878,(R Z6883 u68 68),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4311 u90 90),(R Z7160 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z5441,Z2161,Z2161⟩,⟨(R (R Z3263 u111 111) u123 123),Z6058,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z387,Z4667,(R (R Z7594 u28 28) u111 111),Z387⟩,⟨(R u126 Z1541 126),(R Z5116 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5566 u93 93),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,Z6404,Z3501,Z3501⟩⟩,⟨⟨Z686,(R (R Z4816 u76 76) u93 93),Z686,Z686⟩,⟨Z1738,Z5236,Z1738,Z1738⟩,⟨Z2669,(R (R Z5706 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3733,(R (R Z6721 u28 28) u68 68),Z3733,Z3733⟩⟩,⟨⟨Z926,Z4929,Z926,Z926⟩,⟨Z1936,(R (R Z5348 u90 90) u117 117),Z1936,Z1936⟩,⟨(R u121 Z2953 121),(R Z5834 u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4008 u76 76),(R Z6911 u75 75),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4384 u93 93),(R Z7259 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5044 u56 56) u120 120),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2299,Z5481,Z2299,Z2299⟩,⟨Z3328,Z6124,Z3328,Z3328⟩⟩,⟨⟨Z454,(R (R Z4735 u76 76) u90 90),Z7661,Z454⟩,⟨Z1578,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1578,Z1578⟩,⟨(R u121 Z2542 121),Z5600,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6472,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4843 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1762,Z5271,Z1762,Z1762⟩,⟨(R Z2716 u84 84),Z5732,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3775,(R Z6793 u68 68),Z3775,Z3775⟩⟩,⟨⟨Z980,(R Z4947 u90 90),Z980,Z980⟩,⟨Z1972,(R Z5371 u90 90),Z1972,Z1972⟩,⟨(R u57 Z3031 57),(R (R Z5860 u56 56) u120 120),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4108 u117 117),Z6990,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4199 u93 93),(R Z7085 u28 28),(R u65 Z22 65)⟩,⟨Z1086,(R Z4972 u93 93),Z1086,Z1086⟩,⟨Z2041,(R (R Z5404 u90 90) u117 117),Z2041,Z2041⟩,⟨(R u62 Z3182 62),(R Z5976 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4504 u56 56) u120 120),(R Z7385 u111 111),(R u7 Z302 7)⟩,⟨Z1355,(R (R Z5073 u84 84) u90 90),Z1355,Z1355⟩,⟨(R u62 Z2358 62),(R Z5509 u93 93),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,(R Z6228 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4768 u76 76) u90 90),(R Z7746 u28 28),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1641,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1641,Z1641⟩,⟨Z2592,Z5652,Z2592,Z2592⟩,⟨Z3615,(R Z6548 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4890 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u99 Z1849 99) 108),(R (R Z5313 u90 90) u93 93),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u126 Z2816 126),Z5767,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,(R (R Z6840 u28 28) u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4267 u90 90),Z7126,(R u1 Z42 1)⟩,⟨Z1119,Z5002,Z1119,Z1119⟩,⟨(R u57 Z2091 57),(R Z5425 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),(R (R Z6020 u68 68) u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4588,Z7533,(R u7 Z335 7)⟩,⟨Z1427,(R Z5097 u84 84),Z1427,Z1427⟩,⟨(R u126 Z2394 126),(R Z5543 u93 93),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z6352,Z3445,Z3445⟩⟩,⟨⟨Z652,(R (R (R Z4795 u76 76) u90 90) u117 117),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5215,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z5687,Z2635,Z2635⟩,⟨Z3675,Z6654,Z3675,Z3675⟩⟩,⟨⟨Z879,(R Z4913 u84 84),Z879,Z879⟩,⟨Z1919,(R (R Z5333 u90 90) u93 93),Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z5818,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3882,Z6888,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z161,Z4328,(R Z7209 u75 75),Z161⟩,⟨(R u7 Z1148 7),Z5020,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2177 108),Z5453,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3302 126),Z6077,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4684 u56 56) u120 120),Z7618,(R u1 Z398 1)⟩,⟨Z1553,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u80 Z2495 80),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3519,(R Z6412 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1746,(R (R Z5244 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2676,Z5712,Z2676,Z2676⟩,⟨Z3739,(R Z6734 u68 68),Z3739,Z3739⟩⟩,⟨⟨Z943,(R Z4933 u117 117),Z943,Z943⟩,⟨Z1949,(R Z5352 u90 90),Z1949,Z1949⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),(R Z5839 u117 117),(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,⟨(R Z4020 u76 76),(R Z6922 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4408 u93 93) u117 117),(R (R Z7280 u75 75) u111 111),Z267⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2308,Z5488,Z2308,Z2308⟩,⟨Z3339,Z6136,Z3339,Z3339⟩⟩,⟨⟨Z461,(R Z4741 u76 76),Z7680,Z461⟩,⟨Z1598,(R (R Z5168 u84 84) u117 117),Z1598,Z1598⟩,⟨Z2560,Z5609,Z2560,Z2560⟩,⟨Z3572,Z6488,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z788 80),(R Z4849 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5276,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2729,Z5736,Z2729,Z2729⟩,⟨Z3782,(R Z6804 u68 68),Z3782,Z3782⟩⟩,⟨⟨Z989,(R Z4951 u90 90),Z989,Z989⟩,⟨Z1976,(R Z5376 u90 90),Z1976,Z1976⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z5867 u56 56) u120 120),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4124 u84 84),(R Z6996 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4148 u84 84),(R Z7024 u111 111),(R u1 Z6 1)⟩,⟨Z1047,Z4956,Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z5381 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3116 108),Z5890,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z288,(R Z4419 u93 93),Z7326,Z288⟩,⟨(R u57 Z1248 57),Z5056,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,(R Z5495 u117 117),Z2319,Z2319⟩,⟨Z3355,(R Z6172 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4748 u56 56) u76 76) u120 120),Z7706,(R Z488 u76 76)⟩,⟨Z1606,(R (R Z5174 u84 84) u117 117),Z1606,Z1606⟩,⟨Z2572,Z5625,Z2572,Z2572⟩,⟨Z3591,Z6509,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4862 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1818,(R (R Z5295 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2743,Z5746,Z2743,Z2743⟩,⟨Z3806,(R Z6813 u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,Z7096,(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),(R Z4978 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,(R (R Z5413 u90 90) u117 117),Z2058,Z2058⟩,⟨(R u126 Z3198 126),(R Z5986 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4540 u117 117),Z7500,(R u7 Z309 7)⟩,⟨(R Z1363 u28 28),(R (R Z5081 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),(R Z5519 u93 93),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z6248,Z3422,Z3422⟩⟩,⟨⟨Z615,(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z7761 u28 28),Z615⟩,⟨(R u80 Z1649 80),(R Z5195 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2605,(R (R Z5660 u56 56) u120 120),Z2605,Z2605⟩,⟨Z3633,(R Z6568 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5320 u90 90),Z1871,Z1871⟩,⟨Z2839,(R (R Z5776 u56 56) u120 120),Z2839,Z2839⟩,⟨Z3866,(R (R Z6847 u28 28) u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u90 90),(R Z7135 u28 28),(R u65 Z68 65)⟩,⟨Z1126,(R Z5008 u117 117),Z1126,Z1126⟩,⟨Z2141,Z5431,Z2141,Z2141⟩,⟨Z3231,Z6030,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4640 u56 56) u120 120),(R Z7578 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5107 u84 84) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2415,(R Z5550 u93 93),Z2415,Z2415⟩,⟨Z3452,Z6368,Z3452,Z3452⟩⟩,⟨⟨(R Z677 u30 30),(R Z4803 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1712,Z5221,Z1712,Z1712⟩,⟨(R u99 Z2649 99),Z5696,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3703,(R Z6680 u111 111),Z3703,Z3703⟩⟩,⟨⟨Z909,(R Z4919 u84 84),Z909,Z909⟩,⟨Z1925,(R (R Z5339 u90 90) u93 93),Z1925,Z1925⟩,⟨(R u57 Z2944 57),(R Z5824 u117 117),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z3980 u76 76) u84 84),Z6893,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z166,(R Z4356 u117 117),(R Z7242 u75 75),Z166⟩,⟨Z1193,Z5034,Z1193,Z1193⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5463,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3318,Z6094,Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R (R Z4712 u56 56) u117 117) u120 120),Z7637,Z440⟩,⟨Z1562,(R Z5142 u84 84),Z1562,Z1562⟩,⟨(R u57 Z2509 57),(R (R Z5583 u93 93) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z6440 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z705,(R (R Z4834 u76 76) u117 117),Z705,Z705⟩,⟨Z1755,Z5262,Z1755,Z1755⟩,⟨Z2694,Z5725,Z2694,Z2694⟩,⟨Z3756,(R Z6739 u68 68),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z4939 u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1962,(R Z5362 u90 90),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4060 u90 90),Z6957,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4176 u84 84) u117 117),(R Z7047 u75 75),(R u1 Z13 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4963 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5395 u90 90),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5947,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z292,Z4443,Z7347,Z292⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5060 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2344 u105 105) u111 111),Z5502,(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,⟨Z3373,(R Z6192 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90),Z7732,(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5178 u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2582,(R (R Z5635 u56 56) u120 120),Z2582,Z2582⟩,⟨Z3596,Z6514,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4866 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1837,Z5302,Z1837,Z1837⟩,⟨(R u62 Z2777 62),(R (R Z5750 u56 56) u120 120),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R (R Z6819 u28 28) u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,(R Z4240 u117 117),Z7105,Z35⟩,⟨Z1105,(R (R Z4988 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z2077 u120 120),(R Z5417 u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),(R Z5996 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4559,(R Z7512 u28 28),(R u71 Z320 71)⟩,⟨Z1369,(R (R Z5087 u84 84) u90 90),Z1369,Z1369⟩,⟨(R u126 Z2382 126),(R Z5530 u93 93),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z6270,Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R Z4787 u76 76) u90 90),Z7782,Z625⟩,⟨Z1654,(R Z5201 u90 90),Z1654,Z1654⟩,⟨Z2611,(R (R Z5669 u56 56) u120 120),Z2611,Z2611⟩,⟨Z3656,Z6584,Z3656,Z3656⟩⟩,⟨⟨Z859,(R (R (R Z4902 u56 56) u76 76) u120 120),Z859,Z859⟩,⟨Z1888,(R Z5325 u90 90),Z1888,Z1888⟩,⟨Z2868,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2868,Z2868⟩,⟨Z3875,(R Z6869 u68 68),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7146,(R Z87 u68 68)⟩,⟨(R u7 Z1135 7),Z5013,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u44 44),Z5436,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3258 u111 111) u123 123),Z6048,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4660 u117 117),(R Z7589 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2426 u43 43),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3488,Z6394,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z681 80),(R Z4811 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1729,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1729,Z1729⟩,⟨(R Z2661 u123 123),(R Z5703 u117 117),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3712,Z6710,Z3712,Z3712⟩⟩,⟨⟨(R Z915 u90 90),Z4924,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1930,(R Z5344 u90 90),Z1930,Z1930⟩,⟨(R u57 Z2948 57),Z5831,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z3995 u76 76) u93 93),Z6899,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4371 u93 93),(R (R Z7252 u28 28) u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),(R (R Z5039 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2280 108),(R Z5469 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3323,Z6108,Z3323,Z3323⟩⟩,⟨⟨Z451,(R (R Z4727 u56 56) u120 120),(R Z7650 u28 28),Z451⟩,⟨Z1569,(R Z5150 u84 84),Z1569,Z1569⟩,⟨(R u57 Z2522 57),(R (R Z5595 u56 56) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,(R Z6456 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z4838 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5267,Z1759,Z1759⟩,⟨(R Z2713 u120 120),(R (R Z5729 u56 56) u120 120),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3762,(R (R Z6758 u68 68) u75 75),Z3762,Z3762⟩⟩,⟨⟨Z974,(R Z4944 u90 90),Z974,Z974⟩,⟨Z1968,(R Z5367 u90 90),Z1968,Z1968⟩,⟨(R u57 Z3020 57),(R (R Z5854 u56 56) u120 120),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4084,Z6976,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4187 u84 84),Z7082,(R u1 Z18 1)⟩,⟨Z1079,(R Z4968 u93 93),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z5964 u68 68) u75 75),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z296,Z4472,(R Z7360 u28 28),Z296⟩,⟨Z1341,(R (R Z5069 u84 84) u117 117),Z1341,Z1341⟩,⟨(R u62 Z2351 62),(R (R Z5506 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R Z6212 u75 75),Z3380,Z3380⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4762 u76 76) u84 84),(R Z7739 u28 28),(R Z519 u43 43)⟩,⟨(R u80 Z1638 80),(R (R Z5183 u84 84) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2587,(R Z5649 u117 117),Z2587,Z2587⟩,⟨Z3611,Z6528,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R Z4882 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1845 99),(R Z5309 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u62 Z2790 62),(R Z5764 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,(R Z6837 u68 68),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4251,Z7116,(R u1 Z39 1)⟩,⟨Z1115,Z4992,Z1115,Z1115⟩,⟨(R Z2081 u120 120),(R Z5421 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3206 126),(R Z6008 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4579 u56 56) u120 120),(R Z7525 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z5092 u84 84),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R u126 Z2390 126),(R (R Z5538 u93 93) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3439,Z6288,Z3439,Z3439⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4792 u76 76) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1677 1),(R Z5208 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2626,(R (R Z5684 u56 56) u120 120),Z2626,Z2626⟩,⟨Z3665,Z6600,Z3665,Z3665⟩⟩,⟨⟨Z873,(R Z4906 u84 84),Z873,Z873⟩,⟨Z1897,(R (R Z5329 u90 90) u93 93),Z1897,Z1897⟩,⟨(R (R Z2876 u87 87) u120 120),(R (R Z5787 u56 56) u120 120),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,⟨Z3879,(R Z6884 u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z158,(R Z4316 u93 93),Z7165,Z158⟩,⟨(R u7 Z1143 7),(R Z5017 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u44 44),Z5442,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3291 126),Z6060,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4671,(R Z7595 u28 28),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R Z5117 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3503,Z6406,Z3503,Z3503⟩⟩,⟨⟨Z687,(R (R Z4818 u76 76) u93 93),Z687,Z687⟩,⟨Z1741,Z5237,Z1741,Z1741⟩,⟨Z2670,Z5709,Z2670,Z2670⟩,⟨Z3735,(R Z6723 u68 68),Z3735,Z3735⟩⟩,⟨⟨Z935,Z4930,Z935,Z935⟩,⟨Z1937,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2958 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4011 u76 76),(R Z6912 u75 75),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4391 u93 93),(R Z7266 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5046,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2300,(R Z5484 u117 117),Z2300,Z2300⟩,⟨Z3331,Z6128,Z3331,Z3331⟩⟩,⟨⟨Z456,(R Z4736 u76 76),Z7673,Z456⟩,⟨Z1579,(R Z5155 u84 84),Z1579,Z1579⟩,⟨(R u121 Z2547 121),Z5601,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6476,Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1764,(R Z5273 u117 117),Z1764,Z1764⟩,⟨(R (R Z2717 u84 84) u120 120),Z5733,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3776,(R Z6795 u68 68),Z3776,Z3776⟩⟩,⟨⟨Z982,(R (R Z4948 u90 90) u117 117),Z982,Z982⟩,⟨Z1973,(R Z5372 u90 90),Z1973,Z1973⟩,⟨(R u57 Z3033 57),(R (R Z5861 u56 56) u120 120),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4111 u56 56) u120 120),(R Z6992 u28 28),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4200 u93 93),Z7086,(R u65 Z23 65)⟩,⟨Z1088,(R Z4973 u93 93),Z1088,Z1088⟩,⟨Z2052,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2052,Z2052⟩,⟨(R u62 Z3191 62),(R Z5978 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4516,Z7490,(R u7 Z304 7)⟩,⟨Z1358,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1358,Z1358⟩,⟨(R u62 Z2360 62),(R Z5511 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z6232 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4771 u76 76),(R Z7747 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1642 80),(R (R Z5189 u84 84) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2596,Z5653,Z2596,Z2596⟩,⟨Z3616,(R Z6549 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1850 99),(R Z5314 u90 90),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u126 Z2818 126),Z5768,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3861,(R (R Z6842 u28 28) u68 68),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4271 u90 90),(R Z7128 u28 28),(R u1 Z44 1)⟩,⟨Z1121,Z5004,Z1121,Z1121⟩,⟨(R u57 Z2100 57),(R (R Z5427 u93 93) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3210 126),(R Z6022 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4623,Z7559,(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5099 u56 56) u84 84) u120 120),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2403,(R Z5545 u93 93),Z2403,Z2403⟩,⟨Z3446,Z6356,Z3446,Z3446⟩⟩,⟨⟨Z657,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5216,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2642 99),(R (R Z5690 u56 56) u120 120),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3677,Z6656,Z3677,Z3677⟩⟩,⟨⟨Z882,(R Z4914 u84 84),Z882,Z882⟩,⟨(R Z1920 u117 117),(R (R Z5334 u90 90) u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),(R Z5819 u117 117),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,Z6889,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z162,Z4332,(R (R Z7217 u28 28) u75 75),Z162⟩,⟨(R u7 Z1149 7),Z5029,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u105 105),Z5456,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨(R u126 Z3303 126),Z6080,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4696 u117 117),(R Z7620 u111 111),(R u65 Z418 65)⟩,⟨Z1554,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1554,Z1554⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5576 u93 93),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3521,Z6416,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4824 u76 76) u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1749,(R (R Z5255 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2680,(R Z5713 u117 117),Z2680,Z2680⟩,⟨Z3741,(R Z6735 u68 68),Z3741,Z3741⟩⟩,⟨⟨Z958,(R (R Z4934 u56 56) u120 120),Z958,Z958⟩,⟨Z1951,(R Z5355 u90 90),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5840 u56 56) u120 120),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4023 u76 76),Z6923,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4411 u56 56) u93 93) u120 120),Z7308,Z268⟩,⟨Z1235,(R Z5052 u117 117),Z1235,Z1235⟩,⟨Z2310,(R Z5490 u117 117),Z2310,Z2310⟩,⟨Z3341,Z6146,Z3341,Z3341⟩⟩,⟨⟨Z462,(R Z4743 u76 76),(R Z7691 u28 28),Z462⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2561,Z5611,Z2561,Z2561⟩,⟨Z3574,Z6492,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z798 80),(R Z4853 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u107 (R u99 Z1802 99) 107),Z5285,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2732,Z5737,Z2732,Z2732⟩,⟨Z3783,(R Z6805 u68 68),Z3783,Z3783⟩⟩,⟨⟨Z1023,(R Z4952 u93 93),Z1023,Z1023⟩,⟨Z1977,(R Z5377 u90 90),Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z6999 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4152 u84 84),Z7026,(R u1 Z7 1)⟩,⟨Z1049,Z4958,Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5390 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3117 108),Z5918,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z289,(R Z4420 u93 93),(R Z7333 u28 28),Z289⟩,⟨(R u121 Z1276 121),(R (R Z5057 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,(R (R Z5496 u56 56) u120 120),Z2320,Z2320⟩,⟨Z3357,(R Z6180 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4749 u76 76),Z7718,(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2576,(R (R Z5629 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3593,Z6510,Z3593,Z3593⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4863 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1830,(R Z5299 u117 117),Z1830,Z1830⟩,⟨Z2744,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2744,Z2744⟩,⟨Z3823,(R Z6816 u68 68),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R Z7097 u28 28),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),Z4980,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2067,(R (R Z5414 u90 90) u117 117),Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R Z5988 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4543 u56 56) u120 120),Z7506,(R u7 Z310 7)⟩,⟨(R Z1364 u28 28),(R (R Z5082 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2368 62),(R Z5520 u93 93),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,Z6252,Z3424,Z3424⟩⟩,⟨⟨Z620,(R (R Z4784 u76 76) u90 90),(R Z7762 u28 28),Z620⟩,⟨Z1650,(R Z5196 u90 90),Z1650,Z1650⟩,⟨Z2607,Z5664,Z2607,Z2607⟩,⟨Z3635,Z6572,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4899 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,(R Z5321 u90 90),Z1873,Z1873⟩,⟨(R Z2848 u56 56),Z5778,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z6850 u68 68),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4291 u90 90),(R Z7136 u28 28),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5009 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2143,Z5432,Z2143,Z2143⟩,⟨(R Z3232 u64 64),Z6032,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4647,Z7582,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1461,(R (R Z5108 u84 84) u93 93),Z1461,Z1461⟩,⟨Z2417,(R Z5559 u93 93),Z2417,Z2417⟩,⟨Z3454,Z6380,Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4807 u76 76),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1723,(R Z5228 u93 93),Z1723,Z1723⟩,⟨(R u99 Z2651 99),Z5697,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3707,Z6682,Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4921 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1926,(R Z5340 u90 90),Z1926,Z1926⟩,⟨(R u57 Z2945 57),(R (R Z5825 u56 56) u120 120),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3984 u76 76),Z6895,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4360 u56 56) u120 120),(R Z7246 u75 75),Z194⟩,⟨Z1196,Z5035,Z1196,Z1196⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5465,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3319,Z6095,Z3319,Z3319⟩⟩,⟨⟨Z443,(R Z4716 u117 117),Z7641,Z443⟩,⟨Z1563,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1563,Z1563⟩,⟨(R u57 Z2512 57),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z6442,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R Z5264 u117 117),Z1756,Z1756⟩,⟨Z2695,Z5726,Z2695,Z2695⟩,⟨Z3758,(R Z6742 u68 68),Z3758,Z3758⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z4940 u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1963,(R Z5363 u90 90),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5848 u117 117),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4064,(R Z6961 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7048 u75 75),(R u1 Z15 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4965,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R Z5396 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5954 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z293,(R (R Z4459 u56 56) u120 120),(R Z7356 u28 28),Z293⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5062 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2346 u105 105),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3375,(R (R Z6196 u28 28) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z499,(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z7733 u28 28),Z499⟩,⟨Z1633,(R (R Z5179 u84 84) u117 117),Z1633,Z1633⟩,⟨Z2584,(R (R Z5640 u56 56) u120 120),Z2584,Z2584⟩,⟨Z3608,Z6516,Z3608,Z3608⟩⟩,⟨⟨Z811,(R Z4867 u76 76),Z811,Z811⟩,⟨(R (R Z1839 u35 35) u44 44),(R (R Z5304 u56 56) u120 120),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u62 Z2780 62),(R (R Z5751 u56 56) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,(R Z6823 u68 68),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4243 u56 56) u120 120),Z7107,(R u1 Z36 1)⟩,⟨Z1106,Z4989,Z1106,Z1106⟩,⟨Z2078,(R Z5418 u93 93),Z2078,Z2078⟩,⟨(R u126 Z3203 126),(R Z5998 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4560,Z7516,(R u71 Z322 71)⟩,⟨Z1372,(R (R Z5088 u84 84) u93 93),Z1372,Z1372⟩,⟨(R u126 Z2384 126),(R Z5531 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3433,Z6272,Z3433,Z3433⟩⟩,⟨⟨Z629,(R (R Z4788 u76 76) u90 90),(R Z7784 u111 111),Z629⟩,⟨Z1659,(R (R Z5204 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2612,Z5680,Z2612,Z2612⟩,⟨Z3658,(R Z6592 u111 111),Z3658,Z3658⟩⟩,⟨⟨Z864,(R Z4903 u76 76),Z864,Z864⟩,⟨Z1893,(R Z5326 u90 90),Z1893,Z1893⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R Z5784 u117 117),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,⟨Z3876,(R (R Z6871 u68 68) u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7147,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u44 44),(R Z5439 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3259 u123 123),Z6052,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4663 u56 56) u120 120),(R Z7591 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1471 u30 30),(R (R Z5113 u84 84) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2427 u43 43),(R Z5564 u93 93),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z6395,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z682 80),(R Z4812 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1734,(R Z5233 u93 93),Z1734,Z1734⟩,⟨Z2666,(R Z5704 u117 117),Z2666,Z2666⟩,⟨Z3713,Z6712,Z3713,Z3713⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4926,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z5345 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z3996 u76 76) u93 93),Z6900,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4380 u93 93),(R (R (R Z7254 u28 28) u75 75) u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),Z5041,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5470 u56 56) u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3325,Z6116,Z3325,Z3325⟩⟩,⟨⟨Z452,(R (R Z4733 u76 76) u84 84),(R Z7651 u28 28),Z452⟩,⟨Z1574,(R Z5151 u84 84),Z1574,Z1574⟩,⟨(R u121 Z2535 121),Z5597,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z6460,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4839 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z5269,Z1760,Z1760⟩,⟨(R (R Z2714 u84 84) u120 120),Z5730,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,(R (R Z6769 u28 28) u68 68),Z3763,Z3763⟩⟩,⟨⟨Z976,(R Z4945 u90 90),Z976,Z976⟩,⟨Z1969,(R (R Z5369 u90 90) u117 117),Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4091,Z6980,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4191 u90 90),Z7083,(R u65 Z20 65)⟩,⟨Z1082,(R Z4969 u93 93),Z1082,Z1082⟩,⟨Z2030,(R Z5401 u90 90),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5968 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z297,Z4476,Z7364,Z297⟩,⟨Z1352,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1352,Z1352⟩,⟨(R u62 Z2354 62),(R (R Z5507 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R (R Z6224 u75 75) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7742 u28 28),Z548⟩,⟨Z1639,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1639,Z1639⟩,⟨Z2589,(R (R Z5650 u56 56) u120 120),Z2589,Z2589⟩,⟨Z3613,Z6532,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z5310 u56 56) u120 120),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u62 Z2792 62),(R (R Z5765 u56 56) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,(R Z6838 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4256 u90 90),(R Z7118 u28 28),(R u1 Z40 1)⟩,⟨Z1116,(R (R Z4999 u56 56) u120 120),Z1116,Z1116⟩,⟨(R Z2082 u120 120),(R Z5423 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3207 126),(R Z6010 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z4580 u56 56) u120 120),(R Z7526 u28 28),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R Z1392 u75 75) u123 123),(R Z5094 u84 84),(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R u126 Z2391 126),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6292,Z3441,Z3441⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4793 u76 76) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1678 1),Z5210,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2631,Z5685,Z2631,Z2631⟩,⟨Z3668,Z6622,Z3668,Z3668⟩⟩,⟨⟨Z875,(R Z4910 u84 84),Z875,Z875⟩,⟨Z1899,(R (R Z5330 u90 90) u93 93),Z1899,Z1899⟩,⟨(R (R Z2877 u87 87) u117 117),Z5788,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3880,Z6885,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z159,Z4319,(R (R Z7178 u28 28) u75 75),Z159⟩,⟨(R u7 Z1145 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2173 108),Z5448,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3293 126),(R Z6064 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4680 u117 117),(R Z7596 u28 28),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z5119 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z5570 u93 93),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3505,Z6408,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4820 u76 76) u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1743,Z5241,Z1743,Z1743⟩,⟨Z2674,Z5710,Z2674,Z2674⟩,⟨Z3737,(R Z6725 u68 68),Z3737,Z3737⟩⟩,⟨⟨Z938,Z4931,Z938,Z938⟩,⟨Z1943,(R Z5350 u90 90),Z1943,Z1943⟩,⟨(R u121 Z2960 121),(R (R Z5836 u56 56) u120 120),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4012 u76 76),Z6918,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R Z7267 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5048 u56 56) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2302,(R (R Z5485 u56 56) u120 120),Z2302,Z2302⟩,⟨Z3333,(R Z6131 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z459,(R (R Z4737 u76 76) u93 93),(R Z7675 u111 111),Z459⟩,⟨Z1586,(R Z5156 u84 84),Z1586,Z1586⟩,⟨(R u121 Z2548 121),(R Z5604 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z6484 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R Z4847 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5274 u56 56) u120 120),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5734 u117 117),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3778,(R (R Z6796 u28 28) u68 68),Z3778,Z3778⟩⟩,⟨⟨Z983,(R (R (R Z4949 u56 56) u90 90) u120 120),Z983,Z983⟩,⟨Z1974,(R Z5374 u90 90),Z1974,Z1974⟩,⟨Z3071,(R (R (R Z5863 u56 56) u117 117) u120 120),Z3071,Z3071⟩,⟨(R (R Z4112 u56 56) u120 120),(R Z6993 u28 28),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4203,Z7087,(R u65 Z28 65)⟩,⟨Z1089,(R (R Z4975 u93 93) u117 117),Z1089,Z1089⟩,⟨(R Z2053 u56 56),(R Z5406 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5980 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4524,(R Z7491 u28 28),(R u7 Z305 7)⟩,⟨Z1359,(R (R Z5075 u84 84) u90 90),Z1359,Z1359⟩,⟨(R u62 Z2362 62),(R Z5513 u93 93),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,Z6240,Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4774 u76 76),(R Z7754 u28 28),Z599⟩,⟨Z1643,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1643,Z1643⟩,⟨Z2598,Z5655,Z2598,Z2598⟩,⟨Z3618,(R Z6552 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z845 65),(R Z4893 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5315 u90 90),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z5771 u56 56) u120 120),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3862,(R (R Z6843 u28 28) u68 68),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4275 u90 90),(R Z7129 u28 28),(R u1 Z45 1)⟩,⟨Z1123,Z5005,Z1123,Z1123⟩,⟨(R u57 Z2102 57),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3211,(R Z6024 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z338 7),Z4624,Z7566,(R u7 Z338 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5101 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2404,(R (R Z5547 u93 93) u117 117),Z2404,Z2404⟩,⟨Z3447,Z6358,Z3447,Z3447⟩⟩,⟨⟨Z659,(R (R Z4797 u76 76) u90 90),Z659,Z659⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5218 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2643,Z5692,Z2643,Z2643⟩,⟨Z3689,(R Z6664 u111 111),Z3689,Z3689⟩⟩,⟨⟨Z885,(R Z4915 u84 84),Z885,Z885⟩,⟨(R Z1921 u117 117),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,Z6890,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z163,Z4340,(R Z7221 u75 75),Z163⟩,⟨Z1182,Z5030,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5457,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3306 126),Z6081,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4699 u56 56) u120 120),Z7621,(R u65 Z421 65)⟩,⟨Z1556,(R Z5138 u84 84),Z1556,Z1556⟩,⟨(R u108 (R u80 Z2499 80) 108),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3522,Z6426,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z693 80),(R Z4828 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1750,Z5258,Z1750,Z1750⟩,⟨Z2681,(R (R Z5714 u56 56) u120 120),Z2681,Z2681⟩,⟨Z3752,(R Z6736 u68 68),Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z4936,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1954,(R Z5357 u90 90),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5842,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4040 u56 56) u76 76) u120 120),Z6926,(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨Z269,(R (R (R Z4412 u56 56) u93 93) u120 120),Z7309,Z269⟩,⟨(R u57 Z1239 57),(R Z5053 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,(R (R Z5491 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3351,Z6148,Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z4745 u76 76),(R Z7692 u28 28),Z473⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5170 u84 84),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2563,(R (R Z5614 u56 56) u120 120),Z2563,Z2563⟩,⟨Z3575,(R Z6496 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5288 u117 117),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2735,(R Z5739 u117 117),Z2735,Z2735⟩,⟨Z3789,(R Z6807 u68 68),Z3789,Z3789⟩⟩,⟨⟨Z1032,Z4953,Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨(R Z4131 u84 84),Z7003,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35667 ok35667)
