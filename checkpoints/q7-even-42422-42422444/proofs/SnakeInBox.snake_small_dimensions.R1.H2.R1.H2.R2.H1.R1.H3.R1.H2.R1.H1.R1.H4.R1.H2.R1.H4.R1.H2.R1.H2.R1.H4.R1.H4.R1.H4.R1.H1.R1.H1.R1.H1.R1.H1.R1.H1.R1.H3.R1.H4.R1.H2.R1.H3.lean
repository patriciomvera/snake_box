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
private def s35837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8486367050803601473564) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 9150611991234194735176) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029808365607) (lf 8781587010278994346006) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10537279629) (lf 3457381) (lf 10537279629) (lf 10537279629)) (node (lf 59926672416781) (lf 1035933474257109032) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206729) (lf 9372063002007264231514) (lf 15101206729) (lf 15101206729)) (node (lf 131407411765419) (lf 7969849211738563002400) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5704425477) (lf 1035913685531148316) (lf 5704425477) (lf 5704425477)) (node (lf 1531963) (lf 8265096202707324796972) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 7010456379322219577356) (lf 123709622493385) (lf 123709622493385)) (node (lf 206716307161176) (lf 8781650069469870669862) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223348365) (lf 123154631229526) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 9371972912422530613306) (lf 15235342531) (lf 15235342531)) (node (lf 1144036915530023070) (lf 6493992585651732906004) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277079) (lf 8781650082664010203198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 1026906483659030556) (lf 125355399856260) (lf 125355399856260)) (node (lf 15772278987) (lf 9150566961834990714964) (lf 15772278987) (lf 15772278987)) (node (lf 128108608413863) (lf 7010528444612839030810) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 3309935) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1117009263874179112) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 136354743648356) (lf 14295916739) (lf 14295916739)) (node (lf 13503516619794991923246) (lf 828753601907441700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1777815) (lf 139647305891880) (lf 1777815) (lf 1777815)) (node (lf 1581229) (lf 8486511174787770613804) (lf 1581229) (lf 1581229)) (node (lf 52232909905947) (lf 7453232280287582666764) (lf 52232909905947) (lf 52232909905947)) (node (lf 208915397443676) (lf 936849889374634032) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10805829787) (lf 1144037459110920203) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 8412670166292385923136) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958062288) (lf 7305766418486741418004) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244321) (lf 8781650087062056714310) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 9150611967044938924060) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 1008926169741606998) (lf 1695823) (lf 1695823)) (node (lf 66527500755017) (lf 7969903251635556663322) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1117021358502264872) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429617172) (lf 108864000188486) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007735) (lf 891813892295540772) (lf 1007735) (lf 1007735))) (node (node (lf 50031738724379) (lf 900822184887795723) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 7822284280641524072506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 999919527894007962) (lf 1071957875780075532) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 1071961177267748926) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293649) (lf 17046683659) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687883331) (lf 8486529200181396406336) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 5903651740395191353366) (lf 15772475619) (lf 15772475619)) (lf 3195179))) (node (node (node (lf 1138699) (lf 3539291) (lf 1138699) (lf 1138699)) (node (lf 129204361715875) (lf 1053936877918584872) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 1144042956669141078) (lf 14966972619) (lf 14966972619)) (node (lf 136355080093896) (lf 7969741125347505913888) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1812127763) (lf 85771235328007) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 8412580083304722071596) (lf 105564995960976) (lf 105564995960976)) (node (lf 65426780905495) (lf 7453151215494289850380) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 1144019866924613643) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 1008908577555529786) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 5682272796012252938260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293453) (lf 1044953873154637912) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454609) (lf 8412490002516081475612) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 116561655005256) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134568226422340206660) (lf 855785094336987158) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3473717)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 8265042150715703230492) (lf 3020234789) (lf 3020234789)) (node (lf 128107668906181) (lf 9150639012831959007304) (lf 128107668906181) (lf 128107668906181)) (node (lf 108203214782563847118798918) (lf 6272613645666841002010) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11611119757) (lf 3457383) (lf 11611119757) (lf 11611119757)) (node (lf 11068532857727317475340) (lf 1144019866924613672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 9371972933313251541088) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 129207784521898) (lf 7969876233336327274528) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14295408773) (lf 1144000075715018763) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 116559775957036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564368585) (lf 6272613637970259607564) (lf 14564368585) (lf 14564368585)) (node (lf 136905708339416) (lf 8560081977201117233194) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 720662262378037388) (lf 139646433148939) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 9150639005135377612858) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 828753600833699860) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 8560181070686570725444) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 8265123215508996046876) (lf 2751782947) (lf 2751782947)) (node (lf 129207314768067) (lf 9150593983432754987092) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941351) (lf 828759098794573850) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 3391859) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 136347495612456) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 9371999958209550696550) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 131407411994831) (lf 828755800930730020) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563942549) (lf 94563771711499) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 828755799320117260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 1071957878195994672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671579287) (lf 15301959780) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 981890277923536960) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709555343520) (lf 7674728321559367811092) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227941) (lf 8560289163674697580624) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 128653330300956) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1117012562409111638) (lf 7449747535) (lf 7449747535)) (node (lf 66527500738601) (lf 8191327230915257237530) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7084387488397454164012) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 1044953869060997208) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007699) (lf 1044936279626416164) (lf 1007699) (lf 1007699))) (node (node (lf 120407194837147) (lf 1026922976333217803) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866543) (lf 8633941019886220738618) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321749) (lf 7674728317161321299980) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 1044942878038360132) (lf 3260675) (lf 3260675))) (node (node (lf 10805829789) (lf 981870486713860124) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821732469624815622) (lf 9371972915721065496640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772442787) (lf 7969714098252183502870) (lf 15772442787) (lf 15772442787)) (lf 3326251))) (node (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 864793387331960872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 8412724223781565628506) (lf 16040845519) (lf 16040845519)) (node (lf 61030211084363) (lf 7305703374689027883040) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 12013707411) (lf 864776894657298443) (lf 12013707411) (lf 12013707411)) (node (lf 102266595197074) (lf 9371810775139363586092) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106603593) (lf 8559955859918876213260) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800663) (lf 972878685722574886) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 13422911560) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526449) (lf 8412697184591615311930) (lf 12953526449) (lf 12953526449)) (node (lf 123710025195727) (lf 6125012668180596998164) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 7305793463174249873470) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 9371720694350722990108) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 1053952271081717832) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134568226422339960868) (lf 1071957876451164182) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3408183)))) (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 6778363941) (lf 8043735265026314502172) (lf 6778363941) (lf 6778363941)) (node (lf 14564335817) (lf 1008922871206690900) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 7969714100451206758426) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 385041) (lf 3359083) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 13422362664) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 128657893703776) (lf 5704933395) (lf 5704933395)) (node (lf 7315693613) (lf 7969930276531855818784) (lf 7315693613) (lf 7315693613))) (node (node (lf 5838725143) (lf 5771689991) (lf 5838725143) (lf 5838725143)) (node (lf 12550758555) (lf 1035922479141011500) (lf 12550758555) (lf 12550758555)) (node (lf 16711950553) (lf 7674566187574735667212) (lf 16711950553) (lf 16711950553)) (node (lf 136904768684216) (lf 972878685991010346) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 4228128799) (lf 1053962168901124186) (lf 4228128799) (lf 4228128799)) (node (lf 11953868501719538221060) (lf 9372062984415078187066) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12986944728738600517712) (lf 8560036929110215540756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326235) (lf 8560262135479863541828) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 11678310562) (lf 8412724189696705167388) (lf 11678310562) (lf 11678310562)) (node (lf 13624713357) (lf 9150611997831264501844) (lf 13624713357) (lf 13624713357)) (node (lf 8781695141208057757862) (lf 909828290133966874) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 15033172008) (lf 7449600047) (lf 7449600047)) (node (lf 51132995624981) (lf 139653681234026) (lf 51132995624981) (lf 51132995624981)) (node (lf 140203773452495) (lf 7010555471708161441828) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1515681) (lf 1053936877918584843) (lf 1515681) (lf 1515681)) (node (lf 4362592287) (lf 9371972904725949218860) (lf 4362592287) (lf 4362592287)) (node (lf 122610245066955) (lf 7305703363693911605260) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 7969885249331675054128) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966579351) (lf 1144040758518464614) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1116998268757917760) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806307) (lf 7969885233938512265236) (lf 6778806307) (lf 6778806307)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3178841) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 139648446742556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 15033172054) (lf 6375989319) (lf 6375989319)) (node (lf 13282128667113555558440) (lf 828752502127362080) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1712273) (lf 3539325) (lf 1712273) (lf 1712273)) (node (lf 35737416605713) (lf 8412553061706957799468) (lf 35737416605713) (lf 35737416605713)) (node (lf 118761551593620) (lf 6051198665889813790732) (lf 118761551593620) (lf 118761551593620)) (node (lf 2023635) (lf 7969930278730879074340) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689374) (lf 109963645616186) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826911) (lf 7969885229540465754124) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 1071965575314260038) (lf 3449251) (lf 3449251))) (node (node (lf 10805813393) (lf 1053928081825529884) (lf 10805813393) (lf 10805813393)) (node (lf 113263121064130) (lf 9150639008433912496192) (lf 113263121064130) (lf 113263121064130)) (node (lf 57731139264549) (lf 828753600967917590) (lf 57731139264549) (lf 57731139264549)) (lf 3178801))) (node (node (node (lf 1663115) (lf 3408225) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 1053944574500093992) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 125358956118106) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 61030076604459) (lf 855785095008075808) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 954848892238331932) (lf 14161207443) (lf 14161207443)) (node (lf 20669825044) (lf 8265042159511796252716) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882121) (lf 7453160222693544607756) (lf 66526426882121) (lf 66526426882121)) (node (lf 974935) (lf 7305766428382346068006) (lf 974935) (lf 974935))) (node (node (lf 10478164980977407000588) (lf 981901276328181844) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 8412724206189379584058) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 7305604288900155785236) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 7969885257028256448574) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 8412553052910864777244) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098123534404) (lf 119860189937736) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 127558718603428) (lf 7305793441184017317910) (lf 127558718603428) (lf 127558718603428)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 116558702215196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1117009263874195540) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 828753601236353050) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385055) (lf 3195245) (lf 385055) (lf 385055)) (node (lf 11611185293) (lf 1026937269984591912) (lf 11611185293) (lf 11611185293)) (node (lf 6107586627) (lf 8634112179761805312100) (lf 6107586627) (lf 6107586627)) (node (lf 61030076833839) (lf 8560289137286418513952) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416376981) (lf 327687) (lf 12416376981) (lf 12416376981)) (node (lf 855786745484361882) (lf 8634058105779951190060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52233044189267) (lf 7010501415318493364236) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007675) (lf 8560262121186212380714) (lf 1007675) (lf 1007675))) (node (node (lf 6375596059) (lf 1144034161448697946) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910847266820) (lf 109964048269376) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123710025179345) (lf 936849887495585812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 8191327255104513048646) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 126455515504802) (lf 9371954881531346681884) (lf 126455515504802) (lf 126455515504802)) (node (lf 114362766885004) (lf 9150639019429028773972) (lf 114362766885004) (lf 114362766885004)) (node (lf 1908841) (lf 7453340374375221149722) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1117018059967332392) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 101166076616740) (lf 51132995510293) (lf 51132995510293)) (node (lf 1076488969238724782) (lf 8191147092427720228900) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972878685320429716) (lf 1116987274916986924) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4228341791) (lf 9371999926323713490988) (lf 4228341791) (lf 4228341791)) (node (lf 122060489244874) (lf 855785093665898508) (lf 122060489244874) (lf 122060489244874)) (node (lf 140204243140798) (lf 936853188446388286) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 35736342749213) (lf 1117021359777448042) (lf 35736342749213) (lf 35736342749213)) (node (lf 47833655337027) (lf 8486511185782886891584) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504023779) (lf 8560226080294565445652) (lf 15504023779) (lf 15504023779)) (lf 3408169))) (node (node (node (lf 1187973) (lf 3359067) (lf 1187973) (lf 1187973)) (node (lf 129204361732267) (lf 900814488306286632) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 15301640278) (lf 14027448519) (lf 14027448519)) (node (lf 136904835899593) (lf 8191093047033168429088) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681310224) (lf 7822284272944942678060) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 828743704692031500) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 828755801064947750) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 1008911876090232843) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 8412670162993851039802) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 8191327223218675843084) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 999913478834339920) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454621) (lf 7379472334386467536924) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663250626) (lf 954873077937373256) (lf 126457663250626) (lf 126457663250626)) (node (lf 59930430971973) (lf 828759098526138390) (lf 59930430971973) (lf 59930430971973)) (lf 3326257))) (node (node (node (lf 9887580933094851559428) (lf 3539297) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403964965) (lf 954868679756480552) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791027728) (lf 128657491050586) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 109412288167125515646877738) (lf 972878685319921696) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1220629) (lf 981870490002604060) (lf 1220629) (lf 1220629)) (node (lf 170432221659158) (lf 9150485875051465343020) (lf 170432221659158) (lf 170432221659158)) (node (lf 66526963769417) (lf 6125012663782550487052) (lf 66526963769417) (lf 66526963769417)) (node (lf 139654621749478) (lf 7969885243834116915238) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10805813403) (lf 14227767307) (lf 10805813403) (lf 10805813403)) (node (lf 13356277955) (lf 9371954898024021098554) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708908190) (lf 828750302298767380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326229) (lf 7969930293024530235454) (lf 3326229) (lf 3326229))) (node (node (lf 15235080355) (lf 7822284264148849655836) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 9150593976835685220424) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 7969885235038023893014) (lf 1892455) (lf 1892455)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 2751766563) (lf 105563585773596) (lf 2751766563) (lf 2751766563)) (node (lf 14564270279) (lf 126457259802696) (lf 14564270279) (lf 14564270279)) (node (lf 56631493189671) (lf 8560262110191096102934) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11611021453) (lf 3506533) (lf 11611021453) (lf 11611021453)) (node (lf 59926403915789) (lf 1053947873035026472) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 8486529217773582450784) (lf 14027399313) (lf 14027399313)) (node (lf 130857656139978) (lf 8191210140623480274976) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10182981046450943836164) (lf 1053928084040663068) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 8412670155297269645356) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 7453178237092054122508) (lf 136904298930389) (lf 136904298930389)) (node (lf 206716307046488) (lf 8781695105466144456742) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805813397) (lf 125353654517846) (lf 10805813397) (lf 10805813397)) (node (lf 14161633475) (lf 126456320278586) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 8781695118660283990078) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 10469687324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 8412724220483030745172) (lf 14698504387) (lf 14698504387)) (node (lf 131407143526599) (lf 7453250302382673575962) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1144030862041055272) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 139653278580836) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538181550126) (lf 7969741127546529169444) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14564139159) (lf 837764092583575563) (lf 14564139159) (lf 14564139159)) (node (lf 1581213) (lf 8634085127377715462188) (lf 1581213) (lf 1581213)) (node (lf 52232909840411) (lf 7674593209172499939340) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 972878686393663536) (lf 2089087) (lf 2089087))) (node (node (lf 10805829783) (lf 1144037459983581280) (lf 10805829783) (lf 10805829783)) (node (lf 14295834821) (lf 116561118134336) (lf 14295834821) (lf 14295834821)) (node (lf 1013431976446263456) (lf 7969849205141493235732) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 8781695123058330501190) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (node (lf 10920940892388331929636) (lf 9371972895929856196636) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 1026940568519524438) (lf 5436465227) (lf 5436465227)) (node (lf 66527500754985) (lf 8191264180520473935898) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 118759604838488) (lf 119311307530437) (lf 119311307530437)) (node (lf 974947) (lf 936849888569327652) (lf 974947) (lf 974947))) (node (node (lf 85231410240267290920763402) (lf 954865381221548043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117051) (lf 8265006138411358617658) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321755) (lf 7305766414088694906892) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847))) (node (node (lf 10625612834976808796176) (lf 1144050654123114616) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687948871) (lf 8634103152771341254720) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007363) (lf 828747003898052630) (lf 15504007363) (lf 15504007363)) (lf 3244331))) (node (node (node (lf 106507) (lf 3178845) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 11543085096) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 16643981398) (lf 16040714443) (lf 16040714443)) (node (lf 136355080077512) (lf 8560036935707285307424) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5570224147) (lf 85771235426332) (lf 5570224147) (lf 5570224147)) (node (lf 105564995944592) (lf 8633941012189639344172) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151174) (lf 7674512144379207122956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 891813892429758502) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521691) (lf 1053952273296474184) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575609) (lf 1026922976333447226) (lf 12953575609) (lf 12953575609)) (node (lf 105785658228184424664186910) (lf 7305586274501646270484) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3326221) (lf 1071975470918910040) (lf 3326221) (lf 3326221))) (node (node (lf 8265006124671624773776) (lf 8486276978811053899804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 9150539933640156676168) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134568226422340206628) (lf 936849887629803542) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3506485)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 109961632350236) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270277) (lf 136352864600136) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 828750302701420570) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 3539303) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 954873077803057192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 8634112177562782056544) (lf 1728595) (lf 1728595)) (node (lf 1071985919098699946) (lf 7674737335355692335136) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108525670533) (lf 1144000076588236828) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414197357163397146) (lf 9371900847131911159852) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 16711885013) (lf 828750301761896460) (lf 16711885013) (lf 16711885013)) (node (lf 136905708339384) (lf 855785095679164458) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1302559) (lf 139647305891926) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 9371999934020294885434) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332689952801) (lf 7305658332095684329492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 7969930296323065118788) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 8412697168098940895260) (lf 6912548903) (lf 6912548903)) (node (lf 8634058124478159274122) (lf 8486529211176512684116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143297191) (lf 7453277323980437848090) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 3424627) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 136354877866086) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 7010528450110397169700) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1515669) (lf 94567328825388) (lf 1515669) (lf 1515669)) (node (lf 4362592315) (lf 8486529189186280128556) (lf 4362592315) (lf 4362592315)) (node (lf 104576584825608357357895706) (lf 7453250294686092181516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902398014) (lf 7969849220534656024624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095707) (lf 15435874315) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 1008911876090413120) (lf 15369674949) (lf 15369674949)) (node (lf 1859683) (lf 7969876226739257507860) (lf 1859683) (lf 1859683)) (node (lf 3260709) (lf 8560289168072744091736) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 9150638988642703196188) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1026943867054456918) (lf 5302214727) (lf 5302214727)) (node (lf 57731139051561) (lf 8560262112390119358490) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 7822257251347178405932) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761551708308) (lf 5534689831825006821388) (lf 118761551708308) (lf 118761551708308)) (node (lf 811091) (lf 1071957877390688292) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 1035930178205564986) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866527) (lf 105565599039546) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 7969876222341210996748) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 936857586492899398) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954589) (lf 1008892084880736284) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 126456722931776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 8560009908611962896406) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 954865381221548072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 123159932829786) (lf 1712209) (lf 1712209)) (node (lf 61030211084331) (lf 7674638256163890004000) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14161191059) (lf 900805696709787676) (lf 14161191059) (lf 14161191059)) (node (lf 2523172) (lf 7822320301741961707564) (lf 2523172) (lf 2523172)) (node (lf 66526426882133) (lf 8781316788803793485836) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040503) (lf 999900283486847014) (lf 1040503) (lf 1040503))) (node (node (lf 51129505521685) (lf 116554004594699) (lf 51129505521685) (lf 51129505521685)) (node (lf 869299194036617376) (lf 8634058113476532584506) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862875) (lf 6272586620770541846548) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 7674728344649111994430) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 7084387479601361141788) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 13422477384) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425509) (lf 7305766419586253045782) (lf 128108474425509) (lf 128108474425509)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 6778298373) (lf 8412670146501176623132) (lf 6778298373) (lf 6778298373)) (node (lf 15638077641) (lf 1026937269984608340) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777123) (lf 6272631660065350516762) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385035) (lf 3391851) (lf 385035) (lf 385035)) (node (lf 11611234445) (lf 116554004594728) (lf 11611234445) (lf 11611234445)) (node (lf 6107619411) (lf 136354475212896) (lf 6107619411) (lf 6107619411)) (node (lf 1639370194860933164) (lf 8560226086891635212320) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10256777031044682629126) (lf 5771689995) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 11543429164) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 7969714092754625363980) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 1044936280029069354) (lf 1040507) (lf 1040507))) (node (node (lf 6375612447) (lf 14630469643) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 7822320312737077985344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738600517664) (lf 7674638249566820237332) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375389) (lf 8781623064364780814404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 126455515504802) (lf 8486511165991677591580) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027366541) (lf 126458065109076) (lf 14027366541) (lf 14027366541)) (node (lf 9076843046387410583718) (lf 936849887898239002) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1117015860944044072) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 9372063010803357253738) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452463) (lf 7305703376888051138596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1777825) (lf 1053936880133685292) (lf 1777825) (lf 1777825)) (node (lf 8523358271) (lf 126455380754476) (lf 8523358271) (lf 8523358271)) (node (lf 122610245066907) (lf 7453277316283856453644) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 7969930285327948841008) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966841503) (lf 15704342535) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 8412697187890150195264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 7674755343157132083220) (lf 7181492323) (lf 7181492323)) (lf 3260711))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 9372062967922403770396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 136904835916005) (lf 7305649331493499338784) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 3359103) (lf 11879587985) (lf 11879587985)) (node (lf 35737416572945) (lf 8633913990591875072044) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106587207) (lf 6124985642184786214924) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 8191291207615796346916) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 1144016568389681163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751483038) (lf 9371846811632964010042) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690034775) (lf 8560181039900245147660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 972888582535184458) (lf 3514795) (lf 3514795))) (node (node (lf 12953329821) (lf 10469310492) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177416278210) (lf 136352327729216) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 59930162520133) (lf 7305658333195195957270) (lf 59930162520133) (lf 59930162520133)) (lf 3211569))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 12482723880) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252492816) (lf 9150612001129799385178) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 109412288176133265261609034) (lf 882806692772347936) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12013756563) (lf 85767678558219) (lf 12013756563) (lf 12013756563)) (node (lf 4228177943) (lf 8486403088396713525292) (lf 4228177943) (lf 4228177943)) (node (lf 53332287332425) (lf 7674521151578461880332) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114800375) (lf 8191210143922015158310) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164982626875768844) (lf 1008922874092453972) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5570601027) (lf 8634085135074296856634) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612367) (lf 7674539170375017906196) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 8191246185913173721150) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 8633913981795782049820) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098593321030) (lf 8412724213885960978504) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1044961022799544484) (lf 7674728322658879438870) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 9371900838335818137628) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 8412697198885266473044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777095) (lf 7453232287984164061210) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647199) (lf 3162479) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1035944469373550632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 126459138850916) (lf 6107586579) (lf 6107586579)) (node (lf 69826438324303) (lf 8781695102167609573408) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1319063) (lf 327691) (lf 1319063) (lf 1319063)) (node (lf 1581243) (lf 119858310889516) (lf 1581243) (lf 1581243)) (node (lf 51133398278219) (lf 7969732107153134878732) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007725) (lf 855785096081817648) (lf 1007725) (lf 1007725))) (node (node (lf 4228112407) (lf 1026943869671735392) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 9371846814931498893376) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179297) (lf 972878684514615316) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 8560262136579375169606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 8486529180390187106332) (lf 26940786663461) (lf 26940786663461)) (node (lf 13960298636) (lf 9371999948313946046548) (lf 13960298636) (lf 13960298636)) (node (lf 66527500755045) (lf 8191237158922709663770) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1144039658134208552) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731908) (lf 1044925281758674980) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144045712696787118) (lf 8560081973902582349860) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269787) (lf 1144008871808172043) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 136350985551916) (lf 8523341883) (lf 8523341883)) (node (lf 122060489244826) (lf 936849886958714892) (lf 122060489244826) (lf 122060489244826)) (node (lf 140203706269886) (lf 972881985465417790) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 53330676293663) (lf 1144042957541720170) (lf 53330676293663) (lf 53330676293663)) (node (lf 47834058006599) (lf 123158187999296) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772459235) (lf 8781587009179482718228) (lf 15772459235) (lf 15772459235)) (lf 3457321))) (node (node (node (lf 1646725) (lf 3391835) (lf 1646725) (lf 1646725)) (node (lf 102815948431523) (lf 1008900880973791272) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 1144039658134208598) (lf 14966989007) (lf 14966989007)) (node (lf 1117020816129425608) (lf 828753601639006240) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 864785692227010604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 7010429357724455305228) (lf 52232641470487) (lf 52232641470487)) (node (lf 135255098540210) (lf 828759099599880230) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618172539877081226) (lf 12885426187) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 8634031091878768312378) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701903) (lf 8560262104693537964044) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 1044949475108126800) (lf 3195149) (lf 3195149))) (node (node (lf 12953329809) (lf 7822194192156302082076) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 59930430971941) (lf 7305703369191469744150) (lf 59930430971941) (lf 59930430971941)) (lf 3375413))) (node (node (node (lf 9887652990688889487364) (lf 3375461) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 981890277923356712) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 9150639022727563657306) (lf 14027448521) (lf 14027448521)) (node (lf 109412288176132714901618730) (lf 1044936279357980704) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1946329107) (lf 1008892084880637963) (lf 1946329107) (lf 1946329107)) (node (lf 170432221462550) (lf 9371846803936382615596) (lf 170432221462550) (lf 170432221462550)) (node (lf 12691792317210438565960) (lf 6272586616372495335436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2039929) (lf 8191246172719034187814) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 14228217940) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8634103149472806371386) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479582) (lf 7010483405318030360596) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162391) (lf 8191291221909447508030) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 864776896133988380) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616135) (lf 8560181045397803286550) (lf 61029942616135) (lf 61029942616135)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 3020202019) (lf 9371810766343270563868) (lf 3020202019) (lf 3020202019)) (node (lf 15638012103) (lf 9371981927318366765128) (lf 15638012103) (lf 15638012103)) (node (lf 65428391780423) (lf 8781623039076013375510) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 10537246853) (lf 3539301) (lf 10537246853) (lf 10537246853)) (node (lf 11068262641749675245580) (lf 12885426216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 125359358771296) (lf 15101206673) (lf 15101206673)) (node (lf 130857656139946) (lf 7305793446681575456800) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14295408787) (lf 10469212171) (lf 14295408787) (lf 14295408787)) (node (lf 1414197357364863018) (lf 8486457131592242069548) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 15101272277) (lf 7674539165976971395084) (lf 15101272277) (lf 15101272277)) (node (lf 136905775456441) (lf 828759099868315690) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805813389) (lf 128652189450326) (lf 10805813389) (lf 10805813389)) (node (lf 15235375299) (lf 9371981919621785370682) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 7969732111551181389844) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326231) (lf 7674737355146901635140) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3490121) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 1116978477548617756) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772246211) (lf 8486511196778003169364) (lf 15772246211) (lf 15772246211)) (node (lf 131407143526567) (lf 7674611231267590848538) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 123151745466408) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 9372063007504822370404) (lf 14698569923) (lf 14698569923)) (node (lf 110621361574202983892762670) (lf 8560036937906308562980) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1319061) (lf 864785690750451723) (lf 1319061) (lf 1319061)) (node (lf 1417373) (lf 123156845821996) (lf 1417373) (lf 1417373)) (node (lf 50033349713947) (lf 7969741114352389636108) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826438225983) (lf 999900284157935664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112095) (lf 15301640199) (lf 12819112095) (lf 12819112095)) (node (lf 15369576645) (lf 9150539929242110165056) (lf 15369576645) (lf 15369576645)) (node (lf 123709958062240) (lf 8560145015501272629268) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326241) (lf 8560262142076933308496) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (node (lf 1333122667058085924) (lf 126454307012636) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5436465223) (lf 1053962166686400598) (lf 5436465223) (lf 5436465223)) (node (lf 57731273269289) (lf 8560199061995336056858) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187981) (lf 3375485) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 17046683688) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 127555697860712) (lf 119311307530389) (lf 119311307530389)) (node (lf 974931) (lf 972878685588357156) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 102260353220619) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 8412580091001303466042) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241869909) (lf 7674701295563557027852) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884652048) (lf 774704900767809564) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 125357211287616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 7305631311597431685142) (lf 15504007331) (lf 15504007331)) (lf 3260715))) (node (node (node (lf 221195) (lf 3293533) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 1116987273641295912) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 17046683734) (lf 14966972615) (lf 14966972615)) (node (lf 1925227) (lf 828755800662294560) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 774704900767711243) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 105564659515436) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 909828290939273254) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 13422362631) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575585) (lf 12482953274) (lf 12953575585) (lf 12953575585)) (node (lf 105785658228184424664121374) (lf 7674521155976508391444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 1044957171689521246) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 1008916274136924232) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134550210374361710628) (lf 972878684648833046) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3522869)))) (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 6778331173) (lf 9150485866255372320796) (lf 6778331173) (lf 6778331173)) (node (lf 15638012101) (lf 139651399532616) (lf 15638012101) (lf 15638012101)) (node (lf 108203214755541699262988326) (lf 7010483408616565243930) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139275) (lf 3228009) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 109956934729768) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 126458870415456) (lf 5839167571) (lf 5839167571)) (node (lf 7315742821) (lf 7969885240535582031904) (lf 7315742821) (lf 7315742821))) (node (node (lf 954848892909928580) (lf 105557411561483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325099) (lf 1008900880974135340) (lf 12819325099) (lf 12819325099)) (node (lf 136904298930377) (lf 7010483400919983849484) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708208312) (lf 909828291207708714) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214846491) (lf 1008926169741606923) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 136351925076026) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555735073) (lf 7674593213570546450452) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277083) (lf 8560226106682844512324) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 119857237147676) (lf 6912598055) (lf 6912598055)) (node (lf 14027415749) (lf 8634103163766457532500) (lf 14027415749) (lf 14027415749)) (node (lf 9076870068535266394310) (lf 7969786158045244817434) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695883) (lf 3506547) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 14630469672) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 139653412798566) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203773485263) (lf 8560054952304818077732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1777813) (lf 981879282806915083) (lf 1777813) (lf 1777813)) (node (lf 69823350956091) (lf 125355869110316) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584816600607743361050) (lf 8560054939110678544396) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310388959) (lf 8560145030894435418160) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 15436177510) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1026926274868330560) (lf 14295801989) (lf 14295801989)) (node (lf 6913040483) (lf 8560172037099036901396) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 8781695136252470034526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 58826892337187) (lf 9371999917527620468764) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 1035951066443415638) (lf 6375989323) (lf 6375989323)) (node (lf 66527500509225) (lf 6272631663363885400096) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1319057) (lf 3473789) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 8043618180232095678508) (lf 35737416622121) (lf 35737416622121)) (node (lf 972894631594852500) (lf 5682263784414951669772) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1666398940256026706) (lf 8560145024297365651492) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 120409073885339) (lf 12482723851) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 9150449853951027707962) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820701) (lf 7453376395475658784780) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 972886383511928902) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 1026906483658653724) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 9371981922920320254016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430972003) (lf 6272631657866327261206) (lf 59930430972003) (lf 59930430972003)) (lf 3457325))) (node (node (node (lf 1269899) (lf 3342687) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 102260353220648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412361) (lf 9150593986731289870426) (lf 53331750412361) (lf 53331750412361)) (node (lf 59930565173291) (lf 7969786161343779700768) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10403111059) (lf 954848888546885639) (lf 10403111059) (lf 10403111059)) (node (lf 2523156) (lf 900814489246040108) (lf 2523156) (lf 2523156)) (node (lf 53332287348809) (lf 5682272791614206427148) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 1044936279760633894) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164982626875818004) (lf 116557561380948) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 119859250413626) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 828747003763834900) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 7969876249829001691198) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 7822257242551085383708) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 1117002666804428872) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474179749) (lf 7969849206241004863510) (lf 128108474179749) (lf 128108474179749)) (lf 3473719)))) (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 8486457122796149047324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 1035944469373567060) (lf 15638143177) (lf 15638143177)) (node (lf 128108608643271) (lf 6493992588950267789338) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647179) (lf 3457387) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 981901273039798312) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 139653010145376) (lf 5839151171) (lf 5839151171)) (node (lf 1957999) (lf 8191327234213792120864) (lf 1957999) (lf 1957999))) (node (node (lf 10604437650) (lf 123151745089547) (lf 10604437650) (lf 10604437650)) (node (lf 105015911276699) (lf 8265123224305089069100) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454554312) (lf 6272631652368769122316) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007723) (lf 1071957877793341482) (lf 1007723) (lf 1007723))) (node (node (lf 2080595991) (lf 14630871130) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 900825484362317888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600452128) (lf 7969786154746709934100) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391773) (lf 7969930297422576746566) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 2483134469) (lf 2483134469)) (node (lf 15436406946) (lf 123155772080156) (lf 15436406946) (lf 15436406946)) (node (lf 13960298692) (lf 9371981933915436531796) (lf 13960298692) (lf 13960298692)) (node (lf 9076870068535266164902) (lf 999900282681540634) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927837191354318986) (lf 3408249) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702695) (lf 1035953265466703912) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076821) (lf 139654620758136) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144045712696983758) (lf 7674638258362913259556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14564139169) (lf 11543085067) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956063) (lf 9371981911925203976236) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 7969786150348663422988) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271902) (lf 8560262124484747264048) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8191210140627843104918) (lf 15704342539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 7969930269934786052116) (lf 7181459523) (lf 7181459523)) (lf 3309863))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 837764092583575592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1035953265466703958) (lf 7449862223) (lf 7449862223)) (node (lf 128108608659657) (lf 7674584212968361459744) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14027071633) (lf 3383707) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 102266124582956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 6272559594774731063308) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 8560262117887677497380) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 954868679756480523) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287591070) (lf 954865381355978810) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701915) (lf 8191264172823892541452) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 1044946176573243466) (lf 3547567) (lf 3547567))) (node (node (lf 15100813469) (lf 1144000075715117084) (lf 15100813469) (lf 15100813469)) (node (lf 126457260597442) (lf 139650862661696) (lf 126457260597442) (lf 126457260597442)) (node (lf 59930162520101) (lf 7674593214670058078230) (lf 59930162520101) (lf 59930162520101)) (lf 3244337))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 1116994970222805032) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076880) (lf 9371972930014716657754) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 109412288176133265261609002) (lf 891813892027105312) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14161240211) (lf 85771235803164) (lf 14161240211) (lf 14161240211)) (node (lf 170428463366166) (lf 8633977040986658373676) (lf 170428463366166) (lf 170428463366166)) (node (lf 66526963769429) (lf 7969669056758351577100) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 8560145025396877279270) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 1053958870366240852) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 123157785346106) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 7969687075554907602964) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227925) (lf 8560181067388035842110) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 102265050841116) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 8634085142770878251080) (lf 114912455614661) (lf 114912455614661)) (node (lf 125909249589412) (lf 7969876227838769135638) (lf 125909249589412) (lf 125909249589412)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 981870486714236956) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094792527882) (lf 8634058127770183745620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407277777063) (lf 6494019610548032061466) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647215) (lf 3244399) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1053958868151468072) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 9371981942711529554020) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826438291535) (lf 6272640672762163413028) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416458903) (lf 1138728) (lf 12416458903) (lf 12416458903)) (node (lf 1532077) (lf 9371927868729675431980) (lf 1532077) (lf 1532077)) (node (lf 51133398278171) (lf 8560027917512914272268) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007709) (lf 882806693846089776) (lf 1007709) (lf 1007709))) (node (node (lf 6375596055) (lf 1053965467436007520) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 954868679890862144) (lf 14295802051) (lf 14295802051)) (node (lf 123710025113761) (lf 999900282278887444) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 8781623065464292442182) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 8634103132980131954716) (lf 57727112241189) (lf 57727112241189)) (node (lf 13557596300) (lf 136353669906516) (lf 13557596300) (lf 13557596300)) (node (lf 57731273498697) (lf 7453376403172240179226) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 15435874344) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731860) (lf 101166210834470) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144045712428351662) (lf 855785095276511268) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 32437673631771) (lf 1144008872681259052) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 139649520484396) (lf 8523341871) (lf 8523341871)) (node (lf 122060489179290) (lf 972878683977744396) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162371) (lf 999903583229689918) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732817) (lf 16643981323) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630151028807) (lf 9150593972437638709312) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 8560262109091584475156) (lf 15369789635) (lf 15369789635)) (lf 3522857))) (node (node (node (lf 1646737) (lf 3440987) (lf 1646737) (lf 1646737)) (node (lf 129204227498147) (lf 1026915279751708712) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 15435874390) (lf 16040730831) (lf 16040730831)) (node (lf 136355080093924) (lf 7305658338692754096160) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 8043645201829859950636) (lf 105564995961004) (lf 105564995961004)) (node (lf 47834326425623) (lf 7231790286609372577804) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 7969786164642314584102) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 12886040640) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 116560715481146) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451415) (lf 8781623033578455236620) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 1071971072872398928) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 774704903586414620) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139018789) (lf 7674638250666331865110) (lf 57731139018789) (lf 57731139018789)) (lf 3391797))) (node (node (node (lf 9887652997286160605194) (lf 3391845) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941055082509) (lf 1008911876090232872) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206735) (lf 136354072559706) (lf 15101206735) (lf 15101206735)) (node (lf 131407411962059) (lf 7305766425083811184672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5704425491) (lf 1026906483658555403) (lf 5704425491) (lf 5704425491)) (node (lf 16711688377) (lf 954857684774584364) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601495457864) (lf 6493947545257412608012) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1693419988264484952) (lf 7969930279830390702118) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10537361557) (lf 1144030862041055243) (lf 10537361557) (lf 10537361557)) (node (lf 13624729795) (lf 125356808634426) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 7674566191972782178324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 8191327250706466537534) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 8265006121918684200988) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 8634103157169387765832) (lf 119311039013063) (lf 119311039013063)) (node (lf 61029942616103) (lf 8781541974282720559126) (lf 61029942616103) (lf 61029942616103)) (lf 3309887))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 548869) (lf 548869)) (node (lf 6778298403) (lf 7822320292945868685340) (lf 6778298403) (lf 6778298403)) (node (lf 14027399365) (lf 128656283091016) (lf 14027399365) (lf 14027399365)) (node (lf 61029808136231) (lf 6125039693076896153626) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11610988677) (lf 3424615) (lf 11610988677) (lf 11610988677)) (node (lf 11068532859376786292772) (lf 1116998268757737512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085524113) (lf 9150612004428334268512) (lf 123709085524113) (lf 123709085524113)) (node (lf 130857655943338) (lf 7674728328156437577760) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14295474325) (lf 10470121500) (lf 14295474325) (lf 14295474325)) (node (lf 1414197357364863002) (lf 8634031084182186917932) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 136903762026697) (lf 7969687071156861091852) (lf 136903762026697) (lf 136903762026697)) (node (lf 136904835801273) (lf 7010555475006696325162) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312397) (lf 704523) (lf 10537312397) (lf 10537312397)) (node (lf 8338874188302428700867) (lf 128655343566906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 8560027921910960783380) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 7969885260326791331908) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1144000075715493916) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 123159530176596) (lf 15772377291) (lf 15772377291)) (node (lf 135805726941383) (lf 8191120065332397817882) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 704552) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 128658296356966) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485287) (lf 8781397866791225835556) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12416458901) (lf 954857684640038923) (lf 12416458901) (lf 12416458901)) (node (lf 105565599924380) (lf 9150593961442522431532) (lf 105565599924380) (lf 105565599924380)) (node (lf 104576584825608357357961290) (lf 8560036924712169029644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 1044936280431722544) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966595743) (lf 15301640203) (lf 14966595743) (lf 14966595743)) (node (lf 13490495621) (lf 9371900858127027437632) (lf 13490495621) (lf 13490495621)) (node (lf 123709957996704) (lf 7305793440084505690132) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178789) (lf 8781623070961850581072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667527872548) (lf 9371981903129110954012) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 6376005711) (lf 14630469718) (lf 6376005711) (lf 6376005711)) (node (lf 66527500738633) (lf 7969930273233320935450) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 1144050653250650152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 130854232744046) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007715) (lf 999900283352629284) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897410068490) (lf 981886979388424203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 8486367067296275890234) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241869853) (lf 7969849200743446724620) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 972885284000301124) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225552) (lf 954848888546983964) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 9150611986836148224064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 7674566193072293806102) (lf 15772442819) (lf 15772442819)) (lf 3309867))) (node (node (node (lf 352267) (lf 3211615) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 1144008871808172072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 1144050653250650198) (lf 16040714439) (lf 16040714439)) (node (lf 61030211084387) (lf 828759099197227040) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 10403094675) (lf 837755296490422283) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9150449846254446313516) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 8191020978444014092300) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 936849888703545382) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237069845) (lf 13422362635) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691389105) (lf 1116994970223034426) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424395685918) (lf 7969669061156398088212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 1071984267011932264) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 94568469331996) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 1026930672914841672) (lf 57730333745223) (lf 57730333745223)) (node (lf 13134568224772871192612) (lf 1044936278686892054) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359031)))) (node (node (node (node (lf 286731) (lf 3195205) (lf 286731) (lf 286731)) (node (lf 3020201989) (lf 954848888681562140) (lf 3020201989) (lf 3020201989)) (node (lf 128107668971721) (lf 981901273039814740) (lf 128107668971721) (lf 128107668971721)) (node (lf 108203214782563847118569510) (lf 7453205266386399789082) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 139271) (lf 3309929) (lf 139271) (lf 139271)) (node (lf 11611234469) (lf 1035937872303685672) (lf 11611234469) (lf 11611234469)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 7315742765) (lf 8560181050895361425440) (lf 7315742765) (lf 7315742765))) (node (node (lf 1237015) (lf 116553870016523) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 1026915279752052780) (lf 12819325083) (lf 12819325083)) (node (lf 15101272265) (lf 7305631306099873546252) (lf 15101272265) (lf 15101272265)) (node (lf 1121531562716496056) (lf 936849888971980842) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214846487) (lf 1008926172627337306) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910847266882) (lf 139650460008506) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 53332287299617) (lf 7969741118750436147220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293467) (lf 8191327254005001420868) (lf 3293467) (lf 3293467)))) (node (node (node (lf 873787397950750852) (lf 3178833) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 88859811084653856798556166) (lf 9150566931048665137180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 125358553464916) (lf 14027415693) (lf 14027415693)) (node (lf 9076870068535266394278) (lf 855785094605422618) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433759) (lf 3539315) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1026943867054456872) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 136355146301546) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773485231) (lf 828759099465662500) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14564139157) (lf 1035922481624170540) (lf 14564139157) (lf 14564139157)) (node (lf 4362592303) (lf 9150611975841031946284) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825607806998102042) (lf 828759097855049740) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388927) (lf 7969876242132420296752) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819095703) (lf 1117019160754192486) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 12885606464) (lf 15369543813) (lf 15369543813)) (node (lf 7181475939) (lf 7674737328758622568468) (lf 7181475939) (lf 7181475939)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 136349911810076) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1053965465221333078) (lf 7449731147) (lf 7449731147)) (node (lf 13282196222757368004680) (lf 6493992592248802672672) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1450129) (lf 3506557) (lf 1450129) (lf 1450129)) (node (lf 35737416605737) (lf 8264979109117012951084) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112082825364) (lf 5903624713299868942348) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023651) (lf 7969885242734605287460) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 12483387450) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019871287689390) (lf 8486403096093294919738) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 12839366271999406669852) (lf 7674737324360576057356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326211) (lf 1044943977549987910) (lf 3326211) (lf 3326211))) (node (node (lf 15100813471) (lf 1035913683047612444) (lf 15100813471) (lf 15100813471)) (node (lf 127007486189767) (lf 128655746220096) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139264581) (lf 6493992586751244533782) (lf 57731139264581) (lf 57731139264581)) (lf 3522861))) (node (node (node (lf 1400971) (lf 3375457) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 1026922976333217832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 8634103167064992415834) (lf 53331750363153) (lf 53331750363153)) (node (lf 61030076801099) (lf 8560081971703559094304) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013723795) (lf 954848888546885643) (lf 12013723795) (lf 12013723795)) (node (lf 20669825044) (lf 8043681230626878980140) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769431) (lf 7305586270103599759372) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 1071957877524906022) (lf 974951) (lf 974951))) (node (node (lf 10478164982626875817996) (lf 981901273039798283) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 9371927876426256826426) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 7010456383720266088468) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 7674737351848366751806) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 8264979100320919928860) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 8412697192288196706376) (lf 57730333810761) (lf 57730333810761)) (node (lf 127558718603460) (lf 8191210135125922136086) (lf 127558718603460) (lf 127558718603460)) (lf 3522871)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 8634031075386093895708) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769540) (lf 14227783764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608643239) (lf 7453223280784909303834) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385031) (lf 3178861) (lf 385031) (lf 385031)) (node (lf 11879686285) (lf 1008922871206674472) (lf 11879686285) (lf 11879686285)) (node (lf 5839151123) (lf 9372063005305799114848) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324327) (lf 8560262115688654241824) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1237141) (lf 125351036780555) (lf 1237141) (lf 1237141)) (node (lf 105015911211163) (lf 8486484153190006341676) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 6493992581253686394892) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 7969930282029413957674) (lf 1007707) (lf 1007707))) (node (node (lf 4228112411) (lf 1144034160575987723) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910645915652) (lf 8265042170506912530496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12986944727638820388896) (lf 8560081965106489327636) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440925) (lf 8560226107782356140102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 15436464295) (lf 9150593952646429409308) (lf 15436464295) (lf 15436464295)) (node (lf 114362766885004) (lf 128657088397396) (lf 114362766885004) (lf 114362766885004)) (node (lf 9076870067985174806694) (lf 1044936278955327514) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 15301640232) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 792723702625468452) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 7969786163542802956324) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1777849) (lf 11543863340) (lf 1777849) (lf 1777849)) (node (lf 4228341807) (lf 128654404042796) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 8560081960708442816524) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271870) (lf 891817192172601406) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1318945) (lf 15704612970) (lf 1318945) (lf 1318945)) (node (lf 43435608825923) (lf 8412724209487914467392) (lf 43435608825923) (lf 43435608825923)) (node (lf 7181459491) (lf 8191291198819703324692) (lf 7181459491) (lf 7181459491)) (lf 3326247))) (node (node (node (lf 581639) (lf 3342681) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 864785690750451752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1053967664244621398) (lf 14027448523) (lf 14027448523)) (node (lf 136904835915977) (lf 7969732118148251156512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027202705) (lf 3408255) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 9371783753541599313964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 6493920523659648335884) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 8781623046772594769956) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 981890277923356683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1144019321196232862) (lf 8265096210403906191418) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690001999) (lf 7969930265536739541004) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 972891881070067792) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 6862963500321660567580) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663258823) (lf 9372062987713613070400) (lf 126457663258823) (lf 126457663258823)) (node (lf 55531981545509) (lf 828755799991205910) (lf 55531981545509) (lf 55531981545509)) (lf 3309873))) (node (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1144016568389681192) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 126458467762266) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 109412288176133265261412394) (lf 936849888300892192) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7748434236364146507923) (lf 981870486713761803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170432221659174) (lf 109962706092076) (lf 170432221659174) (lf 170432221659174)) (node (lf 66526426865737) (lf 6051225687487578062860) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 8781505954281794551846) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223397517) (lf 14227767303) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570617411) (lf 9150593969139103825978) (lf 5570617411) (lf 5570617411)) (node (lf 1144037465621479630) (lf 6272613642368306118676) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277077) (lf 8781541996272953114686) (lf 3277077) (lf 3277077))) (node (node (lf 12013854883) (lf 9371783744745506291740) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 123158724870216) (lf 119310502125765) (lf 119310502125765)) (node (lf 127558718357668) (lf 7674737329858134196246) (lf 127558718357668) (lf 127558718357668)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 1008892084881113116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 119860995244116) (lf 14698537163) (lf 14698537163)) (node (lf 135805324288199) (lf 828755800259641370) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 14227767336) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 128658162139236) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 6494001601647080685604) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1515671) (lf 136348770959400) (lf 1515671) (lf 1515671)) (node (lf 1532061) (lf 8412724198492798189612) (lf 1532061) (lf 1532061)) (node (lf 51133398212635) (lf 828753600296828940) (lf 51133398212635) (lf 51133398212635)) (node (lf 893021) (lf 891813893100847152) (lf 893021) (lf 893021))) (node (node (lf 6375858207) (lf 15033171979) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 8265096213702441074752) (lf 15369543875) (lf 15369543875)) (node (lf 123709622460577) (lf 1044936278552674324) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211553) (lf 8560289158177139441734) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3391829) (lf 1155205) (lf 1155205)) (node (lf 57727649128487) (lf 125354795368476) (lf 57727649128487) (lf 57727649128487)) (node (lf 13960249484) (lf 139652204838996) (lf 13960249484) (lf 13960249484)) (node (lf 57731273498665) (lf 7969885237237047148570) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604689) (lf 3539321) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 15704342568) (lf 16040452267) (lf 16040452267)) (node (lf 12544200348022960848916) (lf 972874284790382640) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9372022478413690945710) (lf 882806693040783396) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029859676187) (lf 864793387331960843) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 7379562422871689527354) (lf 8523341855) (lf 8523341855)) (node (lf 120410617757850) (lf 1044936278015803404) (lf 120410617757850) (lf 120410617757850)) (node (lf 3187075) (lf 1044939579503476798) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293661) (lf 16644137080) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 9371954901322555981888) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 8781695095570539806740) (lf 15369789603) (lf 15369789603)) (lf 3162411))) (node (node (node (lf 13422952580) (lf 3490139) (lf 13422952580) (lf 13422952580)) (node (lf 129205167038635) (lf 1035922479140667432) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 1144040757645852758) (lf 13893198023) (lf 13893198023)) (node (lf 128108541542600) (lf 7674593220167616217120) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409680) (lf 8265006130714777223212) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 7305577262904345001996) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 855785095410728998) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 1116998270033264704) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 9371900854828492554298) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364418591) (lf 8781695091172493295628) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260685) (lf 999917876880851032) (lf 3260685) (lf 3260685))) (node (node (lf 15101075617) (lf 8043555121041219354652) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 8486457146985404858440) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930162274341) (lf 7969786155846221561878) (lf 59930162274341) (lf 59930162274341)) (lf 3424565))) (node (node (node (lf 9887652997285959254020) (lf 3424613) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 1026926274868150312) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573321) (lf 139652607492186) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407411962027) (lf 7674701306558673305632) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5704491029) (lf 1026906486276390940) (lf 5704491029) (lf 5704491029)) (node (lf 16644571321) (lf 8043735273822407524396) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987481672) (lf 828747003226963980) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 206716307161192) (lf 8560289140584953397286) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10537361549) (lf 119856096297046) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621381278) (lf 7969714097152671875092) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227927) (lf 8560262132181328658494) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 8412580074508629049372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 125357748158536) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 7969930271034297679894) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p35837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ee06b8459016944e606b913788b602d289ac029022944ce852807a93d70ccc4f54777913e1dda898c35b038544be01490d0a25b035c894512b903220a64618828a25301bc15980b48faf027c3eb8112885701c42155127957a449655f86971589448e039843aa2430ad405a511f88b6160288ec66f1f95446e3788fcaa0bb027c82e8764a233029c1705117858a1aea88ac2bf0d751dbe3b7809ea227028c05782dea2230cac0e1510f8eca027a83fd07f045d22a646488a90d9944361fe8488a2170d6c16c51098b1611da883c35905c144163bf878aa113006404f90890e811f1e43587c6a20702cc24451018b16111c7ee50ff905e11da408c8b1102120863ff8820a1fb0d9c17050a5a14a027a87dc049052243e60f7821a8ecf1d9c04f508b8606027c84581429fbb027c23b8fdd0ec943de86a8360a1eb032416d425186060942879c5430926154c29450f18aa63222877c2b706a5438e05790e2a1db019c12850eb859e0d82874c32d06b9439e46b87f391921fca872c77f0f41438e05182e0a1c3034c17050df90721ffc3b150dd88b2436e1bc83d08ec31f1c4358760a1b30ad417050af80d6032414a90aea1af077c2d450d5916e2012869c29505bd434615a8230a19f1bfc866c721116a232446350cb8fc21eee45287baa19303e417647538ea62112863c2b520e9431680c8592a1871b7c37f50c191ae216e464885aa0a71b9437f82f7047e0d7245bc8b9116d1db63b6809e907f232441f47f186ba414c3f8472b8dd2156439550bf83560d5a7e7cfcf0e41418619d83068303031c0c048d391aa234c83050bd88ba02d2850c0c521411f06129809f21121f023dfc8c10f7d42ee01f906a8f6322c43d850b98186027a85bc2eb207e0c1a85ac8d50fe142ce17590b1a0be1bfa3e9c7c10fa60b523adc8c30eb5421683e82d49f971b343908fcb114d1d5e3ab872a90f71b34842887aa15f0124045509d80ce01540f5909d04a61ebc856c8c30f8142ae02a909ca15306340b090a7813e01e4852c76511821d62851c0bb04fa0b52850c06b007e022a3b4c769013d206e458881a8f6b1ed4435881ea13f1d3416a509d83d608ba84dc0431fdd42663ad87d391861f4a84bc071212b115c05a477f91621dfa3ebc77f11621da23a6c74d0fad41ee024821a830301ac0c0907a8ef723043bd474380a61d0a849c2c104611e3644f878ca1230834625508f8caa08823c4c8c30f1142362308580902f230440b508b8f12422646187668e7f1cfc3a3c79d0389055e03681568e87038404f87650ece1da439f87430e8e1e743c4877f038a05142a981128f031e0444f87b2a10f1e7c3b9c8c30ee5421646a88a6844b01bc1124ffd80e23ff2841c74d0f69420646b88939192224a83fc7b5013e1d343b64225857a09aa10ec21d003e08920adc06d01da056a83ec09f0fa223043b2507b808e022a83cc0a3014a0d5a83bc2c120eb07b4118507383da08ca838c6df0e523efc37e506f86f20f52836c021005a086a7ecc0451fb141ae062805e8eaf234c3ab88c5918a1c82834c06d02b53f0636f8fc086a311942d0434f86a202bc1a747ef874613223aac7550fdd40fe81f87f0a0cf07dc0fc86daa0cb141c831c6570e111d4e3a988bc82db05040b650618dbe410a818d0310fe1417e45a87dd91921f723a8c8b70ea220141ae505d8e7e416e4178472a0b31bb41df84e2a0af02cc2bf50478e42165482388c6a0ab07c401750538eae2002828c049043d413e375872aa09b0d7c17c904b90021f9e46a87e6a093164441f9047919221c2822c1bf06bd410e389872a8fbf1f7c1af875110094106469903f91aa1f6a81ec2ed20031c8480087dea07708ac17b48ab91561b3281cc797108322e4420485990b223543c950378de61cda81ac85f10ee1fe2819c8d510b140c646a88b2a05f07642d4502d8ea21fac17c502b89c620f4424c8d5109140a645c87dea04f07f415f8268a04b0af41335023857609a2810c3ab0869126e247849b203f0e4400c880d11821cf280ec4270869406e2c89019916e22e443950178dd60ccc17b501589d2404e24684baa02307bc1478266a01f11947f9500d80e2117c1be842a8f5b0b543d688c10fa1402e05180a70af1402640e861f913e1e0230ac3d30c2a187c36d500783620452802c5e920071c8443f90019172232a0f8c1f103e61b6a7ffc45f07a13ff6230842a9ff71bcc2bb4ff98e121bd41ec4ff796760c745c64ff588d202d27f9c1a70af13fc637a870e88eb110c23a4fef8826017a7f6c6f30e193fae2ce8fe988b612227f3c0af03c53f96331865f1fc71bd43864fe1819e017a7efc40d00bd3f76460882e9fb70ae435e457b86f20f4a2bbc57b016215da7e9c4591fa53f66068840700bd3f5e22c83ff07a53f5622c83ff07a13f4e1ff84889fa31c841ae88c71192200a7e7c8cb0ea21f7c1754fcd8a4e1c8442c8fcb91aa23127e4c2bf04d53f1e0fa82669f8b22d443ec8c910f93f0e2a1852888ff11fc24380b49f831bfc3948fbf91663ef646a88d29f7703d40aa4fb99f72309c2758c509f7313bc27a8c169f6f1b943804fb58942128c0174fb38d1e2afa7c0c71906560c12779cf811ee6181c779423983ea0aec11c4fb18a861c5c2a984930a4d2e5e7d884ef09e22e5a7d8cb9509f22eaa7d7c22b0485) (ReplayFast.packedGroup 6 0x21c42c8521f8752132290ec5bf005d486e2aa852aa433211490bc8bd0e01485642e9213908212f2908c6df0e010d4e15e8352a41f22d4380410b8216133a906c5bf0b7a00ba8f7c54b23dd482e24f8538a4131b4429c51ed8d9e17d286ac54523d9075e86a835e8397075c0e580b4a40f041c265520581fe05c2901c4eb0e01480627591f0a3ff225444c51fda16a1e4a8fdc25f0d0947e646290b5061547de86686fca3eb07bc13451f380d2019c33c51f1a19a1c028f7c06500c606fc0b746798b5e19e28f6c48f0a5942fe15e8317217d47ae02a881f1036420c3b4800f045d47a6034844f10ed479e03580c70169479600e821a87ef0de41fb83d0a317070c8c58076a34b03548d251e38eb620628f0c16900ed477e2e08682a3bb02ec01b88c6a3b714cc7dd51d98bf61a828ebc50f0b45475603b918b0389474e0678fdf808a3f7a0bac0e7034205d40a951d1817a00dc03d51cf82a6055c07a8538a39b035c16f51538b92454a8e5c5170af1189e22d857e8c4700ac07480eb07b2188c31386daa3931c8c2c051c787020dfc36d508b80ce0aa484551c5856e0d9c8db51c38bf20f528e0c45907a546fe14b8187214146f62478526a3771e343af8078a373160c24451b781ae0b828dac44710ed46ce051834ca36306bc05a51af86ce0b6a8d6c83908ed1d1e3bd8746a35716ec2f751a985720b6a8d3c5ad0bcd46962ce81e2a34706cc1a651a186060aa43c387bf233e004c12b519f8606065c0a1519d856e0b8289cc2b7036644e28cdc1b31fe923260f48253119208528ccc6bd0d76465e2e08688a32b0dbc1e2519381ca04528abc1af22ad46462fc83d2a31f00ac1e8518d838a01e48c5c75b0f3d46261178017078d461e23283d89feb0b147fa518588ca0f5a8c1c5bb0d1146063ba875ca2ff1dcc081517d86f245ee23283d0a2f320e423c5177a07e0c127f7c0d11fdd45d60168220a2e711641e8517185d61f74401835ca2df163c0e2516d8226187c3a4516b854217f48b4c7ad045d459e43b8746a2cb12dc08147d3817e1f4a8b1c1b30af1442e885834ca2c3040c8afc7770e9145762fc83d8a2b7119c2bd513390c61f6a887c73306a5442e1628734a2130dbc1e350b781660d3284ec049018e0a6483fc185011541c6399857ea0c31ccc1628354a09f400c2f347d3853e1f4a7e1c0e1031a1d643af87870f46050c0e1830106b20d327e0c5ed04392356390880906bd23462248472919f0bdc466c7e70fb5232e14f827303d21f4e3e9825291931ea43e147b58f6a0f1a3a1c1990e85231e03191329187015483f47578e261d5a24dc4990935094603382509183111c88448b98546442a458c7131f8122be153909c91571c6485b48a78e324182452c71320e1228e389904e8cf71c5433d46778e2a19da33cc7150cf119d638a86748ce71c54339452f8e2e14ba295c7170a55149e38b8526828701940a1407b80c601ea03fc06300fd094e0338252828b01940a2414780ca051a1e4c05707910f1e02b83c680ef018c03b441d80d210721e2c05707890f3602b83cc8797015c1e5422f80aa08ba089c0530225106e034841a80f3018c03c407d80c601f212bc06704ad1c9e3898726860b1c64182452d8e2e14b2294c7170a51228638b8fc286171c6418543098e320c22183c719060d1ca6389872884ab019c12a489f917222aa443c8b9110d213645c884c904722e441147eb91721faa43fc8b910fd226e46488a68f9723243e5479591921e523a2c8b10e892236458888c90a722c442947a991621ea23bac8b10ee921de460910e8e7b230439e48279182226a405c8c1104d202640588088ff7202c3fd47e590161f923e7c80b0f9d1ef640587bc8f37202c3cd487590ee21d242fc87710bd213e43b884e908b21dc422482590ee20923ccc8770f3122564528894911322944444881914a2202431c8d510c5224646a88908fff1ffc451486d8ffe21b242bc7ff10ad20e63ff8838902b1ffc40a486b90d62282447c86b111d127644f849c90d3227c4344855913e21523d1c89f0f4520ee461883a8e83230c3a0480f9186203a390c8d10e4122b64678720914f231c3904899919a1c8244bc8cb0e411b3645786cc90cb22b43664863914e1b32349c8970d2520ee44c86928a9f218c2a7474f90ca153a24ec83b093900663a780188e971d2c00c47498e9200623a2c74500311d063a080188e7b1cf400c5155831a4552879c71721e51cae389872aa0cb1bd4832502780de409a811c06f204540960379024a02301bc808515980a23f7a7e9c0d11fa53fae06a8fea84df01bc137426780de099a134c06f04d109ae037826a9f8f01bc7e3426d80de09b2045c06b01153eee0368fba82ab01b40aa415380da054a0acc06d02b13ffe1be8ffe9fc3010c7f0509b81a2426a8abc2c521790e1e2de8386a2ab019406e815f0285454e2e3802ea2a31f843e6c8a50f99453e0d3857e8ffb21ac3fe482d8ffe20b285cc7590f0f23043c34765805208c239fc0bf00d242e42c7873f0ec945362c78470a29707b41618230a2930ad416f421f83da087a8a3c0a3014e16027e4c06f1f914516021805e8a4b2d2c19d8bd48a3f149428f8fca8ed70ffc02f409f8ed6027a85cc4432171450e1bc83fb07a542a605c90a8a283143c2d4513f819e007c89ec40500bd)) (q (ReplayFast.packedGroup 6 0x1c34038806b12c6103c204843692c702b4050807100d64b0a483c5130e19150617486da84f702b4054807100da1b44379857f0a8101d67038363126e0c8c03a890719fa02ac035806f004a01b42a381410e32387c67f8dc304f61c843fd830705e608c470c4075926e01d41b18323120e258c4bd824f0d1e01ac037854d23f225cc694816103be39924b9c68f0a9a1c6444d88b50dca480c4c04963926e01d419189070e3201c4037896312e626742a69183133625d634887210fca25b24b1c96311e225d24b1c323120e1c642a688f10dca4aec44d88b50e02139427b896303be25c624085a891e301c4037918300d6009c00d8eaa91d72194141c845097501d6191893700ea0a0c96b871911f2150c47887210fca23ac47f896d84220baa475d2d711f2150c38c88f1113622d439087e50dca0bb438080f909ca13e491888ea91e301c4037868f0d22240c8c188fe85070c8c1b186e50e3201ac03788f10a9213d438088b50fba226c175828304f234a219bc8b51f6d01d696e854b126e1c641b18e0700ea1a4444d88b5066e3edc277896c866f381c1b1893725ba152c38c80750d22226c45a87210ff64b5c19b830702823edc277897e866f4b5c19b814113290cde96b899506760ca496b8e0706c624dc96e83370a961c6403a8691118a40cc2c180ad015201c403790f3131615e439c86cf0d111a2e35e868a866f152c38c80750d22231481986e502ba160c19b92d712e2264474e90f3130925c638c8691118a224405680a9049e16bc95891f90cea0ca40a0869525a20ce62bc873a866f1c6434888c500e201b44ba824f0b5e47e44318141091614fc4b840758dca152c38c807100d60184037806d135222b444d8875116a1c042778075130a460c4c140758a96093c9588e1f1bae34a47868339066e01d40b092a7088611342ca49a980e201ac037868f1352460c4ba83ab08794b7649b836325b94b7e34a8728a5bb152c27a92dd108a12ac0ae871900d6008c00d80ff021a12f4362870119b24acc45a52dd917a3eda6b6cd791ada058466c52db916a4b2e3ee82ec86c70d8c19089369d5710f421d84810765343617687e5117e1c02676cd091a1a0c0c6764e4d8a0213226e6c5e31b8322043f0436386c6253a68cc33b1161345648e8649135133b6035806d19da34321b1c1311c0e0c8c1b14cfda5ae265267bd28f11690d8e035806f00da0da467b83631b8201ac036827704e633f21b1c36306d234640958dcd1a1133de1b183691a3209c400d8025043633dc68a812b1b9b0c0c6864d1984e2006c012821b015608c4035806f11c6082467b8dcd0606346413a8eb09aef16bc2f14d6b80e201b42b5853c9a1301bc6b58d0902c205946bb4d099ad601ac0378cd502be342268ac06b00de34540b08e4c9d3b4b2c4814dcd9d5637341798e9ca5b3123c25e52d780e201b46b452d5897a38561768e138fca211a6e0ccfb04fa387267bc06b00de01b467b8e1304ea38526b4c49f0a7d358600d8025043533b66b482f31ac237040b48cec9c0f02a401181148c27184c36d4d6980d601b47038d6902d233e28fcc71923f14b4e347824f061619d444a87f69ad701ac037806d19f638240b48d6aa5a30cec4cc52cf8036009411051ffa3fe19d2966c2f9258a1bfa965c14113214b1e38c889aa57726dc3478936a5631c649584e719ce238ba686c06b00da34066868d009af71b949634d0da57635ec0b28d0ca05b1fcc3f44e0da05a2362680cd011c194b2696282f8a58f0be438092c58eaa22fa961c48908754b0637282ed119a0be295fc75309794af644f88d8a427484c44b5243a48612ea6b7c87d11361b1c2f14d019ade05a468052bb82be058466d52b982ca344a738cd3902c239c295bc2b520e54ad636186cb09c54ace3ee889b05060bc2958c68f049e231485a8304a55f07ec0fe86daa55b019c14f876ca55701540f3873ca553113c1ba860707994a9e07087d6a54b06ac18b8152a5471b9c39452a1834a02d294fc0d3253b069c05a529b88ce0f5a94cc1ef04cd4a5e38c88a8a52b34fc0198d9ea5270d7c948c803251f1f74175528d8c8e300a945c6410c762ffa469c8d311654a267e286fea50f16bc2f35285a19a3eda941d0c10a5137f66fd8dfd0bfa374a940c52308351d8613a80770ec243b293fc671083949f615b834ca2cb00ec8b2527b80de0af405a52798d0a403293bc0db01c233323ebc0530fad44160ca8143220a044a93ac29f03d209cc129527388a617ec1e352718166029c119926f803e017a936c1a924d703b408a524988be4922171c1ab062e0af41a642dd85c6029416e5269a0522012933c33b24cb3edc7df9042a4c7144438852618b5a178a92fc48d09ce12f292ec48d09ce1cac25e884111b1496e28885a4a4b3039c0a952578746134292ac4c90daa17ba929c49f0fdd494624f84c8a49f140c91e524d88d21af2925c2fd0e1949261be83d2a48f1c2436785f0a48b1f941755243908a22b2920c1b70b4948fe2aa85430b2548f624f84caa3e71a348f9523b907e21f42f086cb097548e62ae852ea46f127c2675235865a0c22917c6df0b76109c29c922f0d0548ce1d584cea4630ea4268522f8d2a1544393522d86660be2915c3ab0be948a63fa9227a0520bb290cc4eb243212f2912c5bb0d05488e2138538a443) (q (ReplayFast.packedGroup 6 0x119c311516b847e45aa7fac06b1fe94cfe06e933ea66f00d499b52d183324b426e1c68d1b854dfe0ea925aa51b18ec946537d817a01e2882c0e12209478601991e0a473124c91c521b8a86486a128c2a904a1230606088c0917302fc45c535988864d625d2c1ad17494dee0d6934ca68300cc9a052878d1a4a1a1b1c2fd06c545260679148a4bf0ccc4515061836641828edc54924bd46960d391a4a27b033c89e4013835a004a833c61720cd404615e9010a04f06b48ed467f8cfe409a7e3c2bb1f8d4de6032806706154dde23482bf01694dd623283f6a6e7084414453718a0216829b7c1d90b4d4db626486d10e194dae3748726a6d30d0c39b53678c7e082c3489260a6cb0ad411b507f8052007411040c7818e41fa9b1c1ed04694d862dd85f087930dbc1e452b988d206cc399857c9e2701340864e119eaa3d9c3388f129a0f341c95c8e10a6bf033c1704c0181fe26725fdcc0125162fea009c0f500253fd60628ff4a0d700fc209906aa6bb127c29d535b835a49620b6c54702d94d661b8841aa6af0d5c18d8354a5c3186c970502383ea408a935c1ab24d54d5601e83eb0bba0e4a5d2c4610a6a15f24e6c5c7084a1a0a4e2c9c5041208344f049c5938a08444e646b78d6e2e7c2758bbc8d6f139c2778ba48d6b1ad405986b6a0cf1b3c36a9067056a08ca025c04b01153a7637085ad1d3a1bfa9a9c5ad0c761bfc45a887d11521c6c2f052e78c0e4b9a9a1c16926851ea63ae87a904294d462a2848f09754d3e41f88710b2d4636019918ca643079c990534d8a6a0552808c30d20214d2e0c780bf0fad462e0b480b92315348603180691a41341e0b4815f1a0d4d261b0859710ea201a9a3c19d268b137c089534384fa01da90bc6e309c6213c90b534182d202e403c533f80660594081533d82064cee3ba878a8a6700ec299518d82d246328c0c0330172460299cc5ef104b1b5426743f18dfa20941f8533784fa01ea99ac5b90bdd4cce2b0886d0f094cc61278f808ea71d4c381532f8fca0bc2996c6e30e014cae0f588c2a6531a4410882f1264f37042f450ab854e42aa992c8d321854c8e13e9084a64308ec85c531f8de61c2298ec18f038d42c685882eca5b3151496c531b8ea61bf298cc81d1036187c3b4800d022509163f087bb04894c5e391857ea62b16bc34685e2a62716e42f84825904a22f2988c6630cc216e42fa50a980ca42a2987c5ad0bc118d63ee82f08c6318d43678630a61b063c665518182d24602985c6df0e4d4c262138682a60f022421f530586ea106a953c195254d4c0e10682eaa6034b6c38152ff84221a442f4518180f2460408152fd907e21c497dc5490b254be6379870aa5ef123482c4fad8a861d5a7d0d1e300f13e7e89982ea9e0337041754eff901e0e4277dcf9f1dfe3bec2fd8f009f3f3eb47cf85fd1f413eb62ff86071f594bd619988a325e70d74978c80911bd4bbe8148872a5db16e431950b98542230a826c195032e4132299c0bd033205942918079217214ca975c36f07be0f12974c1e725cf0abc11752e58886106c1c892e3902220aa970c46707a54b7635485c10c591e3e05380a50e661afa299c0dd02ca0512009c53320d10016833823080070c0c13a80050286000c0098760800b1e3c3c687c70ebe09440028076a5a3148c0a34761853e1d8295dc053033a1db292ec3850db548c60788114a407075c38141e183c212142d351f983ba169a8cbc13b083214f281cc1cb0b4d226644c88950ce53c3644887da9e171f6c3f28863117e173c37e4eab8466009405a4e9d916a21f42f04e6590b205ba71ac6f70e69387e28387ee9baf37041764dc3871a34a62d785e08d8b1b1496a4cfd893e16742cf853b02ea48f24d4c6df0df9268e1c6923a933b152492e499b884e10f24c0c5b9130126460b99039097d0a2e348820b059e0a2a4c7c33306bd2616282923c92f701c4037919692673b6477286711ddd24be190807492071bd438543638a161c3213dcf131a7e09d47934075929e0d8c13d807512061444386868b1266199405680ab01521bd4379892f0d7e0d5c49e869706763d02481c363064602ac054806f12f6266c481824f0a221c34379835712160cec785497b86c602b4054806d12f6145c0a085110e1a1bcc34585811c6a263c12789850aba26ea4c7c06f00da387a4bdc3631c0e25ec4c7824f1322266e4c1868b815a02ac038806f0d9e1bd4379868a932301c4036899d132125ee4cd897b00e201b44cec53f0da2260a4cdd2d70a063fb4968497b865225ec191802700464b4425486f3133a1c342cd8738931f02ac054806f1e160d5c4c5c6f313071444386407580ea26fa4c0c6550bdd25fe377892b8b663f2a483c3290e6d102613e8d2884f701d44df8323081223d4483840906c609ec05680a900da25fc2bc899a920f01c403685510a7a10241b18981064624ac386807100de142c0358027003626144839183076610e64c18438925725fc495806f00da093c47a81411c3d2606379897f130215544c5440986460d8c05680ab015201b413d857908121bcc1ab898f1c6a3cf419d92d10282242a4c7c9a3131e15644cc49a38aa615744d1499d8046006c1b58ced021a142c38891d30991266e0a08e3488130d8c2044983815a0284244497b815625ce012823084f70d8c13d84098e16) (ReplayFast.packedGroup 6 0x2062a6fd0330a5141268249350a96b144ca5a54dd89e6536e2738beaa9b3526c57b54d786524e42a6ad4d516353dee7bd853ea9ab526c55654d38a86307aa68c029005a12a25fcc02d17f1533e053857ea99b226c46b8726a9971b8c98d9014a7c716ac2f8539b8b7217ca900c6e32401406e2a887389f5715442934a9ba0361c02450c48f11412a2e54d86410c862a2a629cc370d1e2c2254dcbdf0c9a2a6a614c7170e2a307260cc08527352fb637282f697c70b3c1ae4bdb88b6107c21a4bd997b62fb45ec8be298233e9474b858b1f552fe601484a929712f6e5ed93e317f12f6e6088c2909e22f6a5fccbf909d2314a5f1cc1909da2f8aa64c5590aaa311aa63c46108c650fa7bdc4610afd3a0ea638f7b0b1e3a0aa63c5890b0e39faa62ce811ef2162c7be42e785ca0b9c01754c38e2e1c5463d5403a80610f2a60c43d297f032c24454bd856609a2a5dc103210e0712a5cc2e50b7e1b6aa5bc50b296b0bf438854b399621a3c59e52218aa648847d854b198f21a3c58d54af995e1a3c59d54ad8ca61c3aa55c1070a121342a51c48b2945130e36884c30e114bce9798728a6d715749b554a98d1e2c92a53c6330c5e119c1e854a5a7e60ccc97954a3a192133aa50d4230be9527e0f8821aa817124ca05548d8a165232a4ec5131fe1526e10482eaa933200c1b05497837e52240b952fd89ce4bf2802c2112009525613e82f0a927327c3238c06a923327c3488b369a1b40f43608d0ca91f4f0c381548d820e1342a45c0f90a1648f2a44d2270f2d521e6e09260a90b28f434889e4a907124c29353ff8aaa4ffaa40c3330e55296e108820d14b551fe08384cea8fb08441068a648193011c064808aa8f715742aa8c52946f51ec6368547146d51ee2a1854b145d3e1637086e318bd21fe1f783ed07ce3e122f3d02910fe0bbca3885e6a8f33f1437e547795e213c4586547589e2312aa39c209155d2786346868f13c151c61c480f9099d51be6e682f0a8db02fc990546b837e263aa34c3331fa1420634b943921024a8aa33caff0a862c02a32c21115311d463a886fea8c70ccc8b852898d1a4a246945461892630626e1c69111350a0e1c68dc30506220aa2fc48d1891295e108820d14ad400e8018d28a8bb21ac40f45cf8b9e3f2aa2dc4f3071a12eaa2cc6970dce1c9a907c8a9241d515e2ae8c4aa8ab06fc3ef4ea784563a9a54cc2091531514e70a84c0911f223c40f542fa85e4a1a533c20d14cd434600f90d0a8a31564393414f829e0d2c29d944f8da21ce29edc4e9091a4f6aa26c6ef10c54ece2d98697276548762fb85f1075e48729fad3f518454f0643a884f108a1ba4246855927814f3610093cca89738548ed5449891a4b52a23c5af0e2a1bac17587e10fb6220443184af250d5116108944399ee3edaa20c4f71f6d50fe3798734a83f1b84a0f543d83be169292ec38324b94cbe9978720a87713ac27a8c4aa87316cc34b8672a86f118c05a543589ea50ce07f942aa86306fc46a542fa65e2212a16c4f528551ade35b8baaa8571b1468647df86661f7aa14c2ed20be1bf2a13c6e10c8642c2a12c7e705ed508e10082eaa84313ac510541f8c761bfaa0ec7e30fca211439086c9097d506e07f82eca5fb156497e91daa83333dc86154178d1a226aa0ac7150b5e1a34a09d0030bc5226638a85af0d1a2262a08c42d08ae1324250849f0855503e053842aa81b417c381540b8aba149aa04c87f250d501e374855d0ead50163238a0aa80710ac22b843ea80302c41aa50198b26406437e53ff8ab2310a085c3ad021505d60ba85a4989f13e42788c4ea7fb0cac9d253fb86664e92988d3110bed488642d9220a7f3034402f53f7890602d287bd0f70e014fd62778c128cf31a3433c53f38dd60ccc39441c9839202d21c2c38508554f5e38a85b30dc222a49eb53f1891a311a9c3d38706094fbe38c903ca7db0bb482f90c2a7d71bdc31b53e989ea13ac62753e789d613dc5f553e589ea4f8e27b8bf6a26744cc17653e1a0821ca24c0c3a513014f7e0d480ed02a94f7610085f4a7b7384c25e53d999ee1c0a3efc7df05d94e663899398a7af22d437f53d18ca616e49e853d5837e05ca9e9c0ff14894e4e9c984bca66b194c99a53d18dea18b29e7ca4901fe30da9e6d02905e14f2e3ed82eaa7933c84733858b1e494f1e34b8c02a78b1a5c6464bd989de13e45ec53c38c6a22d29dfc0ff277d4f0625d84e307ba16429dfc1bf05da49a41b053bd8186417290cc48d24314eee819886ea7730bc4814885ca76f008411053b5861640fc17553b3877e182233dc5b30d2e19ea9d8c32d16c94ebe42684e2a75b0e3480a53ab8c6e18bc32b83d0a69f139c07f81bf269e476a9d4c4810a1a168290cc0ff24314e9e1d285f4a4331b8c90c52dba5b63eda9d2c1d71f6d4e8e1d793a1843217d29cfca4f01fe30f29cec1a101694e6e1d7843ea733226c45a90c2a72f1c4c44d88b513514e5607f84c12727384c17853918de61ce29c7c1bf17a52fb627984f509ce2fb29c6c68d147d4e2e3468c84a7130cec4539387a1ce1ca29c2c68d185d4e0e38986df23e143368668702932315344c840038546000a933c6eb24cd475605c91d4a117065c8454e9d8c763a729a1c0bf2685463605c918ca5cb0dc4972476181761d829c0c0c305b1476622991d88c47)))) (q (q (ReplayFast.packedGroup 6 0x44647ed514d87c64532a2ed45d0d41588e22a84490b21588622a86a485f7014c02a82faac3f1dfc3a284952b115876213853eac3715ac29d5619858608da361d0b30d86178ab0bc0ff0a9a50aa2e8c48d0e26483c2e89442ac2b110c239422380a2088ab09c0f909954af695e9042ac2315840a2878910cd583e19d8b7091b7222446d560d8a1a1c22b05d0350a51535e2a894d706bd233637588ccac13181c2fe8f4e9c1b1bac70688a2a12b068403680d52129581e0d08152ac0b0dc401e8748ac070f640168234ac03067426b9588abff114497555fd888a136497555fb81a244de0d99136abf303342d455f788960dd41e255f581ba06340a255f384d6099c0fe8682abe303b49bd55ef86de0f7caf6c4b7072144563409114abcb16ec34246118c22579417d55ebabb2200aaf4c5131fd9579e77482f31e75406e194901aabcb137443155e38b8247eaaf0c6e91c1a1caaa16c5492859577e3428249061557767a086071e6d576e22981e70f6957663f98306a1e7050487955d78a1248f2aeac48d09c513062a684c0aba74fccab69016aa1b1424a8655d18402523aae7c71910c557363ee87192946218a95fd2bf0df9572e19582f6ab9320fc809550d875249429a1c03326854e061529380a933022421e46738d1a19caa4ac68d2a1934a63468d289feb06cc7fa533781764cda8f0c0b923c12dbe3898b6e97171c4c5c5497f8e2a25fa826c18d20991d0e0328742a633014c98c47b58c0e1ed497352b3831e5622140d4950e360a049599498a92b226c44b8803205252541b055c78de61cd41629390ab8b1bdc3598736ab8742ec14d416da91205b2ae0c5050995075e0eb86fea53f0ae494f55bf868e0d1405a543d8a0a50f2adec56b0b4d56ee0df854b0b25234e46989a8ab73155445155b78d0a3f1c31b55b580d601c421e55b380da01c429f55b18da21b4c07b55af8b7a0e842f740038176000aad6c5510b4956ae24f84a320d156a61959292aaff16fc10b85f097af55fc5eb55a7834a06229f0c10703aa14142d281890026132a920c32d27c20baa786c24f050d2e562a8924106bd2e4e5c984eb09ee2e5233acf0d0ce956961d5843ea523082494855a384e60d725c5c7190e2a2e2a910c54324412dbe38b871916dd3c161d084a1099d3aa63928ebc88133c142048ea8ab433c4479182751a79562e038958aab3f0cac183559d865a0c1aacdcad90a922b7aaccc5490b2d558e0a59562ab2f15fc29e559585660ae434255939d8a34f413e8f22aaeb16ecaba4d399e3634e413e8ebcaaeb17c4aba959180a217ba9bec03726f9563e0d59068ab1b093c9da51e580524792ac5c37b005d0036089800d10ed562606d8112ab0f0af413755858ce2094a636c50509a13126a3d8c490ab231b2290c7f3115214841835583858208ca35fc2c50d7d48b6375922cab03137c953557f86562e42abec32d06bd4a469488be2a8bf3cec7af87251ec53086a30945f1841233617588cd24594b260a4853aa1cf1b7c964921095130ccc8734a7794ee0cac544557b841255e61678284aaef082412140f181e21b6aabac5bb0d1243e42f84a6986660cec53450e786762d32184c32d2086439c184557385fe3d82ab8cf3b1e460d6c73c4b4186762d02ab7c1490a7d55b63f588d8aad703a407586da83a3144c38441c983a20722ab4c2eb065a45da820d04127e5559e1159016aacb0cac5c75563894e14ea7c2c6ff21863e12ab0c32b22e1557e3248a6297272e4c2788b9caabb1394a9e5327a64e0baaaadc493162555661088b36aaaf1b442645555814a028c1aa46738b5e19caaa9c63d19555546323864915214fc624793f0aa9f0adc1aa554d8e261c5461d554b86660d72aa4c64915092ea6247848d175149169228846aa8f08443758fcf12da544c3f285190d99537ea6f88c4aa8b07544b855418dea5502aa1c47d0b5155062869062a5071ba42ae849325061c9a4b8c50d12e154fe288924aaa7b07542d4553b83aa45062409140a8c3123ca30542f890a11f405a4bf3989613c4a7a8bf29e030844a1745e39e02178a785c6e51e1554e61ce84ceaa6f030482e52658dbe499257ec4ef09ea2bf2943cf01250d3e7e1088f9eaa6b40a44b64d778d1a35daa99c6491589511ea238fceaa631bac44f552fa1be11c2a96c0c308e554ae4058758aa53030c15290849e17218c4758f0b11660bac2ee86fca41f1b949075527889e106a7e2c6910d1a2c1a6bbc6fd1f8a35da709ce13097d5496a6f87da9b9b373498f552388b615e2a90c09f10d21582a8fc6e9092615749419042aa3b31ac2a28c26aa37157492f4f9f8de23e7a9e2d3c51929299e1088a66aa331bc444f55178aa63192a48d4910d1e1a3459655158a92519aa89d25f208341041755511820e142c265550f8b5e3f2aa86c5af0ce9542e34b8b32aa130834a7f50038a922c223e7c71520050a2610892ff05121f3c44254d38a92534aa83c2112a0b083453155038e2e1c5458c5501842253fe7808d76a9fb1c5c38a8c78a9f70b3c54854f98e2e1c5463754f78456182aa7ac3a3295553ce2308578a9e3118c92e842aa7ef11ec9fb4dcd85d618e46e64d69829a35a2a77c50b263d53b61088b1aa9d7144ca74c659263d0ce605982bf0671539e2348578a9cb1bdc39b54e38d2a0ca481b54e18ee6) (ReplayFast.packedGroup 6 0x2f36418882908392e9e027810c95d7119c1ec49d989d62f9a4e1d0df08e526ee2a5934893731f5c98c89b7802a0f124d8c5110e1126be0e785a4935b123c90a8526933317745ee497396be0cac5d3495f94ae29fa4aecaeb0a9a27624a8c0e10eb21d7c3c387a32222050a4a7c0cf1297011402f493d87d63e52111c3b3005a088a1aac01f005a0eca013c0271a2a0d544c08027123a190c4d6435592d20d540134939891a13ac25e492f81fe5a62490cfb720623e0248fcd071ae9242e1d595b486ab193448e40ada5e2497a013c9bf06aa02b401383d9015a009c1aa83d10dea18e40e848ff8a2623e637a870891eb40d4296468b8da61b5c31646338a9650c21aac3550156028400d805f05c218e4a5a89be86ab1a2c31c863311ea23e418e80ab004a08cc9d080a90142006c02f821b11fe0d54a75891f05fe59ca47fc0250036086c0558233015a0d0ca5a86bf137224e44e189af123e082434b8ea691f302ac054892f069923d6319868b0156009431c8231015602a497686f726ad18ce34586390c665b8435d8639129e252c485832d2742381c05680ab01520284035801b00da017c4b985132b2e1c2438896d12daa1bd4098812b031233b447f88f511f21574779490b814201ac037832b124224f414d8201228a0c940e8890b11565b940a0899892430cac9d089bb00de093c78382cf1241253e31c894f12970c744a546bb8d7625724a5c0a10036009402f85130436491a319c6bb0c66257a35dc31b125d18ce48f863906b21aec4a8832b0c651aee05480ad014202ac4b9806f00da0c6418e82ff0db21b4cb3096728c670d6405480ad014202ac4b986390c6626bc17f8bcc8c67028405480ad015625cc9d085b90c6218cc37b86ba920302ac05489008d171a2c4df490180ea0d3247fc06b00da062448089b12cca252a345c6392dc21a2a471ccd10bba3372345c0ab01520284035801b00de0094036863900be144ca5a835505c2583436986f50d165b8c18c81310256062411089b71a12240447f863f11c5583631c80a10036074402f5597815a02a4038806d2dca5834acb56e580e201b4368853eadc718e438856e1a63e04dc97c56df86761d5ab6ec82908355b6e0b081c4898f131c1d956d990360f1ab6bc0ad015215fa4dbc06b00de0a6c49b89b7049e253ab48c6f70b825a42b6ac0ad01521602b69c2e105355b4605680ab263e1aeab67c24505dd5b362839256ad9700b401582e8ad2b16e4b4a48258756209491555098d1a54224f7d6cb13de15244f656cb8a9615345ab56c98a7e58f429c49f9973e152c4fc5479a8f234a2b63c54b0a92284ab62c4a128055b0e20f85690a714e86037807123050ec61d893a0ad8316fc10b922a81f703ec17650678472419c34256bf851a4282b5ec4210d055aee2318538ad7314d47f954738dca42ca8bac05122ea0eca58fca5b28e62c7a848d09115495ade10688aaad6b4acc0c7877f01fe1e848b756b3902e2142361c6910d8521ee43d85e0ad630a8411756af8eb64d02b56c81710193e8605e8fa12bed5aae0cd95888f9f1a343e756a983661692b53c6e503ad583eb078c88ad4b30bc31d8c32ad47192462c4487890e57e2af7c03b2bdd41f6061907cad43093c185569f8b821a12a0cc20d283153de37794f6ad3b3bb46f382f31e7d55de8659576ad3717043538684ad33153481e56978e2a543ab4ad62b0c6d0e0e1c185310855503607c82ed09ca5032b49c53f26b614e2483c695120d1b0e10886c2ad231a9c316568f828222aab46c3ab09914a7e234929ead171a9ca1f52c586761b94321903b258a430ab44c46908c2477ab43c6f70d4e18ba985c555261552ee06d818f29755a161b8841d25c60e4a52acad1041a2952b3fc04f099140ae809848d2055445e19d83049c1711a488b4cffacfe382c67f47ad84fa02ec3d656838faa0b52b40c0e701d614eab3fc16919fd33e60b4815f19f12f3679b85ff1dbd2d1e5e6833b168d59f60c880c10edd59ee35a86b908d21ce2b3cc2bf04dd59de377822b2b9559d622c83d68fe33e0419587f0ace759cc7648f2704763bb2b39d673048208f476d56739d5e08fc7505671ab7e1ce2978d2f1131d59be2a6889aa7632ebc9d88c649b7f17fc3038dbeacdb45cc6bfc02100bd35d66728d7502c235fa685c4531a1559ae66e8cd319be114c0f38d0b86de0f7c3da4cff9a16057c67f566980560452b33c3df096e281a705c1651c15597eb31965f1585598eb318ab70c762af2b32c33b1a01598e321864919355986021949eacbf328431f8caaacbb192c65047a9806a09f43d4933692e725cc05a565b81c2044ab2cc64913a5595e0708144acab1aac1308684aca74abc133565183560c5c8e7564f89e21b8c32686fd20bf417ca4d564d83ea1874119564b8ac20364b24c51702a9591e9579024ac8b1bec3315643855a21dab20c4d909f50fd61fa90dcac7f06c48c95231836248c2b1ec1ad02a558ee3a688b8ac7314142d44cfb80ce019467d507d854a41f49c0563782d22912b1acfd90b5158ce40a8762ac63010c2f78220ac5f034420984892176531622b843ca2df03048b74e839d0653124e5c9cb045628cab16c5b90ca617c2b15c1f5057608c286cc0cf21b158a622f837d07b11dae06b876aac4f47ac1e396258022005c4614fdb8572)) (q (ReplayFast.packedGroup 6 0x3044dc51af8e4a06b4673476b8c5617ce0fa81ed058217140168025003e0b6402f96f119be18849a483cf07f633a48d885f311c604e43b591af28615bc600f805f07b607d466a8ceb055600a42fc84532dea0f2cb7b96f119955bde16c8ccf0582043c0c79319017e030466b8ce3082246dc1b38138adeb00a4b7896f487071a141c156f59996136492c56f383ea33540168025055633acb79919b19ce137c66f862b15d55bce14f80cf19ad5bc60d78114addf118467356ed88860dc420e52ad807a0dbc22280571066206cafe92eb078e332c26a85f919ce08e40d88cd500ce07a43a280d90229194666e836f0ca13f5e1ff8d7f1fad16761b89354857717e4b758ce30576335403382b519ae0b0c6758053053a4ab443b886b0f3a1a8c05980af0e461c94673857f0b061674667835b038d5bae15d8cd500ce0ad466b82c319d6014c14e80b3015e030c224876f0ece1ffc3c486a10d4619c4391872519c2339c2c085170a6a333493b8303028d5ba616082d719a55b9e15a82b72daa334a078c27305a903be08a80ef01e15b961b39060adc7137c3d556e18892338a8e2c0d1228a334411d8cd919ae4714b6ac2f319b55b467ea8ce2801b20cc417877f00195a6600d80710142009c6708ce900be104c6718405113a337ab32c0cf016959360c882a310ed57ee03382a90ed144b615082a719ae44b466a514da38e3f52883c37d1fa9227644e95fb19ad227644e80cf24b2030402b844300d2163c8a6882f106a21dc3d1829d220e071aafdc89d2bf5583672c8ccaabf7565c02b80690886030443b882f103e030468a8ce4ab2f0a7414f82a1054a3354669964d19d554b61f19258a2930484672513f878e17fc67447ab822a332a3b5c01f03ea07b414d80cf00be33540169349227e1dac6728ce319b204c408f8ccf1996163c029818f0f56333c0608ce906b252d40e3879d06ce333c060806719b60aa4b2f862b10ee112467547ab83ea07b486c829a8f4f00940f68cd12a5207d400f805f080a33a40fc83fb0be6238ca18912119ba00f41ff802d269233540f2914904e208543d387ab0f7e1e8ca9681a50342336c1288cccaa5b062c6718ce5199e03042c78aaf038e168c2b881b315760ccc66d514983da07d400f8cd12a52017c2028ce903f20fec2f988e3229250c666a8cd119ae0a6c1399430aa5307e40fa8cd50402029c0678cd7053609cc9c0840507f633a42f988e32863090452e5381805a0f429a4c40326570f44053805ea62f030c23b488f8bf208d2328c5fb19ba238c1f09273111e1942868d0d100bd4bc683a8cd0a22311841c1503187f6252a753c067265522760c7818d1d4e332a163c0d1058e0f6c8a242c7858e1ed605f8335999e0b660988cd8858f426c67482af08a6181c75a92f1113a1a8433286a30faa0344164962705b2062c19a8cdb222240c467387b508b60dd493d82c719c13ad611f823b19d2334416b909b19c50b5e30384530186336409b813119ca333c68a83e31066206c1e383cb06ea0b5c26a8ce11d6a339a978c60708a6206c3d883c7002e4b9a92ccce5103f04dc66c42c788ae335c66a82a703d6181c11787b10faa1edc3ff84530d2a089c03880d1213633a4351881f19b60b1c45c8725016a333c0d38ce6903f20843038453103e339c4618ccf0266339426a83e70795230e05f819304d5207e22b82a70366230c40f8eb5199d207e3ff8453103d485611d8273115d46660d9845b01a249ec1628733233601c48cc48c3853e07ac2ff823f045e1edc3ff81b300ce087c22988c319c602fc22d8ccf103f167440f516ba2d6335485587b70ffe1a84332867119c2476629a900ca2d711940d9927b019a333c0c7926d1995444622a826b206b06740c98ccb0236333a818c5fd047e009c150805503ca003c00b81eb19aa0af4134826f04e20c5c16a8ccd0faa206c9398cdf2062339c22a8199118540c615e8465036657ec93d8ce3019a1124a94818d199d09ae2fe823f0542230c0338065001e3354666916b045e0c5c15e82710f6e09ac3ff86650d41230e15088c3264207ac668901119a9408e7dc8ac29e0f338c2218ef39ffe338275ac18b031e063466580ed999a03b429a95f1063e41a240fc607262e1a8a16bc011054a030c222805720b9087e15280c3088a015c1f28eb5043e4e0411f824119b2334c668813120ee333c66d819105ae49cc008905c85af3ad410f93810482334466c8131199e08fc669907719b6064406182a505ae09c42228057103e206c435876923b2019c332902319a9087e10f823f048233646698cd1026241dc667835b19b5087e2fd83e5088a087c1e3881b1de5087e1f28445043e3bce419952c843f0dbc66e8017054a030c75a82d504e217ec1f284450f622234117865119a6172c022821f19a209cc66a90230cca4764413882f2a593ad61f284450fb220e4a964ea7a4da333272cc11f19b1381e303836f08a60f3230cd229060d184e30c86129adb041c92c4cff8e2a381a5ebc58f0b0e39625e4ce4f0b1e3ad25c2ccff1ad92d1e5a3832b17092e065e4832b17012d16199833b16892ba61998b4695932f5c564833b15d12f5e199832b15ad2a265448bd696870cec5a14e078e2e1c645b54d7586de49ca68ac4452299342601083d29a0f1ddc3d54ced808e04325f3d6150ce2) (q (ReplayFast.packedGroup 6 0x2cc66a878910d60c0c0a385170d0a10ac670867125a21a948e48ce68d1739648d7813b0c721a2c16187648d1756c4345862d0daa03da8d7d1af0bf23964665802905b2333c0c791b119b60bcc66992b704620ffcb758ce2a3634adc72c8ccb05b2333c0c791b1235e008c05483cf07fe101402e8ce319d202d42f982c5056e0b046758cd704d6334a95bc02b003a4caa956c0a707a146c695691b119b54ab604d91af0bf23964665802b00520bcc66982312dd65b428d8c4410056008c0548f07016a0b146758fd52dc13c1e02e80d11e0d46be01583d91cb2332c04c80d90882119422f845919ce3384671819d00d217cc3eb8e5919961194673802b09ae46c41ea513f831e0cd2896c7b50c0e4c8466882d7058e338a87ed10719c10d5e054823f235d027601180a9016e17cc05a845d19c5026614e802904620a7401180a919a60a8466b966519a60ab466d829d015202641ab82af19d6118c670846719be0dd42348ce721fa338c1538cd50542335c1568cdb013a03641808317199a148c968878b0f22206c416935919ba474ca96913e81330abc675846319c211a467390fd19c60a9c66a82ad19b6027404c829d01b200a439186ad04de0c0418b8ccd0a464b443c8886d0aca162c19a50fd855e33ac054845d22592f362248ce121fa19c41b88bcca54f064c88051c599be0f6c8e285f90bf6181c6748cd3082a4adc6728cd1255a23028e2ccdf06de11141ed83c7103620cc46051b999ba337c1b7844500ae01c41ed85f3015211848dc8ceb05b2333c0679665224244a415b8cd319aa336c30381912db257ea8dcc0a908c2466615c966488f30f6c2c785f308f143f62f98ce1088611c2841c46701520ae4b32801b004e44f4674473f89ae01540348193088e163c2f980a905421cfc3b792a70fae0574436964b19991ebe15080bf03ce08bc3d79083101e43f46738447257601a477950fd88ce46149ba83d10c3633741b6935519d142f606790fc9a170b64667841301ae02a4b4c8dbf19d6017c01091d319ba426c66890bd19a6079c685917319bd342e3288ce7238a342c9738ce50f6e04844108ccb09be381a85ec0d7082643426dfc2b921792a3e11d823f19a2426c6744a5999ba10b467047b385565612328d25901a2116c6bf8cdf05b2333c0548a5919d2009c1f380b5151e335c05f865123320b0c15f8cdb19a633540c8835b034617fc85587b30f4646e40e3465199ae33a40688cdf19d63f648a28cd104821942547c45b01a202a46748027016a337c89082b919a636fc31881a3151d2966068845b1afe337c16c8ccf0152426c6688a5919ae474cb4c8cdd016a44841b783df0572334c67595db238b39648e28cca94b33f6484d80d108b635fc66f80a919ba0dbc1ef934519c201c405a8cd92b2e0b6466780bf0592334408f8ccb031e13649a4845319d60b0c15f8cd319aa0a6c11d8a58a6934c641e253459afe337c66e83df2b2e0b6466780bf00d2112c66c811f1996063c26c89b894b309cc52c527786fa0de421b4d7fa2f60df41bc843722f603446bf51b781520a7415291afacca335a0d1c23d047e33447f08cd68153068c1ed80a919c6028c66c813719ca252c1f48cdc83ef100c7ff41a383ee334c0548ce30346111c67381b319b606c4536c2f31995068e0548ce30316068c66791af19b606bc0d581b3199649dc673881f19ca135c0898a6d0f0946be0548ce30be646dc0d18ccf03ee334c02a818b055a027c3d191af199606c4673858b038e028c057835906b60b8466b51b783ee583466951b188063392536c8391181068e0fb8cd3034606949a445f381820cd20fcc3dd232902a60fb8cd3014617cc67480a9047a33646689145023e0ffc5368ccb19be207430f81f8815346c43c28e59199607e466f83ff015107e60fb8cd303f25b528d8c821015229b62f98ce903ee334c1ed841107fe101c6728cdf19ba17fc1e484d509b24d1467340a98146017c010801d228a17cc6748fd911c602a490e8ab68be70b6466781f719a629b466b82a1017e17ca536c0a3015e0b7c19091b68be7104c0fb8cd32362339c2f98a6d2c1b019466681a903564d26b6a8ccaa36346c49a2c1b1199546c60d98cdb235f07dc1798cd28be711442f98cde94db07dc66980550316027c30f8e59199629b467381b32da929b60fb8cd314da49dc0d596d494db062c08984d724b11dae09b8ce48be711542268ceb19c20df49704369a55e09ba0fcc18b035e06ac0d98ccb24ee4d1467341f783f258ac057823103ee02c43d38cdf06d2332c66c813719ca1364553436999aa06bc0d481b10242336c666831919ce339418184d514d907e6b06962b19aa019c0578231005a007c11b805301460b6402f8ccf07b607e4315934907fe1dac6758ce519c6336c15584490182163c8d6967c83f302bc118801f0146017c1ed82d9199e58ac66a806703da334411b85f90316337c0fc861d19d2090466c8cd7026e339426c836919c6030422283cb13722074154861f19b6044c0d5927686d302bc1b491b683f3337c0578231003e028c02f83db05b2333cb158cd500ce07b40fc82370bf2062c67585f308a60aac66d91b119d218b437b8cd9026e339426c89b90796030440e8ce30c3e3f6408988e3273649dc8d78c5aa3630f6c16c8ccf082a104c6728ce309b2) (ReplayFast.packedGroup 6 0x68c66f8695013a18c41358ce9004e02a410f8cd7019e44841f285f305b2333c16b91c51036339c41984612c2a3382135c09d19d2087c66b80cf21a1068e13580a708b2117c23c826b013a33a422c8ce30ca20b64667846519ce162c64685a30806068c9388cd28ca32af422f8459014e11e61e7894b086d09ae04e8ce9004e008c135847919ae08fc1208cd319a2010c0f6802f06f20e04b184479813a33a401380a9019e599489082b708f2334a135c09d19d2009c054826b19a6194466b80cf224119461358cd30f4e0b64667865119ce424c66d819106b61d94671844919c6246c48c907c8ca302746748027236e0b6466786512126336a328c4550e4a22e435188270fa109ae04e8ce9004e46dc16c8ccf04d6339c0c9865119b61dac66b87b50e7e22e23b5c26b19ce194466d872505b2333c0c98455013a33a401391b70152033c8948cd521563a9c3db85f30ffe338cb10867121f9194622a809d19d2009c16c8ccf0152230c66b82b72cc909ae04e8ce9004e46dc16c8ccf04d6026c0c8818d19b645ac666426b813a33a401391b705b2333c3288cd70f6a1cfc45c8cdb04d61124671876587fe35fa39fc055013a33a401380230faa1f443d891e9045e4ba467081e519a20df4021802e8ca30274674802701524384b32447994da336a1f7c2a1088a0f942ff93171066206c3d89188812b025416c8ccf031e0a8402a809d19d21ed401383ef2202339c6bf805d0ca21124675919b08f2336cb1d88368ca30a8402a8fdc812b0a8404e8ce900d202540078ce106fa117c3288ce507de4c5c41987b122ba08ba328c06903ee338204ec09d0e7e33ac3288cdf080a49dc97046518ca2335cacb8e591996027467182d9199e17cc92c8335888a063c1f184d9066a00444dc473f8ca2335cacb809d19c617cc16c8ccf1cb2332c0c7805308921cfc66f881f19ca345426c800c866b0f8c19a473f880a1d9466c862119a61014779865119ae02746718e5919960b64667873f0ed518862028621111f49c41eb465185b2333cb4c888f19d6194466c488f813a338c16c8ccf0152420c30b8cdf113a3382328c2d9199e5a6432891d319ba027467182d9199e101466f91c5113a339c8dc8ce08ca3474c66e8e59199604dc672865109b2135c66f87659afe339a328c09d19c633941f482d9199e163c22485f31cb2332c0c78be50b4635fc66f889d06de4d246708461236d027604e8d0b19ad027604e841301a259b204ed5970f6a18e404e8ceb0826396466582d9199e19446738455031e337c7f784df003e011498c8cdd1c0e0dbc669888f0799185e231919881db333c0548193031a03b4673436785b2333c2c79148866b063c26c934885af11141ee910885770b64667844508d2339ca96858b262d03d666f8cd30542015c2f98441004602a416b8ceb08c611a46708ce700d20dd4a9690350ed2206cb7183c481b316ec2fa409d81a233a466c809d19ae03647f7813708263f7c0108ce5023e33749708ccb19be0f7c26c8a8c81b3117405480d9151e334a06cc2c30c3a3aaa04ecd0b19d1026606b8dbe804700ac8d78cdf013a333407980f5004611042298451089611146758ce719c2338c29a842b0cfa1b6c3968ba509021942011c33514b2008c67591eb225e339c96887651cb2332c04c80d9031e1f5a011d12f19ce296496887651cb2332c04c80d9004602a430b8cd70576333c0c7966508c2338403487d68577296430b8cd71cb2332c15d836719a5185e8d78cdf0576334c303912f19ce296496887651cb2332c04c8eb5227e185a52cc7650576334c8d78cdf1cb2332c8e48ceb0c0e0bcc66d82b7057a335c66a8eb52dd242ac67187b710424aa47038a58a3930aec95b47659cb2332c66c91af19be13643b542bb8eca472415a8cd70f6a396466582c119b6066c15d52e788c25ae2968c023015202dc2f980b508b6338a897c02925a2334c8498cdb25a2334c8978cd70f6a3964665819d005208d415d8230a5a3396466582f319b64b4466b90e1217a3362870ce5919960adcb6a436785e6336c66c836721c147ae04e8ccd005600a4033806919aa47ac67052d19cb2332c0ce91af19be137c04c80d90f6a4b9c67587d70052019c0348cd519c24b44995c6812cf14b9e3da8e59199606748d78cdf09be02643038eb50c2d4b4604e8ccd1cb2332c18b96d4a3d7118c340826f02a210aa30bd1eb2c4a0f3204ed1af19be3964665809900ca027466b87b50c2e339c896c4512b01185e30b8cdb25a202a48968ceb0e664d5a30bc61719a629b672c8a6c813b44b4675861719a639646658065235e337c04c802301520ae404e92e7016a035c671844519b2560467382f32dca336a973d12d19d63964665819500ca46bc66f805301321104231846908ba1dbc6708ce719c620841ba84df2a5a0f12968d12d19d6185c95bccd31cb2332c16296d4a25b185c6698e591996065403291af19be114c89692b71cb25b9c66552b7a35e337c229861719a63964665819500ca4adc896d12d19ad4ade72c8ccb0c2e334c66c82f3217a336a30bc617239300a411a51b188b616642bc46178052424c30b46a58e66451a345c35920c1185e2fc8cdb0d1633a430b861d235e337c67584531cb2332c0ca806500a6026406c802b005202a48978cd70f6a08c4b1587670eda))))) (q (q (q (ReplayFast.packedGroup 6 0xd8a671d04b05ed338637290ce99bf08347e74cdd888a11ca66dc037072258cc03c4cd986ce1b54b0e4cd789de4cb266ac32d0e55334e0c4831f2b5533460c781c4999f16b437686cc999b127c2139693099d0d5e2dd836701b2266c0f7804905220d5a30ec61d2c31332e37b856f0d621cd25fdc3a50bed2f9631d86e12165054e0a98159035a14e2117c44f045d2f8e8e383d0979b0b048d14ba5805200b490e83b2973715349ca4a8f88a2162426a83c52d6613ea546c6f70e7129b6885873894bf0cac19d8b9a94b345bc843916491c7113494048c3912e1b1c2f048b981ce055244ec5932776149a413cc49192d207e31e8645156d087e10f881f0c8e190464d481faaa632823ecc20d0f660bc23eac4f523ed1f4601b80b902c246ec0a247b7862e004a3dac3ad099d1ece6e085e48f631b0486647af80e20b0ca1b427780e2118494e427384ee34dc68e82731a591eae240843e8f4f31aca648c7e8ed706b4a79476586460c6c0a9473f854e3a9a351c54d01fe514a328c28522a20baa318ccf7242118ae800949a8c530be426b88a28c4b1f744b64617849e445a2f9c6491549159e1998be288f35a242bf43ef836615fa1e5c25f0d110f1e4cd839d06db00bc2e4826506cf109c344435781160294065901d04d10b7e065808a85b30b14950426b817e09aa13bc2d91e1209dc75d42d984fa09d475642bb8356569a118c0c1236908be1b8927e843f2fec9468c0a81eb1ad435e84630d1103c621091de81df029411840ed8b16159a054c4ef09ea2e7204ec3db1ffd02562cc8fe8804703c42fc80ef00460b7c66b402381de03b4675809d19d2009c01180a9012a338c22e80b505860b146698cdb05e61eaa04ac0ef01e217e404a8cdf01da33ac04e8ce9004e02a422283e501ea0b0c05a84630576338441983752db103be04e8ce9014a033c66b821f19a603bc12092f081df03c40768ceb043e334c3148625015208bc0778cca845f087c669809d19d2033c66b80d119c6025466f83e5088a02dc07885f900ae0b646678023031e08bc98b8833106e20bc40d874d078e0b5c1e588b900220dd466e8cdb10ee338402296f32b1508be07880ed19d6034467180cf19ae02dc05385f9012a337c04e8ce905b2333c05485830b16339c11782a320e2336a117c18f07ca111402b822f102e21dc00883c6845f0f94222905a843f025466f809d19d2034467183e5088a033c66b80b7014e029407885f9004e0b646678357054208bc1f740f1812a337c04e8ce9004e0b6466780f119a617fc10f80a5014e02dc06780d106ae335c67183ef054211141f2822f86ce4c34b13421f812a337c04e8ce901e2334c2ff80ed19d6009c16c8ccf015203d41178cd681eb334c04a80ed19d6027467480270152087c05a845d01ea338a10fc09d19d208fc04a8cdf0bfe03b467582d9199e0afc1628cd519b6087c85542df812a337c0768ceb013a33a401382d9199e02a4117c0990572185c1708ce3016a33841ac85f3088a0f94234837519ce0f1c0c9858b103a1e8c0e340f181da58646754095812a03b467580f108ce01741eb4095813a33a40768ceb2106335c07880d119c61ed401380230bf218ac66982a1047e02543ea87d90f6220e411781e503ce3344021802f06f20df466e8ce1058f0facb0a4095858e33540768ceb2106335c04e8ce90c56334c11f82a10bf203c40688ce30f6a0b646678e5905aa332c138805d05be33443d78ce50b1e025216fc04321f10b1e0768ceb2106335c04e8ce90c56334c11f82a10bf203c43da82d9199e3964665818f1e0e3a9a078c0ed19d6420c66b8467013a33a401382d9199e02a405a829d05860afc1628cd319aa336c11f81eb01e217e4117821f8f621f5445c40f185b2333c0768ceb058a336c0c882bf19aa019c8418cd7013a33a41618cd3047e015414e87b50346338c45c87d110ee110c670837d15d503b604e8ce9004e008c07685f90bfa17ec6698cdf047233540d18ce30be611240788cd1008607b4839802f014a0db41be821f19c20f6c5f340f1813a33a407685fb19be17f466985f901e20294a94823281e3027467480ed0bf217ec66f81a319c611242f985fd19a608e466a82ab004e0b6466780a9043e0f6c1fd840319ba33942c78477179a20dc22f874d2242335c12080f0843f017c9388d08834703447eb40ed813a33a40d180ed19c63f6440f8ce5043e334c1638cd1047a59aa163c0ed19c6068c66f821f19a60b1c66b8e5919b2332c1798cdb056e42f210fc21f0472335404e8ce926ca4d8c66b829b19a209041398a5e843f068c66f8453013a33a40768ce31fb233741f0836f078e206c02b869505b2333c01180a90c62087c08a8ccb218e58ac83b818f19ae335466d87b52bf5087e34a809d034618c40768ce31fb24e6cb15821e84d70a943b4421f813a33a40768ce31fb2238c66881a319be114c66e83e106de0f1c40c90ad01a2009c0548cd5286207a489082b508ae338416f82710f6503b692c821f1356068c66f809d19d20f942f9845300ae009c16c8ccf1a2a20cc41c881b078e0f2c1ba84d509b233846738ccb01da11848db876e843f068c66f809d19d2087c66b80cf07ca17cc2298695004e0b6466780a90c624484135847919ba102c6728d151066206c1e383cb06ea1354b778ce088f3) (ReplayFast.packedGroup 6 0x1a3c4bf45cf8b9e490aaf3d5e71bc9596e7608ea10c0e3b2a9f5c5c10d4e4faab2ad3090daa488a702c4df1c09592e7b98decac77127c7dd56338d061a2415f965286d30af41b456319d5e1c1c75b533987564ce2b17c3a50bdd589e1008bfaa83b507417656258cb2141c38456218c7e3ebab0ac0cd0266252c268521f8da2141c90f560d8b7e07b42f8560b95fa2c342758b00abff010402f5493a92632ba9cec06d273957eeafd8d3b018634baafdc0bb017a3c82afacd3f02d239ea7d4cfa9269355445ff92ad8c9a2ada7d4cc0b2cba2b0a74cce990b1e3ea27d2c04507f6017c49ec37907f64ab21f0c3e112793e467c88f9b07ba3e92847cbb51776154c5d749b983da010c84780ee802326e400893489cff063c0cd8e7e9a07018c0348d02945f294c517855d144957ae0a0951eabc32cf41678bd4abb713ac62e55cd859e2cea86fc44308e2437c03d55478df6551aa98c50109a144b67da84ce9efb01948964f739ee6137c26b8f709ee73dcc26c8f7ca11f4d8c8479530ab5712dc54744cda1fa1332847d08f26c50e5625b803b07294a9e06092a6a11f010c84755a9894e129401755a797a60cac5c65531aa6207b4acbc043044216e4b18508f83da423aac2c7370b01560627584f51549376e02980571bb5554e78f84d91bb1552626c8f4aaa8f2f14aa48bd2aa6307b402183a504413a6e22484769cc73a6c74786071cc54e6e32c939aaa5b16a40d385a08d5716ec35587c0aa531ce42d280d50b412e9e7898ba70be9549605180a50ad60d3439d4b918e261c645c855159f72324c63184e7187954066428c590ab2328aa7fd109187d094e5cc8a0b037e2fda0f5c1eb054e094aa79c5c904ba1a12a6fc54d01fe4cba8f1d3c519210b1e06182c6a3a307e48f191d0a6ef01bc9bb447387b611ca502c4d721c127de05180b1091127ae4f58a0513ed17962d6820d0bc9515ea2b8c888b8f171c2e490fca93b33dc37e4fbf9f6e3efc9f954878e263f3a6e5c193033a372a749d4871d26161c60840ef81de017aa43c58918214ef622493bc8ad315a429e5471a0124382895c0d7091135fe6bf8cb4a19746e489595f6848f432c123425f84be57926f5c4d509ae37aa025c43b009610d2a2dc20d260618fca435451864a293aa23cbe30c6d179631f85e4a86f5a3436a922aa867142492b54318a12494aa0cd361074a19829e8c0bb0fad338e671835ea783567c8169676a77706b40ab503f85da40fcacf534f86564d3a9d5c20d2b513cce02f80cf01a23cca851c4f70e05426615193372132428a9cdc3a523552d4e1998b52a72b1544add538f9fb258ba450c8a1277656ea9b9c0cd22894d6e37086430dfd4d5e32a9312a6ab3b14791823b1dd14d4e1928a0aa69f57ac1af534587120362991c3a501b1427e2a89322a0a71b9419592c105da1f6c3f287dd0fce42d445f880317da0c1c829835f06ba0a8482680e1017e044c84f8782a6670504b5b5323836e02b298dc06b05350d4622c835086a70c7419090ef06a54c66015802102194c3637290b08d571aac8ef53058282549417652d1a5a21e82978d60b060d4bb64fb80ff16bd4ba607f8e1493d728144f5400382ca000a968c77f21c12816195833b14094b1e0db95ac9c2b385496c41bd88aa0a940c981bd21094ade2a592c686a70d4c14d49fd817201ea4fcc9f90a9a15244fe52a996ba03fc4fa52a18bea0fe42f849f393e603fc5ad529d99621a34651528d855a0aa476c528199264e3c52750ab82be55f25c0ca3f185e50cc6504b45968a2e021b4c6d30db20da23c0c307060a43843c090aaa4ff4d6cb0385a2a4ef124c2ae84e2a4e30cec39552598676228a640cc49190143f60828109005d3aae0c690fc81ab03547554fe989d23fa219ac0c1066934560608d14a40b1524a2d51eb8dd251424d6c54513593c363478f0ca3931924a0c51c58e2654c219cc0af067146ee2a692048007065c00151b988964c1269bc0d71a6d07e622281f8a353035c8d44e0b8e66382a8dbc5c12d0d46d62e29654a22b118c88a51af89aa57fa8ccc15f2be933ee0318cfa82b706a40ad45218e3214828c4c713288d45ae3899546a2bb1bd49d5514b8a9a4d3a8a4c6e126a544fe3479500a25f1a34a7f42898d220a22890c69126e50ce61a28338a217160ca8a414f8aea053a884c54d286944069999588a1bb3ffc86e843a8ed714d43b55055809a415287ec0b92db543860ca965aa1a307341b550c781764c8a6bac3e11ae9431624083a5086942f6209840d260d42b61608236a10f1c0c45a887d116e3434a3888c2a1071644293846b083210d24ddc1bf137541f63f582f6a0ef15647ee507384561832838c6ef2075416e2ac96dea097431499650358dea4f44976914b2625400619d95e09fd315249e04fdd837e02b27ebc50309950e6e1cd84c89e2b151c0a094de9e1316e49154f078dea492a779c32b060e057c9d24eb58cc217ba755c45d05b13a9e98d93509cb3195ca4e44c181fe1302703ce9d0712507c45a95cd1165370663f814114a136fe78a8d4104ea3ca26bfccab0d2e32ba69bc45d09111eb611d87ac9a5b15cc35687349a3b1a9c8ef4d0b85360c74b3c47c18d121a0c15f86bc898f019c3e0404f809e131a684d1e51e2533aeb6591c699d309940ff4ce79db20c0c76f4ce58de6)) (q (ReplayFast.packedGroup 6 0xc9459f4b538dca1bfa59fcd2d17fd297e5a98a5f167d452635492dd08be477a5a9c32b16a5175e2eb91dea097152c8674e658ae226ba57cc4ef15f1381e24596128c4b16b43708e0684a7399429642438486094c67282530c4a090c5ff904b1816282c2a5854717ee2fc418d832102ea2bdc2729444a0972ffc8a483112096302a8a4d14904a52576b3d873684a71894121920904a6282c2a5854717ee34345f8425384a60c445ff8a9112ba337a904cc0b17fe094c7d486c3239f0c7457b5123abf202d2129cb990c4a448c8e78b5117fe094c9d58a90a39f1894121817516a22ffc5058a9117e20cac999515d9f6a132a897d5290e6905d624f923d2c3615ac0ba51238486142c2728fa917fe302c38188b50fba3f9e9818a909d3b1a9c4e683d12d2135a60528fe68c4b0c8c3124901920256fa5f1d58f20d215c439c4625863e1892579c4271ad12bbe1c494a3241d189612186250a16523498f83890c720c9457b8bff15db1a4410893268f7b1bcca94943e8c4b3ea43de824317fe2bb460587bd0c4a0c9457746258486127c3de8be3064a1892576c107240e139460584cf07121c0c45a887d1a522f8c74e85e10b561c0c45a885b064a1b0c5768af315e92bc6a0487f495df1b0ca3b84ef15d918961888703219a22d43128af10a862bba7cfc6a71f912f8e38f8b51274a302a15dca6d05761ce2504d6cb17c51ef62a782428f731b5436c94468a9f4f84083850503aa134421985a88487153c18d82428f0f1b8c867420b84164d9c16788850f7a5882121cbe11732153c3c3824314122ffc5058bf70f72257618e8d2c8f7303fc18888ad108a476c5f542438f0e25742a7831117fe282c07f831d15ee2fac108848d0a224c7c548865f043a0b7431c8f9f225e0b3c3128ccb0b56301c6c087b90d4e4c64121822722b9412e7d48ce095f3154c8254af395e22bcc35391df261210647d88aee92bb153c5ff878712b928363468c0692bb0c74696895d15f22faa4aec54d12ba2834a0286c29a5b1a4457b4af9863a0c446968a0d15f20844a6f50f58ad6488a696c6e309d60c448f84787863e153a2ebcfff0c6d15a690496da8a9f2f842eb854f0de61e1c1908569239e28245ff8bf714162bdca6e86911a5a301c2d782fd25f218e487a4d2d8622109c6968d1d17d6448c601848d071216b48fbc6ed11d5448e21394c1203915a66b585688f0f175c3c391cf14122ffc5fb82531732282c18880ff17d6123427391db2296484c423846b0d1a1e6c6038173084e448a504c54d0a9228228e7c787064a2ffc5fb8af70d221524a6d47878a9e1bcc2eb85112dc1173e8e7853c8a9f302c5ff8b510bae0c445f0854f0ad62fdc9f28beb0a921b8c24687870b9b173c2e685d911d51e1e371848d23ee1bf445a883f252e174c809454f8f0e2f845ff8b510bae0c442a78bf727ca152494291498d2240661908af68a9f25a40f0936f1806153c2d6847d2ce256fc19086d10e762bdcb0d92230d2a04ec9698c068f0f2f845ff85d70f0e15442b58beb0dc63ea45fb854927ca0c448fb90190d2256da3c3c6e51f522f842eb8b5117fe1e1c5fb854927ca0c448fb868d180e109c9118d1d0916452460153a597320c447db832b116a4e946e195b784a641361928af68f0f51bc5cc86e51f6e22d43f9959f1f0204ec124961b19b2122c60385af252d153e0ef95bc82c7567c1958d7b209a0d7c0708163028a1e1c2a7536f8dee332cb3845698de615acae3939103c20d1cb38942f298e15a49b791cea79708342d6944d2795524e288953ca49709bcb3c82bd0e6d48ee2e095b68baf2f84a4985d70de62fc492584e5064648eaacac2490d09524e5f08b5129262fc42a28bff15ee1a44a6dc21106223f3aa49cbf1064a2e6450580ff028240fa2ebcbe11f52175a91dd2e91415175e6058bff17e2151424783110dca51bc78586fd293a22d42ea85d7247551be2758beaa2931b8485985df229143d610880ff28dd421e38e871b0c76421a1e3c3c7075a266a1b6d59521e90c463898c0d2da2524c27296b906da0c445fb94db17c1524e1888be12dbe524ab28c42706ce594429e54938e3a1b2450580ff25a9335e7ff9694981316ec9844bfd8b821a9c984436d8ad65b843689222862b15ac36a86cf0a7219f4b6d4311ad72127c18884cf25ae5a6418a8bfd073a0546b0e815106d92ff6b5c8311093e1ed25fad1530db52fa624f9232862b0c44b5c849f2b8248f428584cf0e2a30245f48bf519ae0eac38a8bfd2d72127c18884cf07121c7438d88b5116e21f4a4988c286235ae4b4c83112da21bcc285849f09921c2408492d70b8e109c36d853f05ce0c541d096d5206d343637985032dc10c46b5c8311093e15ac28284c9241610b42d04311ad724b5c07c8d0d0b8e127cb4c96e30a7e0c4434456e3ad7203e42138d0d8e3a1c5438d8c0917ea2fa42778d0cadc315ac6b595292db55b7e18f9698abc71a9caf156db8ad61cd2b6cc3490d5e1cdab6ac6a70cbd5366a6c8a90ada31c5460356b98e2e2fc2b5bc6a71c695ace2b585a4ad331c645a84fcd8e2e3f32b43c39d099159ae18b8156a3a3137c8e8566581f242c295fc6c10d924afab2ecf4d1dd2181c7b155a381fe512a7c1c1df22813dde22283c49def3e0c77b85ff1eed490e19595a31f0137be7b98dee92ff) (q (ReplayFast.packedGroup 6 0x2e0c31d8b7c97bb29cc3248b7c96e352ac6174a9793e2152c5b845f3952e2f74a1d90451e161c542f993ff864a52422f9c6e529ea4ffc2f994352bb540be7ec902ea8772f740ea914120892a5e5ee9045152e41144c090450c7250ecb139442a07315ac6658e350d6640e2b3cd6a3154d588662c863b18b93c56249855d1e29576e6178649153d4ffe9ff8c849e17327c3248abe97bb3c2c5ee90452cf2140492b81250b513c2e78593052d4203fca1d92da9e1741144c08f0b0e3e1c74b4c864913a6153454f4f0b9272192455f8a9f0e2a16bc7858aa6927330bc51f80ff28361f8c422893918b13c2e275848d1e154fd62a8902a9ab31bdcb704bdda7ea2f74a2393f517ba356482255d7a026288a9fad045290a5884b3f4bdda08a2f74b4a95db208a4fd494292db29fa03e4aeb4bdd97ba19245d556d1948a18ec51f56c78e2a327ab5ccc53221252a2b10c4e524a65882aedd5db2cfd5a864e9864314895a66617892f147d59e68228481208a59e426690451ab259e6b3c9695abb6192455884ef154d59e6b3c90452cff4b6cb3dc50901f2495ab3ccbdd0c9252145d55621ac4228d42a38c6aac4313bc2a58a22abb732142778c589ab326046ac5485a90a28642a58c26a90b15242a68a34a7d34fa461b543b9d2a190caed8c32a80b30bc2758c5892e72d744b9832d16814ffe3248ab0a7eb176ca21439b8a12132c284839b21f92d1e9ff940495d32ba45a34c238e321c545384bc1a8764fd24f0c9e12c2e308a540cbc10c7619245404fc5809a00ba4f0c9e129090f3e1e7857898473f14581868f18592fbeb638bef184541168228b9eabe71bec5ec54358a9247c2653cc33191a329ca1a8a4495f71bec57d534989de2faa87bc0f92b814116822863926921bec87b8afaabd74f8491e55d98a8e31c2956cc9f165a2df4a608bc4a08b4d2431c904521ef16e48cb50458c8e4ab22cbc4f91f6e22fc40488bd10ea1b9482281bf0a960cbc19890f70b2e11bc2369084ab034f9ca215349a6922f849a4864d153d51be5f181490ad629b29a4d3492b0251baadfc2092885560627b9349a69218e4ac09442ab6f0c7c6488bbb164a53045ba55af8e321c545c3558f84122a42ac0c201262554a6603868f15ed536e3ed87e7202d533e36484ba982713c427b8c12a983093c49054abac2e0c9451f54778e321c5456954679ffa1cd2885d10b28ce151458a4aeb95d6461c39a5457873e17ba6accd590c86317461990e914894c1654f8643186511fe23f856f225d2d2638c87151691465e1d585ee8cef093cb5091970ced32a6389871519513ece389871519613a5654f84eb154d35666ac8baa9c9314242644bab97562a7a6accc4d0c86329e6198549191931365588549153d30967d98a62982b329c3478b3297572ac4a1a89d2973f2e7c548864318052e7e326864115792d7eac09304954b356472481611d292a5e1d494aa899b0ea428484cc95272a9454984ef152d2a9627a84eb189a190c5524a97984a190c54b4a93982a190c5494b578e322d7a5aacb5509de2d5a054c0a9175613ac5cf44cd8c7256bc01385ef0daa16fc2665255875649529b9d37302712f6e5ed857ea88f009c31c9339ab5e0eac99c85ef0b7e43f2a04cc130a8a310a5e0cbc10c8629faa02d45718d14ff6af98686a7f304e402093f8a7cb141486b53e1893e5a4a9d5c0a3299d4e9624f86daa667572446b45f38be64c1432493f4a60b2a4c2778a968be750ec27584f50be50e762e284cb09920e7487e45c589423ed487e83ad09a1170e2e285c2a5bb15fc0d6853e8b871b542e190fd09954b4eb3f84ca95371b7c2a1855515354b1e0d980b4a583039c0ac4af98a862be2945c2a3210948660ee82d8a427124c891c547260911fe2878e6508fe448a8e4c5472bd543a62a69218a1cf15342a28a2a9fcf0bac93490e88d631acc35880b49f5b123407f939297bb30bc5f78bdd19092fbeb63854d14612f7637d84f517012bee7d48b53116a1f747f38bfe93b3175467049a9867656e40a095d911ad232e19d95b90aaa235c05692f52a261fcc0e0820d115f232c7c0478191aa4b1c3ab474393b22f72183c307181517362aa8fac860f3ea41834521867605042e885db11550c1e3a1852104862d44606833b16a64c9445a85510fe60c1c09d935d0b991d0e7d4832302ba090c52f8bff16a622d445987f30fce2d443728307060a0be417b82a70f023464992845517325a9c3a880bf0e851e06361832515f517460a0854717dd1736505814117e114866058be10a422d449098bff067617349458a0b0c92174407f82ed09d64b043ed87e7216a1e022e6c52124261b7c50580ff216114865f08b5124262ffc29085cd251651bc2e8c64906761b7c38090e7116a22cc3f987e70ba21e063c08bec8b9b484ca37833b0dbe26a446988b5116615443f987e7114e445c09d853b09164a5c2d685af239251144578bec8a43484c5ff86df062214845f8848f0a8a51bc2e64521a4261b7c29092d324124e62969c4b52161484e1218c0c8e7f0cec36f8fbf1f6e4ff445a88b3117e499c0c987f30fce202422a911705ee43a405f873e97df231485a88a68a43090c5f78b510a420cec606452197c21b941218c0d24ce2fc437e88b5107e4d442a285210ba64e625f7c31117ba2fbc2a290cd2413) (ReplayFast.packedGroup 6 0x29ea197c0190dca17cc37f88b50fba51ccb7182ec842b124ca2640fba8e61b9437f88b50fba0bb401c88b30fce1fcca60832b2b3e2484b7082f901c207a410a8d07020500662f9833101f61b9437f88b50fba00645e081632a760cbca0d9420865f1b9437f88b50e2a4e14a1a416398261d0a07dc33106e6278428e85830be61bec07d81630e3e2e020b1c7150be6160cb4c80fb8dca1bfc45a87dd05da51cc01c88b30fce0bec45f880911261fcc38a868d0b5e51e48f98497227e081c33991f1241e03ec2a3816b0a3612540b192030e8a0cbc3e1882b21da5254a93867893c3147419886e506e617cc38a89ef17de47c45b889e093df1b9437f88b5117e20243f98497227e19cc538854b0a8e2c040b1831d13dd14761b9851d0be60c9418f8a548a3b05741b985f3092f1b946bb9479007a1bfc45a889323e616bc34688b30fce1fcc3ee871505da081c8f8920f0ce60bec28e8495092e4582198c33113f61b942f986ff116a1f7417680f918b250cc8af49fb8be60064198c6e50be61bfc45a87dd0e2a0cc452e89fb2922338454b8a5d15de27ee52e833106e60c9428286e50be61bfc45a87dd0e2a27ec5d491f10cda0c744908b7c97531b9437f88b50fba2a5e17680f9130a576451f4a5d8662141437285f30dfe22d43ee87150b5e27ea198c5f30e2a2974a488a9706622a5c52e8aef863e4ab254bc5f315dd29762f9837315de1b9437f88b30fce22d43ee8a5d2dc229be195831d16f90cc61988c8494bb1b941b985f30dfe22d43ee82ed01f222cc3f382fb15de09c43ca8715064a50cc57d8a5d27161d249c64a5d8dca1bfc45a84ab117e20243f991f1066228c42a38163063a2a5a198d6a3147d0446198811105f1295637286ff11661f9c45a87dd28e62954a60832b2dc2297252aca55293629ba56ec32b2b3e057cb5349fb85da381c9074749a3de165a1b9c3730be62b744fd874906e62e5c53c849f09420eac8509402972f14145c9c90b2d821714b464a798a0a5a324fdca7906e617cc37286ff116a1f745cb89fb17264a125d0c56b1c692e5e4ff941b174127ee1ed86e50dfe22d496586e525121bfc45a887d262a00f444991f30b5e1a3445987e70e2a081c67082fb115227eca5580df092a407a53cc7490be61b94282930d01f213441c4928917891d2653c83730be61d2456e86e5172e1d2e37e88b50fba0bb4b7182ea8e930dcc53c85f30dca2e5c37e88b50e921d2a53cc3730be629e456ec6e50dfe22d43ee8a0328362e8a53cc37314f214241d48a7ba4a25a3448584a10b8a500cb6090a094f31b942f986ff116a1d2c37285f313f31bfc45a87dd219250ca3a5c9f90e9629c638a94168e972edc5d0910913fd19de29a81ad21190dce2f98a7106e629e456f86e52a762e4c37e88b50fe60c9418f8a7b0cee1d2a53dc83f0fba1c543728ba9115216ac53d935115b30e24a504a7b95ba526c53d46778ad65a542f986e50dfa22d444987f30fba1c54867966515b238d45a58ae50d2a19dab32c4b105d92b662f993d7179529e656f953b17260c9456c8a7928852b7e18f854e94f3082453c43738be629c4a9d832506e62b7c8afc4f115f52b7e37283250dfa22d443e87dd2d2d29f6372966494e329c405487150dca17cc37e88b50fba457c1928adf0d1e1b94a4d8a7ca2bf17cc3728a710e2a2e8c3ea83252d2929c653894f5172d29c65388107104a2b6e100944295a7154c8414a718be61d265778bc4893b0e243e7437395b644fc5d640198dca1bfc45a87dd05da51cc01c88b30fce0bec44987150d1a16bc8f99289040e29c4b378ce1115203ec2a383730e92006424e881509e20e42538c0390dfe22d444987150b5e47cc94482071152037c1b9915f22c9298617585f314c25b84a4d8ad294c329849218a70953b30b49818a9cadc7080407c8824adc31b94175875104762fb2b6fc2cf16255b5654f949b161129f653e87d514f15a8e2a590cca50b1b9437e88b510fa4c5434688b30e2a083494294ab14f15a5eb4b8a7f29362b82b4bca5726295a563478ae48f8f2e3ca608b3c8e972b945ea8617169519ce3468fb711661c5437294ab23e114764b6851b807a47cc2d787150dca0bb4103920f05f60dcc06f874b0e921f1c24e851b0a3a19cc33c959f055643b2b3fc0c1297559ae24693d6ac3f2c4c9988b64a4ef0f541bf84c8a05f141481750399ad640e2480c6fb060d0d0e1a189009d37030c74d521d8dd249da5d2c025174903b622380ec870711841c14d039a064872a2bc1ab2cd5340e2de945686d30194681431386260da2a9cc4a12a71420e2a190828c531ba4314561181c6587a3d6c2a10f5947fe38a91fe97cf110c5f353bd8d1a5a5a95ec713257946263469188913b150c44e47d58a921f52006c0530019254615293bc832f065c4a84199833258428b5c69122d540d63299034974b007c5d2564d817e5932118c193046103b60c980ecac4f04dcb3943c7a5ae0f1ab02c0692c0956de38c8fce95a70cac5694aef8e0622d43ee887d0e2a16bc5778d28a8773d247a783dd1eb51ee636887b8a18f018c8634c0fa90a50ec7dc8c0ea95716bc94484af10c550ee18f9484a86b30bcb378a3e981f56dc2a48ba3186e2c24a608b5c973b283c2a38c0e9717150c2a58a2a93f72e74b3789fa82eb2e2c0ba8cfe9e17)))) (q (q (ReplayFast.packedGroup 6 0x2be233ccbe90cf12f1e96c8c5293db08d44f6960c952b321c52081bf178d165e2cb85470a9a2a527bdc7170e322b32782c14127812e2e31c91ab0be503ee5c580fa86730ce494c4cff8d4e5a7cb5b94e504b233fa624cc49236d3a565b98c849c9750bc21d4e07995e1a346504de5803e022a6bbcb752b3e2eea69ec3ef2ae111fe287847e9a0f1a2434186af253133fe2b8834c99671c6438a8b88844b3f24112873692bb0d344ae440f881e169a5bbc32b16ed103e20785a49903055c0d581ad0e7131ee2ba92c8808f500c02382df011610d4053838482234f9c0884c758b562a5a637c4690f8131a616f8434989f1a445994b2396461a440a08b1a8d371a6c2a685451459277e4ef854d0a8e2bfa624cfc72d352bf65b9869115f92f0e5be869115a92d86acf8bc31f012d565aa84eb09ea2d824efc9db0a8a277a609c56b062a43d4b28944e981f2dd42a48b5c97df534ca8e4b4395ca1a445e24b0196020ccc5a14bc3849204ec66c4bbf8862460a5dbc04b014a2bd49fe4bab8aa21a54b2a4ba98dfe22d46e18b3c96f717043428fc70c5d2de6924915b0d0529865308b3a96e71a4459244878a1e121a1a8c35107ad2dc62a2854d14392dae90685f493ef10fc21e89f71683034484b4b238d22279a58cc0b328012c1e2fe85fb1de12c065bc832b177d2bd605280a70d792bbe375872920fa236243fc71329990f861f0887f15de3e341f18f8887c33e441f08f8b07ca3e1a577c3e907be3e5a571d6a518792a761998b40952f1a24133868295071c5c38c8b6894f71c5c38c8b6c94e343c463a489d89262272535cf7b0a7529863488ca0904f31244138c810aa6319a21cc06b00e210e252ec96322a5295637287d49497378c79c82f31dcd000e79a8e4b1e323dfc6de80031ab528f601583b293f7020424449ef9ffe4a6c91249edac561874af245d199fe32cc5258b890ba231ea3d3c7a7180d27964f285fd0bfe3d424f2cee30bf63bba4f0c02107a9272607a8684938f3ffc30d922484cf0afc13349318d0a1a1c038915291871cbc37c42238bda088a3a5d5a11bca3d7c69e8f4d1eae47447a347498e921d2a449d185253650fa3e3c65312051e9e9e38c0c8e97314464a855d0f4d1d26a6495170f4d1d0e7a88eef0bfe3d9a34dcc1f0a8e286233cc82512160eac7829403009244b4b60808b014e032c21590208ce716cc34b945909aa1822197c32f24ad165e4e48545138d14768738c1b0a8e284a28dd59d21560bb2183c5ab27b905d6485882524560414084920c80330c1c00c86e50be605d4a3990b1040203e441293ce892f279407f8b0682eb00640ba86e50be6125c37f88b5116622fc3ee87f30fce202418f8a60892f2b8c37285f30dfe22d43ee949b15050c1e37283070be61bfc45a87dd02ea0064a3990b101f2146c24b851d147a506c616898529f231bc2a3949119c114762f986e5216203e437f88b50fba1b0c4f2941b160e2614ae08b192a06122c2a389d91151125e18f84968a3700640ba8307092e17cc37290b101f20c7c64f86e50be61bfc45987e705f622d43ee86c3260624c459189e522122c1ca19859715e9125e37285f30dfe22d43ee87f311661f9c45f880914c10c1e00c851a82eb0c9400c86e50be605d418393cf21610c1e37285f3172613943a5417580320c9437285f30a361bfc85888b50fba05d428e80ff153905d637285f30dfe22d43f9887d216203e445b94730df650cc28e86730a0a2614ae084d109160e240ba88a9063a0c1c33c84970baa315c5bd84f11de519e62a381672b3e2daa339c6e50be61bfc45987e705f622d43f987dd0f2a42c413886fb063a0c1c6278ef316f62dcc98187488a3b17cc37286ff116a1f7451e930313a1146e5e186e50be61bfc45a87dd26062a0a0bac31d02e9125e2f98ce1118653e21b9c6cb097d086641283ab2d820864896432f824a450207dcc690a8e28c200cc0fb09ca006437285f30dfe22d43ee947305da0804197943706e60444a0d84f714150dce37286ff11661394a1b88bb11121c544c083a50bea16ac43184ad182e3a5461984d320e50cbe37285f30dfe22d43ee82ed28e6080407d84e500321c54a1b8325065e54ec08884b509ee54a4867432f89ca50dcb05949b16bd044660b84f117c103ee0888019065e1b941b985f30dfe22d43ee80fb092e585c4f3949b13a5125e2f986e50dfe22d43ee96d4892b0e9485087aa81f703ecb0b86e50dfe22d43ee82ed11661f9c28e89d281f7172c18e86e50dfe22d43ee82ed0fe603ec77992a88223146c00c832f0dca0dcc2f986ff116a1f7438a947305da0804a9d8495092e12c42a2920f27ae16ac2fa85f10cda1b9437f88b50fba0c94a6a86e50dfe22d43ee82ed01f222fc404832528e622cc3f387f3063e587c08886730f8e0ccc7df869b202e4fecaa596e1123651b2339c31f20721bdc2b58433057519b637d8660892f0c9418f8496892b0dcc2f9832502ba006419785cb063e125207dc0fb13d9125637286ff116a1f7424a80fb293629aa28dc51b065e1b941b985f30cda303c38a91f10d1e5ae44f3466da90a1b9437f88b50fba0bb445987e717561476b70832b063a4aa228dc32f06e60c9418f8c0f092f1b942f986ff116a1fcc38a91f10d1e314cb0f8ad5091a2484336920e892b03ec56543318756) (q (ReplayFast.packedGroup 6 0x40fc07c80ff28662b8a318cc13286218c2290c6e5027a191c2e5890103b600643e2873f0b82229c4578b6f126e0cac2908dc118fe567c45585470ff6176c39045218c92148455649378b962f72457c5c106ce09245ee8f8103721fd4a189029283630fa453cb4b17aa148419d8bb526120d9c3e9c69504924e1a39fc1db0f8a04f4324863b0032172c5408cad17062bf439f8b61084e13943fa95eb2052506c61947c5acb204f20dccb6126121fec34a943a827b076c00c813d037251cc18e86e50dfe22d43ee930d01f21b0c3e285cb126e480ca198243162613c43da8b1b0e2e151c24989d9241d1ed6a9c849f0f6a05423e2c6c3063a279a0dcc6e50dfe22d43f981b9261a51cc361813d03b61f1453d87d3115217542d690cf0a8e532c58d8f9118ed1f4e3e98add29822db23e9cbb509262eba3e2c6e50dfe22f443a88b50fe651cc98681b9027a076c00c8c13084e34743e287d315ba4aa45ba8b651706127c82584ef210d1f4e5a592b717751f1600c8c130fe60834372871b0baa22a424592232c3a154409d8d77150a2b74add84ef16c906e637281db0032199437f86c328e622d410682070fe606e20dec6e50dfe22cc3f388b50fe60cacae58f811f7e5a9c3a881eb017e1f143d18cd083731b9450189f51f020cacb5387d30ea104f609e81b9063a53320dcc13d0dca076c37f88b30fce0bec36188bf10123ef445a87dd26060c74a3c8ae5126a497caa593f3037a263a09ec1db0032275c13886e528e64c3437f820d116a22cc45f87f31f7a1f9c40488af027a2b745c786e505f6552c9f9898f24be405c05f82a108aa06e44a69084827b1b9437f88b511661f9c9869473040e084c5a58bd50fe64de438c86e50cca0ceca4a9117114e2fb417c85ab03d604f445493e70f8522be0ed86e50dfe22fc40488b50fe651cc10680190cca27ac501835f06ba02fc45789f493af076c00c86e50dfe22d445f887d0fe620243618ac9261a2b941af89d713ce2b740b5939915ad275e98686c30b962d845e189d702d62c544f44b23a7e62eac92f4aff8b5a51324d1c703116a268c866871715fd076e372832103b52bf631d8cad18ee2e0c2908a448c6318ec65341dba84217cc32385cb03b6090c3188b2307460c6c66694cb15f92c8e2e586390be6191c12186fb0fde597c1e7c6a70b820f3a57ec6390be629ec62494d28fdf17cc2138fb91a3a5062318c5cb0c8e3dea0edce4d03b6325463284ef282d076e72694210b96191c2f981db15f62f6ca6585770e921c4ca69831b074617cc31c85cb0c6213943f792570da24b045bd869510fe17645e18b231c7518c69c185db0c61076ea10864903b6533c4ea41dba8421924389948524222bf444b902903b5534e31d89751665533ea7f8c94a42348449c188b50d2252ae3ee92029c9b508432385cb29552ea638d871f1751060624083a326e2140472695310b5244440c08436a8430c8463ac6c32a0a51ca58ac49f084e3334b648389005231d42f04b0d96422c34a108b14a99b299ca395301892e4c027bdcf83048535be44d8d6f04223dea905c80b21fd2f6e213849f0746482cb0e81ad17b5532ea6585430a8e28d2a65cc6b0a9628b2a64cb250a96279aa60c49316c94e669cc90c3116a1c4c6e186df163651cc2ea955b115152ae7c18afaa92b430c45a87f31a32445c34a9594a8f3172c4e2947299d30e3487842e585ca33a2a27cfbd0fce18a2a1dc8df27e550d61c494298a0a494267fd5e319fd50862d68214a83318eca228b3296531b0c5945417a88a2cf24f4d39928022c2c07f89e8a80340f436090b0a7f714147ec925099d3172467452bf8e3a4afa1c1c6d507054fde2509686a43f487cb1247818e261e02290c7170a41416e374905aa7cf014cb0842538a8e094a5f3c37117cd3eb62a68fac8d5702cc35553dd824a585293fc0e724fd3a4e2a88e928fa306343e853cf845632329e3d2c527c94e3635394e4a71728fc8848c2ea70b54cc65152cdaabe2cb2962cfd902561342568d2c515a12c769cc8b1d11354b2e09b943aa59313dca6552af84123aba86fc0bd21bd4ab6ad790cc963b1c5c58e4c618e261c5463050f5907e43d25adc7190e2a2d6a944c48d2b9d4a16ab58ba6a4970f4431b511f8a0a50f49f295eb223d492607f86c52851384e07f8e132835480e584941b13cd076e54f941b13a507360e681db20e547fe213930907961f0423480b10b9d297e9d88a5f077e2ba28f3d0bb23a60a6a8e8c2a71191458e0d680b4a2c33af476f823b1e35457e1049472a2b713dc188513f884e4c243e08af508ba012a896c4c113cd44066198c17077e2f8287ad4cf113543c627b9350a1db18e49b085f2a19306748805003a0062c927c4cf89158542ae9fb843e89eb298474a8afd09ea30ba055c06f00d6028405596d29c9750bc72591e70b5141f635395e4a0e74e8471a5021826258d22ebc5c10bad3e26ae68bd29c6b1abc35680b4920f4ac448391fe8c5b1bdc35396b70e6e3e248b143cf8dee38d439b862d03660f3a80fd2af24950d161a295c49f7f1b949664f978d4e58acb4f4a1d8492284620c9182941f2874507849314213e4667f8018938f19544e3432f8a020cba7c6c0f90cf13e262308d1c9eff5adc2b886a729ca0d3415e969e943b123c2468a1c97d3506406c4af9837e) (ReplayFast.packedGroup 6 0xb9c18c4dc39df2135c6e94dc180ae01a422587688f5b079c3d6823b2d61295e2fe823f1579257e52b895f04122b82159c2b326bd2f3630e8bcc9aef2f1451f81bf19092a6654c8b02968f234c00c4a7194e22d1c62d4af9863e109ca4c8af89adf47fc89f46aba3061aac94c4d538476474c78f4d2d8422469a504ca0907a1349e0838c6c99d302948d94cdd8c364a6a66ac3dd19b926de3bd881709be11444db9346999b53440f84a71968e29c2662cb09059e2e8a575d1c715d529de6f58dee94d329a453b4ca7954e31beb6f8bae98d31a9c2eb4bcda06e2f34a1f4c01816644625f6c22b13c52f76b159365053528f600e8a3c903f2f7440f864b19352f7640f8abc97b70344afc4bd7856e40da5d5ca0b18062d447828bf0975342b4b0c903696f70eac2fb4b739dc611447754b6f956e0b3c5964385870a17d210bc5bf042e17d21d8c6d507623ed25abd0bb086d2ca62ac88da830312042809371030254b40258580963b58ec45c95c08fab451c3ea4b17a30a58a41ea837f0a712c56b14967520de10d2586c5bb227d2bf61c4820101b12be62dd80d9084e341a579c5310af12b8e2dd89c891b71ba4a2c88db27652b761c491aa95af0e248414acf9fd2237466a4acd9fd22372540d695179d29eeac5843a913b154c44e489f8dd2152c389814109264a0c879869510ba218444f87fb0b56577a43ec69110f90a0e5538283157d2976106941494b72eec2a48ba294ab03843e849fb8d22298a025c0a7084211f402543a7874e02144cd4283891a13a414149e997d630346008a0a93b31c4c5ab4649a66647aa2f0c6490bc1275e1888af71a5a0844a094937933624dc4fd901c85bf012416f49cd891a47da441cfff21ba10f2324c6c90c92220a4d1c4f3091a156482c490198d210f2457d22326120d9cb0e93ab035a4dda455cbd71da521f63898211265d1fbe34890048fab423402547b1a1764514068843e8c9321149024647a2923a7231bcfd3086d18be39f80b48c4b021c1d387aa8a4302cc162924a88f356ccb6180b4880301bc98d43b3808a0eca085c4011202042a200c10b08f21204088840088f304f4085955d080304f419288d30802042c37d85cb08f2120433195512ae511e609e810b2a7a1006085813d03aa234c16e858302ba1bec2e5850f0cc65544200859905fe087473d8f271eca3b2405f8193038a1e7c3ad9337217634fa200c13d11a60064085850f0b962bec37d86632aa210041c4850505fe08745d286e50dfa22d43ee87d50a420c7c7bf84788a4321f498788d305ba08d4b398abc88f3234c1a78f3f0d862b22200c4351ffe4b2a0decc6f0d05042e09e83250b9604f4085864715f619244e694f516bd042e09e83250df6234c17f813d0b96087408588af29ea2bec33184f914b63b22085c5cb043a234c37d82ff003204f438188b50fba1f540de94f512c6198c6628ec9163e226c2a194ed093e109c4d192232ade11e408541bd91a61c0c45a87dd0faa006409e8401084e06f468e86e5063e148445541bd91a61bec38188b50fba1f543f985cb05fe04f432e8cc519c20c7c37281bc88031c0c45a87dd0faa172c317863715f618943d884008fab1a443f744018c5e234c00c85c10df60bfc4eb91f10dee1a9cb4d8cc32c561002312c703116a1f742e588d30df60bfc32e8cc51b861fba085c8b31f7a234c37286fb00321f5409e831f0df2189424f842702165874b19814b14b922ae8f893970e321b0c56b47d591a6172c4ec452191a604f400c831f0dca1c7c38e88ab0a422a743ea8b0093b31a445a18ba916e6520458949d78e0622d43618b1c9347127c579842702165874911814b22a64c2439696328c4b22cc45a8d6f0d861c745868543162e189456646378e0622d441f862f0c6e1a4458d8ce9161118de36189a2837b1b0c469959b0e3a0064332813d02ba18dc3ea81bd159d18de469801916c22b2a317c6c32215100631b84010c5d2736324944514c524de059842127fa108422e843485d307c482a82e924b9240656f813c91a70c8c09e48af96be0834a3948ab965229543618b0a914f27343428265005d229621381490a791fbe9818a628f8b00b49db473f9c6a5af231dc4272bd518c69fd93e48a4322945d588d2876b349c3038d5283b73dd43038ef4827b04f42e581db076a006437d85210c62578cb2f463183b6006409e83b50c8e172c57d85210c6218e431d85c5ad3658ac8db439b8a1217141cd463b8c76172cb688b330f8a31da318cc13084e0c7468e87ef283213949294521827a0ed437285210c620c7439f8a51167a31fc3e2c7170a8e25d239fc6490c76172c39f92cd06661c4c4b6944512ea1f6c2a3944f188d1cfe1998905145a279c4b6821122d61f6ca3188cd2082544c94985b10fce0b440c7845521720bda318c521027a191c2e58afb03b60ed400c8427063a18c439f8a51187e43a4632473f8e261cfc8ef869527e6410446b821129551cfe31d85cb2da2313c4978c328c63494c2808bda8a4304f42e581db2a8d0ed6372813d0c8e172c480863903b6006429086312d36347462491b72d2209242138f91044e0ed439f87c5114e3e0481695ca914f2db45b28af916e91f164fa8a23146a13bc490473f975e2ed48478bbb092613bc90b46318c761bec2e58a812da22e0c3188c770282))) (q (ReplayFast.packedGroup 6 0x3b6c68f8dd106f60a94029818f2149013e1ed80d11dce02dc77180cf018a033402b844507ba0f9476d8d1f1cb63b84776806306f61d6c0278eef054a1e3a027c0cf1db6015c0688ee7088a033472d80c51a3e018c1bd87592c9a3b7c405875b009e3bac1898ee506ea10743328e0a8627033c76d80cd1cb6031468f80632c9a3b7c05b83131db20a7c3c7c767031e1a2e0908dd0809f033472d8193009d0c4e34083132222184c3c7437ba68204b46c4404f818a347c03180cd1cb6033c76d80d11dce111402b80b717fe3b941bd812d024236246e8816901b6013c3ae87590ebe1dfcb2687a3268e3b7c0e1868b1dd5013e02793430bda3a825ffc0d11dce111402b8375018a347c0688ee700c6033472d80cf1db602dc5ff8ea1266e1d643b1880b2c9a20e420e8edf0cca382c775858b08e92ffe2f686630a1645d25fbd2a51c312fc60ae81611c32039c9a64befa6f638625b0c3171db1013e02793411b11296e379943f23461cda143ca5b050e2ffa52dd485063e303a143c28717ee52145f7831f1806303c52d8bf116c254d43fa47cda0da47942544287989a16ec6018bf70e3e0824a4d87e10f9a2fbc1b38249050e0b3c52d4bff989a2ffc6018bf71efe296a601c32329092ffe61b854919212fde5fb90028297052c253961c97ef0c94a424bf1985e15246424be1840243b25d5c3570b760d9c12e922f075e56a25ccc21d05ba3aea5a8c4e925ed2cfe93d93772b092876a0d87db206642d486a8a1d06152cbe24780ff22652bde3f293028b9b1bac19d85cc86e721141b94a11849228442964ab98e2651a2548c2fd1cb129de53b964a941b3d6c94a8f5521be34fa505d52b00f127a63cf878901c205144ebc5170aed0666291819892d3058469f49679d963ca413e8d408c0751f455c8209165d173e8fe91ba876306cc93d425f8dea52b20a8c15118160ec4088825f14162b7c2e743b1876218e40a88c0b15f617cc56d93608b9f0ec45fb81510c72302c57d85f326c208049a494428763054412f8a0b181651cc192958f15ed0c46100947284bf097c2e783b1062224bc5f0425f82a2302c2f9825f17c215344b3425f82a2302c2f9825f17fe057433c80f90c051eee8bb82ec8c07097c5ff83ab0762054460594010a8e152c5f8942917ed0ec612f8bff02ba054460589690f7654a42f98603075619e4b6080f907625a34272948f04024c424b3c11124911eee2e7860382a2302c38f8be101fe0444a1545cf84be2ffc2dd8151181648ac8cb851b840218e4a39425f82ba054409e8c0a82a31eec606860302a22fdc5f5872b11ae1f7428d8a0b04be2ffc4b6904c8a3705743dd815117ee180c28d850b02a22fdc2a587bb181a173c5cc9455037e03e4056923d0aaa2fc22e7c50b04be2ffc78394b7180618e42d6832113ad054612f81511732144417e8f070cbe1c420a8c51102a22faa0dcc6f50cbd05463dd8c0d0dd606e4505860304be2ffc4b485cf16a20c7457b8b3f0f0215342a38be117e2127c92793f724a24b4c07c815107123c0460345cf86021eec0dc8a0b04be2ffc606831112ce15442ae85a50b4226bc5f881b719fa173cabe8be1085a10bc401966f133628324b3c1b914161eec606925f0f4f37bc46f41b98c06097c5ff87bb181a0c7c5a886eb24122fac1918b990a221e042a7937f17c215442468545257a2fc42d585af0372301a301c7bb181a0ccc5cc833b06362d4228dc9e917c1097e5f5851b0f76303412f8b5106761e9c30187c718051e9e12f8b510f4e2e643dd834f181a0cec28d8f3b289e1f6c40082ed2afa03e40db8139021e49b48008e0d1c5e2fdc2a8815f26fe282a3d3c7bb181a097c5a8851b0f8e300c5488f910fd21f74a4d90188c071eec60686eb09ca142c2888be117ee12342ac872b12ca4af446c8603275d097e12f831b17320c74a7d8af684bf0c6c3dd8c0d0dd62e64199946325e60d74100869510061f74a6c825f2c5a1e9a4b2c6eb05ee55b4451455f8412518a28dcbeb1756300c3dd8c0d0dd6259c4b282fd15222e6411595670666338c3f487550fd64a443ee87f311be201457b92a324be52041ae86950d3e1a743d3855f05a6097c8b3851b16a12eae32993130dea194c38485b9266a40d41bc8f75294d1eee5d58b510f760c6c5cc47bb84863ed457b87bb0c72194c6018a9115bb08ac68647bb95224c7c2728fb515ee3ebc5f0824306221eeca4d8bf70fc61f945f58549108a1c8424684bb15ba54a27dacbab063a2d427d7cbab16a2090c285931f152218e43298c030456473c686d49b059e55da5d5cbab17ee1bcc5f58d0d06562e641b1832317c2568c5054d0d848634343298bab1522300c83887e90fd61f74402949b15ee3ebc1908b989f5f2fdc1af81bf26a5343697c8d0d05fa2e62686cbab263e2a445fb832b25222fac2858af717c2512c07f935297571bcc5d5953f17312eae18086f304862a444d887bb0ca62bdc60183252cee282c5d587e91a1a1f74a0d8be08f771bcc121949b04120b3c4d887e10c72194c3dd8faf18053e4619d90708ceb1a3c127867505d93dfe1678f0c9ef717cca394f75a0ea02cc1fb4f0d84123c348a8949a9e0b55548ce4ef589aa137c7014b7796ee2ef2290c2c10a413b4e5b78bc49c9b2c6c1678aac9c7703347ef4def90121f943fd851a9bd7) (q (ReplayFast.packedGroup 6 0x39603e8ee1025a3ba401a800d0b060f7c07284ab099203ac08b8dd109b2590442888170ef626dcafb90e11dd62fbc77240e5806a03b468f833501ca374219ac035001a04b4774807d1dc20f7c26c8beb09023b9c21a857d1c320494073937b23ad03b60968ee900fa3b841ef800d066a3b9c24080ec878b4b447554335825a3ba403e8ee107be00342c18445017a11c44198117103657f46e840ed822e11dc6e8407d80fa3f64773407d81da3b8c0968ee9088a0f8c19a882f022e04946e88e5b09b2063c03e433581da3b8c0968ee9024a345472d417b9dce3bb422c8614806b00d40c38d1e82870004818400b8862002c238403587ee05ec773800d02863b8401a812d1dd205742c181b70b4609d477183e3088a08c40c78cd109b201f43ce427587f645f20bdc14302c33b840008407129500d605c80348287050c05c83f6828708c4006803702ba160c03c875f0f46334401ac1d51cb5003601a8275001a0ffc771812d1dd2045c6e884d908263ee43888c6281cb0394676400d825a3ba4773847b0019044e1fd8ee281db0fec13a400d824a0034770812d1dd23b9c13a83db1cb603041fd81171dc6374426c8445066a063c14e807d0f3a20bc98e931706b24d7c76d407d902e1dec1e28015022500360968ee91dce09d41ed81431dd6049472d823103260304223858709ae058407685610a2e003470c8a05235a1e12006c0e700fa055423881ab001a0cf476f407d82ba05ec03e8d1e82c303040b0414387ee050cb1f8dd082873b9c0968ee90b1e030413a83db0286112470c80e7035a4dec1f2815488931a94773812d1dd2163c7558d1f01824c7413a83db0f1e20cc23884491dde3fd435b478f8d4a3b9c0968ee90b1e3aac68f80c1263a00d440d95fd1dc6119435b83ef1fda545235bcedf06b646fc76d46a59dce09d40968ee90b1e03041ed91790f49050e0c78ee7025a3ba42c7803502ba45bc3d0879f10361e243ad95fd26fa3b8c68f846502f6386407089e90286595c7f685170af206cc76f832306561ada2bed47103f113ee2178d1e87eb536c1764035806a09d600095fe806b04b477483f5080a3b8c13a83f5006a1014771403587463b841ed812d1dd200d477384ab03f2207442a84fb08f7163c1fb43f5825a00d41fa83a3082d0fd609683f50e1e0e8caab43f59dda009c99c8eed025a00d41d192512cbe10d480691b70aee1d24775438f8b1e161c72d900f1dd500d609680351dc60fd426486d10db245320c5c827021629c201ac12d27ee3ba425581251cb600d4770925107be0dbc54786a51dd611ec2bc818b035a06c470c8dd101c21364089877d0f0a203c42b838f021613f201ac117085a3b9422584331a42347c1d583a3024a396c02b812d1dd212ac6e884d90afa0f9c7768e5b1ba2063c05c8001020a041c8ac91d31d423b6c01a933704fa1d743ac88c70efe593414f90e11dbe2fdc76c457d89b20dd41218a8f2bee432c775881d0a2e116c2be861f035a438470c4747873204f427f46a5a2e63b8c1ef8beb09b213546e88eeb0362548a23bc4d917d50fde0928e5a862702f44e1807882c321a441a847680fb54bc9be404f90da1e940e2400b88863b92000c00b1dd2000402780d11dce02dc05180c5019a347c72d858f00fa3b84189815d02d205846c48e1917e222e41f2cee50a2e110c90593588627031468f80d11dce01f4770800b1dd2033472d858f009e02dc9be91790ec501f603e893d1dc501f60688ee7088a033472d80c51a3e002c7748001009e34544198831103620a43ad93411b1201f400383c504eb1364118c1171ba101f60628d1f019a396c9a08d89016e028c03c807d02ba058428b88b91c31002e00080d11dce02dc0058ee300ae11140628d1f019a396c13a8ee1006e0c4c76f8231082a3bb466a88331062206c414875b05ae01f44f285170d490c4e0668e5b019e3b6c031804f01a23b9c05b82a30322417213ac40b0463013c0a8407d816e028c9a0807923720c4a005c04f08060542000c0d11dce3bac000858b0015000677580011dc6031468f800b00c6015c0688ee7009e4a9c13a80d11dce111c02780cf1db60a8c14f8edf1db208c44198831103620a43ad807d1dca0dd4afb88e30836137c70c85171ba20c5c0ad407d816e029434093371d4207bc8fa932b04e20c5c3c7807c84eb3bbc3a3806300ae0344773804f054a4a9c005400184ea3bac0688ee7088e00043b1883907c90006775800107ee3b941be80a1019e033476d8e5b054a0a7c7778ed90d02403499b93411d423624b4081ef1f891e3e0b08e1887ef0344773844707ca20c4414875b07ee1d1e0678eda87ef034477382a3053e3b7c76c80c51a3e0fdc49e8ee087ef4d649be85170a460574a2b8e1887cb013c0688ee7016e11c2000c00104eb031468f4231809e034498b8ee680030004005c0cd1cb5000603180d11dce3bac223804f014a0f9440582310002002c0678edb07ee3b9486f841d04e209f413a86651d4247d476c43f780ba3ffa1f2c04f01a23b9c05b90fe809f034477380a707b6013c77483e907c63b8486d8ee2862736245f88ee4809f034477380a7009e0c4c77683eb07c90c4e02783db19ba0c4c77743e587ee3b821bdc1690e8e4aca189c0d11dce112402783db016e3ffc77280690266033c06281211cb6) (ReplayFast.packedGroup 6 0x3b9c04d81b102f5023e0088d1f1dd200346c48147011e12dc12a41478022347c0068d8900760952047c301001a362400b8e190022347c1188e5b011e1e2c3ba814704ab10c47704147801a362400b8e1901ba004468f8ee922ca057418e90a0811f023c28b8301001a362400b8e1901ba051c0ca8312811f0c0400b8e190022347c774800d1b1200042188ee1007612dc1188e5b04ee023c806842f1dc63b9caf7880d102e57f4189423181ba057c99e9154811f19940068d891dd2004468f84311dc212dc01d8301002e386406e807100020a741318ed9011e040c3b887bf234208c412a8edf03ca07a4138919b1d425794828408f802e004468f815d085e01c4212808f007e0b9a047c263015e0c6418e83490fa9005e0088d1f0002023c7758535035a005c0ae937b02ae056e00e8035863a022a00bc0351dce3ba40088d1f011e3bac230853508623b841f4800d1b1212dc01d81ad000201c405a815b1ba2036c8b287710ef21efc40b88152bfa3b8c8ec8391002e08c49dd81771cb6163cb3f42318cca0a74180826304ae3b620adc0111a3e023c775817f2be1030e408809d90663452047c0351dce004468f8ee90b0e023c06181771cb6064c06081c50f4a20e404e88c08187023c0088d1f1dd200346c484311dc2134425b8a18811f004468f80351dce3ba42c38447001a36240ae84311dc200ec25b83e9011e11c4419881110a61d1a047c0351dce3ba40088d1f02ba10642188ee107d200346c4803b2142161c223813b011e023406080c31cb63b6c08d828d215e374476c8ea109ae07a4864849b04a500d627d80119dd200346c480330022396c05c8169006a005477582311c3210b477084b702b63744a5d85830ed5056e29a815a8463004472d80351dd600346c48169002a3ba40bd81b101361dd4118409b8f4209aa008c01106fa3f54008814308be01cc774800d1b123b9c00a81651c32046c6e88fff01363bac29a87ab1fe5026e05e844709ae1122008cee91dc6026c770842d1dce0f8c008409b9dc63ba404d811b1ba200346c483df01da00441cacfeb1dd5026e77483db002210b42098ee11dda026c189c11b1ba1026e771836f001a362425b80570066018c00080db09b203b477581a706264bac1e4809b13ca56248b693770efa1e1476c880f10ae07a41ca8be509f90c4e25b80331dfe2062076d601201246ba008cee31dd200346c48ee7002a02f40ae81651c32046c6e8801125ce3bac2c380ec8023136422280010b0603b4775853504ee4eec14e801103360c3c76f40ed888a26dc87f4035801a362477480b9032605a42c48015038a10b43d08ee1103646bc0764015801a362400a80db1ba2037401a4015802a0004818831287d7046c72d43139dce3b8c22283eb1dd211dc04e800d1b1200cc189409d87c60274771447787d6005477380bd001a3624019800100f21d743ba810308ee0f6c4a54477802a00346c480331dce3ba477280bd00f21d8c41c8443000211c42738fa120623b8a1f5c4e5002a0e24773800d1b1232f40998e5b024237441f58ee3088a11dc772847b031e463223dc0711dce02f42c1858b1dd611843b58e1900a600346c48033000201e48548197053a4b1c76f4477888a063c02980bd0066018c1ba8079230246343ae87590b1a1dfc3a2880b2566107426e84e10b6e23aa1f5c0150266396c0908dd1031e3b9c0068d8926ea3bac2c5918c802b3b9c0068d89006632f4770937d0eba1d643ba877f101600541ed83dd07d20fac7718ee91dda11ec66e8fff02063bbc77284b909665bb433786690266048472d8dd122364aca00acee71dc200346c4803300e6005477484771dc6100c7ff843688f700346c480db0d1500569be875d0eea02f425b9165002a336a23bc44507ba0c4a224c063001a362400080db033a1f5cac4829d0efa4e743ad93411cb5056e9ef831f02b50ff60068d8907cb4accb57877c866b1064216842f066a3b8468f875d0ebe1d6c03180b90efe1e8c1fe8e19220e0f921fec00d1b12139423580dd1d561f4491090e10d150f961f281ad0a6a46c21fbd2b31ba10f967718057001a36240008eeb16e6064c07287672b120a746e881a9212d08c60068d8902be0374774916504610cd60068d89085e4d0468f426b8002425c22b800d1b121e2c8aa826b1db644a415b8ce684d700346c480dd031a1e2c0a285170002425c19a8eef017e03ac0e28edf057a0f94774826b1dc60df41fe900d24f217048e0426b831a019402b845304d50f962c184570b1215e4775433585720b1476d80eb1dbd08c62168ee082f706dc00684e5027103b68838ee281d702fc89840e9a35e53848b240e781b64d1a072c4d509be1a2c774407d800240c403e840301c901f603e80e59ffe10d203ecee11dd200346c484b7080a3bb4388807d0be630f203eceed2356576c61e400d801a08c201ad26d1c31003601a80e901ce3864006812d00fa00ac01480e51dc63b8477481251cb603ac77385a3018203b42028eed0c46461c77785f92b2e23447508833007a17743bf8811111a0e6487084eb0c9d03b60728ee3001a04b409285a308ca463a075c035005603947ea8ee281d303ac074802b01ca3b8c03e8ee1025a3ba41ed83e907da05ea01ac0e51dc601f40968035001a0494020810d09921b4436c914d2c71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a3415581e91dbe3bbcb0291571a6e1e8c036806b0b0633e40e24089807e374403e8edb053a3f647708009001a362403780891dde0ac476f81af22763b8c04a80e9013304847744095801a36240ae81692d7e347a044c0111dca0024226800d1b12026469b81a90b0638640af819880fb0004151829f054a3b7c76c8eef00de455a01fcfd91dc200241fe8d1f217600346c480db00223b9422683db07fe0224771401580da000414e80b508ba3bbc15882ab16c23b7a004ceeb00fa0044772800908963b8c2218ee707fe002c0d8966922e5002e00681b70271002603e8eeb0012002c04a8ee6801705840058eef00fa3ba400483db07be0fb47718cdd1dd900260058eef013a3b7c03e8eeb036e003400080c300120054946803f26ed002603e8ee91dd600346c480530012015c6e88ee304ea3b8425b817a81873bac03e81b7001a030405c80bf1dce347c76d806b013200fe0d88138802b3bac0058eef08d2027476f819100fa3ba40088ee500d200346c480010ed21d9c43b88110eb61e7400a8d1f00d600fc061815f1c3206b405a82b91db60d6c0e385830b1e017c7738fd3080e3b8caf78ee0818706440088ee500d221dc3ce87691022459c075916f0b063b6c7738d37080e051c7704015832200346c48169002a478407581c304e23b6c1ac91a88017030c770800b1a3e3f6400a400b81863b8403e8eeb001602540c6400b81863b8404e8edf056201f47748eeb04ea3b8c02b800b031b10cc773400b80223b9403480c10b1e59f441c800a818701f4774800d1b1212dc0618053001237448c08d1f02b605ee0088ee506e200346c4803b07222034409880b0eee106c081851702ba057c9ef8e18818700447728069013a3b7c0c882b1001a3624061815b1a3e02e4b57876682b70f6c85d40c380fa3ba404e8edf001a362425b83890186030405c80bf1dce347c76d906b1dda051c40688171aea3b8c1ff8fe11d4217dc2688998828f00447728371001a362425b803b0721030e0088ee500d206441588371001a362425b803b0ed220441c8409d801a362403e8ee901863b8425b8eeb000202747778ff52336347c036918101ba386204ec00d1b12030c770803b1dd606cc000809d08b649ec76c807d036e0aac0a3913900da01ac70c8189170a347c47090a8828f00447728ed90ce23b8476d814721363a8493a87c9105a08ba0a3ced90556004477286711dd23b8477683ed028e3b8c1ff8150828f35d42fd945c81873f6404ec0151a3e01f47748ee70b1e0304775800d1b1202540a38ee3013a3b8406195ee813b01f47748ee700023bac00a8d1f00d6466c77780950182163c0a38ee300223b941ba809d1dda1034047409da4e6206c04e4147800201ac8cd8eef036600447728465028e02d493d829d056e3b6476d8e9b106e2f9c4358ee10d420de41fd9190812b3ba41ed83e907c63b848be8ee280fb3bac03e8095011f00540474147802200047fa81b324f624ca04aceeb00fa000404a4015801a36240b48014828b02e4047d0bb1a3d01f6205850f082201f420a8ee100223b9477380c107b63b8c776808f1c3206b466a88331062206c41482d726b2279428b94e6811f009c0088ee51dce03040068d8900760dd4225805700d2000465e80dd02be005468f8145058e23440478edb1dde3a8415c919b0b3a177476f880d2d0a422c39e86651db207941468268828b057c0c680dd018200ec1ba805700d220cc4188835103620443a287890f4657dc16b83930b62051424986ed0bb207142c68fca811f00447728001058e234476d8eef0572434a03ec40300f9021e96e857680fb11941e88001001a021ca9c807c810f11942cc910c8023021c68f808f1cb600346c48169002a0cd40084087810e3b8c0fb8010810f023c72d842f1dce021c770815b1c3201940c681f90462051c0bd807100020a7405a81b31dbe0ac494682a31dde3b6c340828d1bca09a2118c08f1cb6056c70c818d00ca051c0bd842f1dce021c770807100024c1c18f81f9053a02d40d98edf05624a3477786811f9107e61ee844500ae54da0adc17f0002051c29a937b02b64eea0a3c42f1dce021c77083dd088a023c72d80c11dd6162c23888331036051a0bdc42f1dce021c77083dd088a023c72d80c1001a3624230841f1dd605ec0c9858b038a11c40ae815f105e38644db93df1ba105ee008817b03ee3b8a0bdc0871dc21e8440d8eeb028f03940fc409b8a2e10aa047c133002102269a384df0f0a20848ca4087802200346c484311a3e10b400a8169002f04cc72d4011802e004468f800d085e10c4268807c802f004468f80171dd63ba40068d891dc6135421784311dce3b840fc96ad2bdd005e0088d1f08623b842178ee71dd200346c480171dc657bc4068811102e20ccafe8d1507d6374200bc0111a3e026c0438089001a362477484311dc212dc01d842f1dce0fa4268808f002e386406e837d028e3a840bd9165140e1de420288151dda17741cc417b9dc23ba477383e900ca00346c4815f1cb6046c6e88053032a05ec202913d25c23b6c4a88eee82f700346c48ea11dd23b8425b84d11dda17dc38885dd18622d642f98141203a306a0a3c0111a3e0a6404dc0111a3e10c47708001007e022c0ae809b030a396a04dc00d1b123ba400b8e1901ba45943ba818d14b2) (ReplayFast.packedGroup 6 0x5ac44b406b9d6613646e7403f80d600fc03e8b2d22be2ada03ec06b18ea00fa035c03f043a4b3417f810b05ba3b4c9578ab6807f0b747c4821d0c060bfc7574035a952324200bc325002e0c8c28b843d006a15d429a818905ba00647c482ff232600fa01ac43f06460c9416e80172b6a145c01a853b0da21ce439a915700320bfc7c4803f9e3a34bc7338dd914aa38a201ad563087a108c19280172b6a0c8c0ae814d029202d414e8a6d05ba1bdc1ec801905fe04547c48f1d1a5e37647338f251e3e376c03180b9006e063c22890a6802f56d40db80350da2127c01f806b00fa0c9400b407dab6a06140e4843d0a62571a035c185133500fe00a81ca802f0c8c18f8016806b06dc191803f006a1bcc18f8325030605e491b961b002d00fe4cd81772c39005e143803f002e32cc7c4872110120d845438b4d15ce3c345e84017850e17cc00b92ac807f5244a578c251502314c2f980170e0622d445988bf0fba20241b090eb18de2b54371848d2b9e0c1c1754035864631ecada80b5002a0c7c0c18325030a29b491b899b087a10fc2a88feb006a0ca400c803f1f12104c0e8403f803211ac14381b7007e53aca48806b1692308c948947680d7411c7e88bba807f0a1c65994af208e3f445de403588d6106414382dd036e1cdc1618019006a0bfc6598f89295e411c5bb8f1a806b1cdc34a8287036e53ac28994910e1a047401a8ed3007e3f3c3638dcc807f2264aac4035a922087416e8035163e56bc82340359d3e3ac41798dce802f408c054960b27d23dfc5aa40158ad65b6c1628738802329945608a750c065632002c2370dee0012006c96d0fba200c37587130fb6218c3f3916b290e4104a3188cd2a26405c4c782af05a2067426d84550b0a5482005ce931d323042004c0012c121d0a000c00b0286002477480011dce002c0088ee5001a3624770803b06e20fa425b839125ca2034409851710162154b768665002a101477685f309fe160c1c74015802200045ab40098012005a000c0091cb604cc7ec80091cb60c4c7748ee100160ffc00091451d4200346c480db00a6004477283710076002472d8069006a1d043be8014806b00447728371001a362425b803b006a081c1cb4035801a36240048e5b101a1dec00ad6010729002e0048e5b02363b8c0048e5b1ba2002c26c81331dd1002e0068d891ba2036c0088ee51dc60dd422580570012396c03480352bee002c3be88290eb646e420e85170cca00fc77585231c3200540ae81771a3e00cc03c80bb00fe1d0476d827103ca0934a5e8ed8802b002472d81a1033a00346c480db00223b94225806902ae04cc77480ed07c60f9c7708ee71dda474c21980151db64f4468f403f9dc6004477283750896374401a83cd00161df4414841d0cca46e428b87830ffa1d6c3c485f92bee002472d8001034e00fc9bb8ed900fa01ac0448edf011e386418d93ba811f0aa41ac85f9032a0c0c1a087230d69022623487330d7d01f60048e5b034e00049bb8ed9001a362406d815d011238648cf807d1dbe076495c408982ba002472d800d1b1201b40bb929f1a3e3b6c01980bb00f101f60048e5b034e00049bb8ed9001a362406d9105233e0c0476f82c5221d00fe77180111dca0dd42258dd1006a0f34005877d105210742d991b90f061ff4afb83db000232f477789330d3218143348697228a3a8401f851f1c3101ae0048e5b034e0004044403f80ae00447728069001a362406d837500721d040f280091cb6069c2258829083a19948dc8517000200fc76f819b00d601f4044c1e3234a166c77383e31dd101f60068d8900721d6c0048e5b02ba05dc68f820500fd01ae1ac83410602074c0ab403f862e561a005c0111dca3b8c6e880352bee0f6c1ba844b001a362406d80570012396c0348001268e4384b558eeb1c323b7c8a28ea10072002c20e882b0e8a07a476c836505c5002e000806d23360044332800a806b00346c480db00223b941ba844b0002206440e88290c3e10749a390e12d5619947758e191dbe01b48cd800b92661edc85f83170e62407a004c0090016023a004c00900163b9c2c580c100223b94226800d1b120f6c01a8ee3007e3b8401d837108e220cc20188112bda3ba201fc113006b0f6c0088ee506ea00240058ee70b1603042268471106601f440d8f768017002c208800b0012064c0068d89012200d468f9341231a1d742a9877f25661a2a01ac00b007e00240c980111dca00346c480351dc605146e0877f00d500d601a8088812302240088ee51fb23b841b8800d1b12002422680951a3e00d477196dd012100d60088001006902561b893412a56106a01ad17306fe0084015817f006a054a048c03f00223b94004844d032601a402b81450ecd02260088ee51fb23b841b88009001a362470c852323321e4441688e280d7048407283f680173ba40068d8900223b940048fd91dc201ac70c926d001501ae06e815f0a46459499d9198807f0024000803f00d601f4b368ee280fb0394004406b87fe104477184d51dd100fe0088ee51fb23b841b88009001a362401f83db07fe104477195ab1dd100fe01f8dd100fa3b6c14e8fd91dc200346c4806b01ba386403681a922763b8c5f583df013101ae01f8dd100fa3b6c7f08ea1012e02447ec8ee10012064c0088ee5001a362400080891db2)) (q (ReplayFast.packedGroup 6 0x2b0c56f8a9f03c62b140088a8500320ccc36f871303ce03e409c810f1af6233417c84ad096a08043f4875511521c8499185d5156d079e96d82ed0fb63ef43f381e724bd09a6553803903aa07dc561815115be2a7c0f18ac5002213dc542801928820ccc45992651f7a15745918aac83c754ec0048aad02a209a456186e503c62a7c2a284f70e0222d455387dd107e404c9d68389156e508c98841e3802209a456186e502a200245568aa7092613c438088b511661f7418f832514e6078c01f4269931600e601c87f30fba00445428325063e298c53982ed12da4cc417581d52b3e3e0407c8ab7157e080409d824903122efc06c403980722b1400882ff154e002455686f3109626c40ea937f0c7215442b7831f0a9e2f3454f8545228205445048b51157a194c9f58283156d079e375833305f2135c55340398072004454281d505fe0c949bf85110aa2544c1009507156e58d406c403980222a1437583330e2605742c1891b12322afc00c8ac326fe1544a89925f25ea259470680ad11ae079c0c780bf0fba334417687a101b600e49f387450b6a22a212bd02f1a4d00460ef801105fa07de93185110b5216942098fef27f2007480340119586004454f825702ea07da12bcf8302a22a9c2788ada80232a9c1348ac30022123419189d301fe1534a0d82fd0a223c1c3f187e524c62af44228ccf097a2adc274825684d32a9c19190e913a5098e19089fa80231c4c38b8ac500222ab212bc65902a1095613f824d863a298a123d2fd154d08c62a5827d292d08be95e88d70ba657220fcc2dd1e4907863729463066608040f041e385d6573c10085ab24550786876875083a3323c1998bb88393050447a9234834b1a9cb4d95e304b2296a0a7c3891d4d025635386f726d20252065d01d0196266a0a1d5e1158903561048247293501eea7b94e320e1013e07f8c26802f36643838db4802b32d41968bd2801315ac00496b70022006406a8011002e00245d0856b151a332c37b8d6b00f6005418e9451243256f453681ab0a7a10bc5c2401580122e84359856b151a332c6b5804f029e50bc00a404f809e0044193407b801204dc6ac404f802e002437b831f207200442b5804f085e0aea027c0090ad614f437b831f0022558ca3740178ad600245d086b3151a35646b581292b7a005c027853c802f00246ac81292b7a14146b580110ad65adcb4080d517421acc665842f085a1214a17814f002e3c4c0868327003e0b84685404f835650ba00ad2192b79002600a80090a225aca00ac04f001256f40f1856b002a02bc35c88a503a1005602780092b7a5acc008856b02860054368872f0a72586c936850f0cc201ea00acd6b001256f40f1801501a202d20a1c0092b7a078c3678315034901ee17f80d10f5e10b42f7821f2d39013e2b5873b00225b6c368961b05c614e4a1f80092b7a078c03d831f2a4a013caf2842f085a005a027c56b0e760044b6d86d12c3606ac004807b063e0d34160927d02ba5acc28782e324da14e4b1486cf287e1c8c2c185170486072434280191956196c10f8efb1cc6372c11881f90286013a0e4c56b2db61b4429c842f2b7901ee00496b30a1e07242b5873b00225b6c368961b05c606ac93685392c521b3ca1f95bd0e46145c117834d24fa0b040f08243085a10bc2c183270d0a09c400c8cab0cb6087c77d8e631b9607e4433875b0462050c8f0807b006e36b2118c3b51abd078600496b30a1e15acb6d86d10a721b3ca1f81e12b7908be2b580090e765b6c368961b035614e4ade8349168107e62b28563077611547d141e38ad6115c22e85688393002409696b2834b005435c96da8013049400440d58ad635ac28887bc8013078c008856b00124e4439c873b0da214e4b0d926d034207743d780d52cbe1974b4e40d5a7220bfa004c1dd1ad615ac00480d5039100260d280112db61b44b0d82e303f20b04b6d86d10ad614e4b1486cf287e078c00881310266168434280191956120432d800883f35b6c368847883c700442b581e30a7a14e40d086d10e720c3c53641e38ad6078cb6d873b0da21b3cb0d81d50266168484a842d0692581c00e8fef0bdd078e23181e30d7207740e7907283c700442b595c7002a1b44367961b24da0bfc0e4859f085a12049b985f483c310b475a41c982661682008c1df03920c842b580110e7607841a140118ad6078400841cb8c820542008c1cb2b7a5acc0e483210ad60c6c6b5936f068659c49c886d10a72586c09d81e3015e1abc1618765085a120433091e50bee589c00881f791a62ada0f1c56b039235ac9b7832303a3304c35c41cbab7a0c8415c91cc8393077c23e95bc838f0ea45c541c58ca623e20bec17d2c3906be26f837a835356442f841999c6e25a473d419593be457c2cb418d8b7a17d20c1cea91d8d0606131832682f70a3c87c4179828228720bbca671576082459841618a9a49220a6c5c12b29052618d9078828f14049298180828b14dc7dd4143817202ec737411d959a5202089c4e509d253a40a840e98dda0f0caea40958d4e0d14b5b86f70129039637d8be881872be41ab40a98646006204ecf8302a1026633c83ab0a0a04249fb8b930117500c045940f1201025e1158000812b16e483e923b2d123f1cb29929925421ee2048c1631f062f02047c5f30f0d02261fc906e80fb) (q (ReplayFast.packedGroup 6 0x274c0df854b01fa03e448e81f10b8e081453189fb05022adc0b9922b279a1e5a102c31d03cd07c60f3831d153e07c4556848f03821c6c0898ab1023a274c54281bf0a9603f407c8a631a1227ec1408ab7268a26420f8c113156203f407c811d153e50b456181e703820c744fd8427156e55d42dd8653174e44fc379956a83cf047454281131562274c0df80fd01f229cc17687dd10060cac1af41c182262ac408e89d30a9603f407c81c127de29ca0e0c113156204744e980fd01f2152c0e08abf0e2a40f20e0c11d13a603f407c811315622a140df854b291205cc0e0824d01fa0474542810500e6044c55889d3037e152c07c82810e2e0f1c55641c1823a274c07e80f902262ac454281bf0a9652240b98073153e50741c4831d14c60a0438b899b155904760898ab101fa03e40838a9f28962a9a07ec0fd063e047207ec1c101fa2b0a0f1c1c702a107060e0800d0a160d8c36884ca8383274c0898ab10a96003454281bf0a1648f45568717154e1bc42a984931fba2b140e09391065218cc1af92931006201c45488750baa164c55b84ed243e05420e0c00d13a6044c5588a850a1648f45568aa70aa63f7456281bba9de402c7ef84d0827f209401f411d801a29cc38c8113156203f45618aa70de204744128ab7027e2a14195850b099648f4268848b155a0e242a18553277a4bc44658141158a274ca7783250c721fbc531413f801a20941b18ab7001a5b340a886d10dea133c1908263103e0e24a839326823b080400680fd15862a9cb668a7302262ac417587db1f7a49c456286f3023a0e241d683ab04422adc10e81f1250e0c842618abf034a197a08ec00d0a16134207ec00d02162adc41283ab04022e2ca39400d82262ac454f800d15862d7c88489d301fa2a147db9443116a22fc3f98809064a078c0898ab122120c7c4e940fd953e044c0068ac31562442419189d2801b044c1438a9f1562246c48c80fd07b604745628713001a1baca5a8a910cb22a9c55e8ab7091a139c2ac85ad257a22a419e833f109621c407485912a6e164a006c113023a2b1454f8ab1150a00344e981bf01fe091a006c0fd001a2af432b88fe801b2a14089811d158a03f454f8ab10dce003455b8659154e12342ac83332a264af410093e2801b04742d68ac5064a2a1448d891914c627eca83800c823b03f454f94eb156e04744e9827f02260a1c19289fb2a0e56da07eca9f02262ac455380fd2b46274a08ec0ff154e044ca258ab081fb03f41918a8481fb2a7c553811315620a1c09f8aad03ce274c08e81bb03820c7c539823104022a9c0898ab1153e05445678ac50de6512c08080fd050e079c4e9832514c6541c1028ab72c5a2af412587f9100e490a125ca63153e044c55884f3050e246c48c8845109e404c5a883890716155c06c85f521122afc61285ab0496241a118ca73153e044c558815109e60a1c17595b70fc621148098325071224dc612411d82262ac454f815109e60474562823125260ca49c8855125f64bbc175427f863e29ca118ca9f02a204fc556811315620a1c55381e713a6047456284f3123a08041188803100e20fc43a9013275a4becacc8389156e15442358c192ac62daa08ec11315620474553423182262ac41af832906c20a1c54f9391063e154453992fb0e3221d4456827f064a298a0f3c1bf01fe476c42388090f361f941b0835f27aa4264178413f82262ac45538a9f02a213cc48d89190aa6079c3f1880705a2274c0df80ff229622841b0835f05e211bc236813f04624a2a168c11315620a1c38b8151154e079c4568a9f0aa6123427982d10712405441e903310923ec482c8419157a0c944fd8c25156e194caba42d182262ac454f8151154e154c24684f304aa416455e9335156e0c944fd42559096213442d88732105079e0898ab1153e154c24684f3050e211442f887515ae404a0f1ca732486298a089caa702262b0c01c813d156e274c8748a9f02ea0804a399443099a13c40a8411383c6044c56241e380222a140f18aad154e157401c89d30a8e079c53983332a26501c12a92f4858f03c474e40eb832203aa15dc6911a590ac69b18bdc855f00245f142ab8a8a46f210cc90b04310aa6485933881e31aa4078429f9c0e1742147c257223d0a363738672850756d485542758e2e3c52135c137258909a620691e684471534709405180a2088a089caa70de6079c539851103c62ab448e826b0276044c54f8e650f7a15bc1348511123a1ef42a886f103c62ab4249931f0072274c2a387170fb640cc4319483083209d43298ab70b5e347455f42758a2224743de856f1cca1bcc0f38a73157a16cc55f96d91c95044e37887170072274ca0d8b2f01fe1f8c42292d9022613a455b81510b5a550455e426b83c62ab424981e714e6144401c89d30a8e24741358a9f28361f6c81985290aa21ef2135c4930de6144473287bd163a15442b7852910ba40a4134c2ed01f23f5c63696350db2077405a8b3f06920c620f3c5110072274c0f18aad0a8e0044542891d02820cac553849325e215442ae87bd1589078e0048ac50072274c0088a8503c62a7ca0d80ff0fb6079c3ef8fbd158606dc92f85112b59078e0048ac500222a144c2850501f20bb43ef87db036e3ef4ad6925e821f03fc24781412246406c30c403984d2143c01c81d503ee) (ReplayFast.packedGroup 6 0x1edc6aa968b15d649ac6a682dd19e2137c6998c6f12250a261ee815080730c9420195450a22018c033831f0a9e4dfc2a8841f0072250c4a0894509d20d4437a81c50e12252431c838d0511107e032806900ce2494493892912464de437887f90612217c49d90d5001224b21a8c31f12822514032806313560d441df8d5102fe38fa01cc06500ce4ed41048038882b082448744118a22031a205d0d510b246ea204d22926f1101e032806921aa3ec44b54403863625349bc87f520520c8449a949b12350ffe4ab8961001225621fec6fb007d0fee30387ac87f3321c6398ca50b9a2dfa1fbc325295d0fae268804522b90f3637586f118cd031e17e80c68793162445543b5876a45ea1e3c2370166580a1dac465230e195c7fc43ad814a440a1abc209041a2cb210ac7170429052602a9642822708341ab40c78226031c38686d11fc63fb40a48231012e08d4856823726ca0c6c191801f00520dac86880b32c0e04340ef914f14d61d246ce439789d205420a4d36d0e223fb48e98e3b1fbe05241b543919f2a3e9c3038efc82273f8c1cb8c8d1fda1c447f180c7072e044c32c8cad072231742ac84ed1b363d7c9d595fe87233fb43888fe3018e0e440898659195a1c343688beb075a0cec18d8b4e875b26742648bde82271c34368839707220eb40638fe31fda044c138821d076a32740bb8691197240f21dacfed0e260ed4641869120790ed63898271043a1b3c368887d18aa2ad42ac82090c563b1c3478ffb115e32621d6c4c9050d044e0898397018e1c4431c870d0dba1b3c7f18fed076a083431a82ef11ae1f843ed8881216a4c541d68c8f1642322c18e8b7506760c1412492df0d090eb67f18fed075a0c8459a43ad876a0834063863511ae0bbc3f18845078e476c1c883971fc61c3439591eb24e20ca41e4821d160a0eb40c143c99fc60c745c143c79fc60c8458843b59fc6326a1d6d2511ff50e461908389018e1c4431c8fe307221964599932919350e461cb8fe3191a1c447f1865f0bda0c8462e8b33157a054427682091d890e1662f8c35148e3014246854d09d24b521baca4701fe30d2027c04f1465031e19180c71fc64f4c7f180c706ea30ca063c70d0da203e4265839102ba0e147f187111fda0eb4551822b0002187411c90ad26c608d49b2831b003e00a41b5832125da031c4988b0b0812093c61d43ad870a1c447f1839102ba0eb4000822b153d0eb630e8239215a4d8c11a93650636007c014836b0642031c49883ad0d2e3d044b3833b15950eb64f98497067634e21c8c3850e1a03e43688fe30e220e4419183990c3a08e4856823526ca007c014836b0642031c49884cb13b6285c34b8dbe873300041cac22b04610e4619183850e1a03e43688fed0996286a1c2c38501fe0e541c8839783be07da1cacfed0646289a1c8c0ff070a3fb41c884e7064628e21c8c0ff070a3fb41c8832313a90e467f187111fda08ac0008239215a08dc11a9365014a02bc059801f005200b41b58fdf0afe0f647f781150642031c3a54385870a3f8c118822b000242b49b281df06d50e1607f8385071f0c8c51143858e261c4424680ff070a19641918231279628fa1c2c15101fe1c4431c8fe3064608c451a8fe504562ca4000837993da29221bac70d0da2584a1b2c63d02a1023e047836186420062047c08f06c2006412b93e509ca18c48508fd92d8a1322147d3e528220a3a04cc1dd090a58e2047c36509d630dc1bc836106ca13ac1ba80990d1a023a1bcc36106ca13ac1ba8373013230b41bc808e86cb0dcc1b28b4718ad0d9600c8373070a0d9404c85f319c10e16346809086f31a34a02436586c21c5c38a8c6100120d921bad54d001230a21b9c3730be60444372837513021bfc45a88bb11661f744448fbd06f2305ca0d8a2286f317cc2758c3f186e0a34619437586c2044427280090902450486283a50b4210fc230909d07090dce088953b06c30d847dc408ba7ee19e41d5810924a2022a1b0cb4709ca17cc986947301f20804a1b9433020d0d5e1048b0e820f054427c835681330d840838adf01310d861b0811086cb31142758c1c813304f41b2810706e60dd41bc809914410de61ba85470132310a1bacb7117390dce1b2810709d60dcc2a38c1f0a8e026463843739432026451f43658032139408383610222494424f923d020a435ca1e842d0ada1d9429f4361820e3e0c00c4107820e532c14384e50be629f491e4357a8ea0542083c4e5050e041c2688361168e0d5a1b0c4f909de53d45f5435787562fca1a4c61b22f650fa1a0c2b917ad0cd66ea86071bed0c561678b248627544c19992f504762592187d3c5191506e693181b913050c1e46782ec86071bd4831417d8a06493c24f817d0c750b5e1928baa85a31b9481488b705d62f8437f42818a9a09fe07f8263841a0bc43ec83730fc50936106823084971434a7442478b76465a118c2050019044e0f881c105fa079c0898ab1154e081454f84e7023a274c7d69507156e1f1c55e80fd01f2476c41e88491fda1c44562865913460542102c1f10382079c531811d13a6044c558854b01fa03e4672850b06c62b14368887d2d1a2ada0f8cac303c704740898ab101fa03e4a168a9f261a4b6c09e84f903c62ada0f3c321038307040f381f1063a30920f8c1c10e36047454281131562)))) (q (q (ReplayFast.packedGroup 6 0x18e033801302fe3e043fa82d100c222d437286ff0fe21fa4ae5823f122d0186031831d251e080403087f300261b9437f90ed00d1018e9478063027e1054493413f83fa004c100813f264643b403090a302a1018e031813fa51e24d410889a680c71f2c0fe85bb245608040bf806300ce24d4abc820480c31fcc9bc894d0fba508c18e817f002601843ee83590df60bb407c813e80cb03e410c406191663ef40308065063a1fcc0098069821606ea032c061064a07f42dd831d036501860348061040205f403282010f9605fc00986fb00c6019c14282cf03e105f63e5817f00c6019c4938285059e243a034c7cb02fe018c4d38069124e0a2c4874069934e1f2c03180672242019603287f30f2a018c0be40618fe61e540328063030a1f2c0bf806300ce0184abd890e80c307f406c838900264c8c42d883f00ca01a486a80611326054400484f7050e404c4c34061938201a4032885b21aa004c0fe80d9073e0ebc2dd87f302fe0d640308993030e48bc17386d1039107f6009817f06b200620e4c013063e4e944c3890521d225e20ddd379129106ce3f993790fba1e54032806311ce0bac8dd82012456250a0c2c92702fb4de48dd8923063e23920b8c89b22b643d2009c40312b605c4009893482e300e420181c082df0824118403980c6019c16782090ca1004e009806902fa00e40b788f711f623cc7d888610ff64de4133416f830a26f40b7803902fa100c0b8898d12ae47bc0df87970f3240a440382ed06be03e4194850b03764e420b8c40312b6061401c89bd133e151c032806923de06fc3c987992066201ca6b852a82df05bc01c817d080605c44b78c2712aa101c42c91ee82e3019403182b882df00e4143817d0026019403488f711f623bc38b90d510ba217c81481fd115900e60be8013007205bc0b888f70a8a23ba0b8c5470a9a25ba0b7c061137a061437980390a0644bc2a8817d002605bc18e88e70a8e251a0b7c9bd0026100c032806926f210243fc80f910be3f5c245852f11ee255c0b5934e807326f40c286f302fa004c030806500d2018c0e48503063a44bc2a8817110c214ac47b894726f210243fc80f90f3205bc0db803882e3072418e80130f361fec9bc806500c6239c0b78171036e06ca0e4c06500d207243cb8793205240cc129817d002623dca0d896e8393004c0e4890484a74354296849312d507264bc806500c646ea0c2c17d002601940348063030a265c48481c9081625f20e4c2d9030a2684009890902fa265c2a3806500d2018c4c484930a5a094c43081b70f3605c40d9c0f90071061616c899f02fe26f40c2806500d2018c03381b30a8e0da41b68351246a07243fc848b0f3205c407c8fd712f10db60d9806500d2018c205436980ca01a491c885f11ba546a1a8c31d12890c2637a865313610b660c2840302fa0194034806305b2265c4b081bf04a6124c4c442d980ca01a40bf91ef0f2640cc90d81b3932605f60d9840302fa0c7449f42b9a37603fca44417d85720b644de817d036647bc0df87970f361e648148879100e0bb4a0d835f01f20ca49c885512b76139491e831d12850b660be800903660c745ba417d836605f418e89528573004c0d98267863a239a0d9c1b3030907f617588f30402210424684e72a32404c2d585d5071217d447e41b3937a06cca458408836707f4032806304ce00240d98c2684cf05f40328063036625f20fec17d03fa47bc3c990b526f107f628b89bd0026100c032806307fe23a42a593790ff21e648dd8171291625520bec40302fa256a0d9c5cf26f105f6032806702fa06148f78793216a48d418e894c830b004c482417d830a26f4009840300ca018c0d988e912b20c7449f93790ff21e648dd817d12a906ce18e894d00ca019c91a87f90f3226f4009806500c624144cf91bb12f2493c07c903e830b06144da418780ca019c4a6923512b506160c2831d26f225320c2c31d00d2019c3fb889523e619ec4d5894d134e26f403280672c5a08049da417f8806256a01cd6390a0a31b4ae08433085a16948138368802726f42018039063e004c032806702fe27044ad894d06121ba44c3417f8026267c4e08559130d004e192806100ca019c3798013298e05fc0c29391287e061c7138ce905b2382467d806500ce10bc712858b133d061e3408224830b05fc00994c7064a1bcc032806703fa061c81b8e210366019c0328e2119f619f40c2836d04ce38220d9c06500ce33ec03081b30aea06140408e09016a0ae4133ce1d06b6256a0d9d4f12d963ff20c3c17f064a004c0fe8cfb03661ccc1c183290862061c2678287126a26d4958894c8367004c192817f03fa1ccc1c181b3298e58742bc41fda98e1bcc1128681206e06cc579964682ff004c3b593912b8e06ac1a64013864a004c0bf8267064a1bcc032806900ce388c11282bd27fa01a403280671c460c94133902503de385c0fe81fb1f8e386c379822500261ccc7cf8e43030a0db47078e2b047638c41a88e410b1224521a8c9ab0de601940348aeb0e0e38f42ff8e4484cf0c9400986f300ca01a4033903706a2388c71c8fc7044a099c33f8e1b03de06141b68e171c1e38ac11d835b12190d46192817f00271bcc034806300ce34ac1b4822506a24e4481b80130cfe58ca1a8c6f300c601a40338d2b044a0da4812964703f6) (ReplayFast.packedGroup 6 0x9be007887684cf003c3b64253801e1d12125c00f210908be234873307dd08167a285ed1d8500c641f803083fb15bc59f41d38a8e42d4819814114220c2a0e4c2c1056a0daa0ddc65d00b2197a0dac7fb222d06ce19d86eb091a156439584e7045e416a0d7c659074a17bc367870e835b142c06341ab81a23f648a2931083431a447e741658e4605920cfc6910422178a0cbc1ab035a4e420c3d41b01fe4f6a03bcc7f02ca31c45568187176a0bf43e3807718ed061e0cb8c1f155a067c2888c6b188e512c07f8a2d030e2c6c948832b063e2db20c3cc1f18d6311ca2580ff030d067e63f816518e24c7c0e2863918ee2ab4377822b1a1a2c6c192831d145a2db407f832b060d065e0b28c7118fe1bcc03d83db06c6142c5da94ef038a2ab431c8c7717521bbc1158d0d1636311c44983bf1df213b4635831d16da0cac1838ef101f233a44a58c6c82cb31fc379807b02ca307c1c681970e3e1a6c14383251636084499386391361065e63f819718d601ec2e586f307b626c431c8aad0cbe542463c86a71f2e175a0cbc07b032e192c118419782ca307c03d838d032e1fbc58d8325145a09fc1184197871a1b1c38d85e0830f0c9451641658a1605920bfce4d176905964ca8c7f0b9601ec1ed80c7263e18e4556865f2a1231e41ce86a72d3609948da8a5a80f731fc0b28c7d02a201ecaa0850d049631dc63885ad155a08340c2817f183e061c9e5417f80f6092c638954118ee16b42868aad041a06149f893ca80f701eca758c7080f701eca7e817f20ca065c63b417f80f631e434694fd050e337c556407b82fe31dc28985ad263e18e455693030fc21f6c44487e700f5065e2d68aad2606311c3ed86ed10c6061e2458e1e830b1c6c6e6417f8cae0f3a0b2c165029105f607f930c82cb05444c083a518ee2e2c37090b10dfe03e445a87dd05d60804991882518f2307c9f893d68293042c638410396361b0c63840e7a6464e9c36b86cf0b7a4314a78946680f303fc18340779752025a02cc513018d00c625d8a18800f42ec69f80310146029c05b80d1019e03347ad8f2701ce016403c812d022e01dc73d8de71ec2163c69f810302ba066445c8fff0a2e3d542218007106211d2003c8290eb6106c00389fc8207063c8ea803721b63d2203cc03100b2039c0668e7b019e3c9c06880b7217634fc94a8d9f00f257d48f0875d0ebe1dd43d180eb1e7e05246f3813901b6063c668817d0206160c1ac84ab2aaa4be428a41499a7e367c8f0875f0f463d6c0908f610b1e45bc0c98f6522fa3ffc7a483e91419039e7a7803101a23d6c0738f6101db0f8c0a840e7801e00c402c80d11eb6111402b80cd1cf6033c79380b7217634fc090812d1bce367c0c780411eca01e40be91e106b20d6c3ac8f3f10ee41841528f6680f33c9c69f807784e209f413d90f91d9101a6007818f01b64acc3eb877d0efe1d6c3d080770596070a020c18f0b1606ba018c00f217634fc02f9145129601047648f491b3e00c47b280691e9e1144073875d0f4201e47b081210266379c6e58e7b2bea036c26f80b9268647840e187d71e4e09c41ac829d05b501e61b784b707be03b45478de7023639ea034c0311eca017c020801d129642ec03c80691e92367c7b084b71a7e052408d8de72c021df44148773267e38dc0d081551ffe145c7aa8371089a106a0a4cd9f1ec234fc73d81930b12463203cc0311eca017c0208d9f12963d24010801f217634fc09995f507a23ffc7ea81491eaa3d6c2998e3680d3017c010806907a100c602f8021006245ec7a74031a176252c02f801d0042010403c80311e9201fc7b0813303120c7c0d690690a6a10f203fc3df02a101e66cf8f491a7e0574afa81650266046c0d38e371ec2379c0aa937b0a2e3d548bd8f4f07be1364865403180be008403f803107a23d3a018c05f0082367c4a58f490062007400d801f217634fc1b7817f1cf602e403c8e37035a05549bd85171eaa112c505841a80f3003c85d8d3f00be007c00d894b1e9201046cf817f1cf602e41b791451d9200c406e81851ec204846f380790eb2065c9558f3f212600020c2c4b7230105fe0998f61073a599a03fc46508b63d3c0bf8f5a80d3017c020894b217601a40c4813303aa3d84268871117b101a60ae80b300be01046cf894b1e92451476480310036007c85d8d3f02923d3c0bf8f5b00d23d94073875d268201fc99b8e7b04e23c9c0e982da81cf206c3bf91af1ec204840738de682ff252c1448f488293003c22080b31e9234fc22f846708ca11647aa8f651eb60dc405e937d0eb2202c20e86651c2209bc18b8f3f033e0524b15800082fb42ec0968d3f252a462c6cf40058dee1bcc65586dd0d9e1b441188c6304560c8417f8097215a58ac0029619046a0c7434280af016600a401695a7171a32bc08a83d905ee16cc6f08f370fd2137494b413f8ae65aec39d4093990a316459684ef2b7d023610080e480d3116c8b140678dd64e22031cafd283901862e0836680730ef41e18bea80271be471a88c30369003e00981e300722704009817f00c222d40fe935b1356170400788d710064fcc2b3869523f624d201cc1fd02fe004c03088b526b626ac00795e3007224d2007c94d00ce05fc7c087f52052004c3f88061116a1b9437f87e92b9608fc046800f0126018ca0f896d22d1)) (q (ReplayFast.packedGroup 6 0x1bcc3678be90cc246ac0d4817b0d0a460c39686af032a06ae21685a6832b073c0ee862e800b00140c0c0030031001603a80090de61bdc65594c3195e16cc379807500121bdc6558c21289a1f6c0028b3b29362b0a048c6f3187a000c04880190dee1b3c061808d811a51ca0accb0924862d7207bc11122020fc40a840c38c7258bc545409180ea002437986f7012232ac6108c3101162a82048c003003201d436788f10216024427281631cca4504243873f03aa38d405a868504b20602048c00302162e8c36e870128864b6c45a88bf0fe620240488b59063a2a62048cef32486284c1928b0280eb024407b810b185e0244001801900ea03dc36e87011166212445a87dd184e1bdc0618c171866307c10a82eb0aa64ad410093232201048e2468c5881ef02440858075050e1b74091848f01ee1c0445a88bd107e216c43a84bb071232145698c5881ef0a1c03a80910216048c24786dd0e0222d43ee883f09760e2407b41238006006406186cf02464fc419b81298fba20fc56c84ba8247000c00c80c318e103de36794a081871b3c36893090e5a488a048c6f3187a023c37986f7195601d414386dd0462318c2468091018632bc38a85b310ca1b3442287e5097a526c9cf83251675030e37982310dee32ac4f6809706360bfa048c6f30dee32ac1188c6319261b745c695a3149e02444f6809706460bfa048c719091a32bc1fb892a811f023c3798ca0811f1bcc56186f30dee32ac0458c210d9218fc10685ad0d9e023c2469509070e30e434a9308811f1bcc631408ba7961c6ca2d40758de65452026c3351c0101261308930808f2e34b478a4e8023181c0004003864202441918129009205d42f9831b00064e9c04783e30e0622d43ee8151002200c6a4d81588007024400185b90dae1b5402380c3064604a40248175011e0c6c64085f30df601d40ca86e505d2039c98886610712340c07b86fd009a22d45078030809b077c8508122808f024419180c3025201240ba8003250a4c6418d85f30df6011c1d2812d07c606ac86b4049825202441918003009219e402684c50115012683681290122000c0618ccd04360ebc024940282530244094809501c907360b093511459056658489e709ee0582094c0910b7602541a383108027479466687cd0a81000e00181df0006024437b86cf0df6004c2f78f830cc1004e001809106361b3c1d58013025213941b985a9085a341a094c0910026080437b86dd0d9e0d1ca4e40138dee02441d286cf0df619842f8400381221bdc09480e523ca004c061831b0672579483986cf068e1cbc19181590da21bec0e6968d1a12428406780d1087e01742f68bd9000507360e680910252030c18d86f701ca0ce4af2801320e61cbc067813706d5073604886f702520394061831b06720734af2401381221bdc09480c301ca0c6c19c95e5039a04a404880c306361bdc07283392bca444c051872d0e5e0c8c8f2815927421bec1b5811f00250d1e31c962f173d04a6061808f0be61b7437e88b5107e1b3c048834707de47c4a2194b10252080407c922b178d0d1e04785f30d9e02441438347245603e4ae84129916a20fc04786cf0122510c1008323104a17d41c4812887df030ca7e43478da20244919828681230c8c048413f811e4b6a064c73908d21cda048c0c3019204fc1f7862d0dca1bec048965f13f1024619083ef11a602441a3938b1d290fbe7c180c8827f17cc06488d307de023c09f43ef811e0c84a48834781861c8c06483db00f61c5c46986e501f647c209fc32f025d032619080c8825f28fc0b08c2e8193234c1218b2d18b2593c11840c38642030c00488d30127024c55b40c38192002437d812f0a2a0c8419183a513020c6c5c580c305d104be00480c9064604bc31c813f07de195418d832105d3023c174834718a6585c1ff43ef827e04bc191831b07dd0ffe04786e50dfa22d43ee83ff29361a3c4e843ff811e4c044ee89db2cd6278a1f7c0c90c72002419083e3811e0ba414386fb1ef608049888389068e314c61295290412585c96489dc868f023c14390cc85d31c6438a8b5b13e64afa094cc53025213043478a48827f04bc37d813f26462ff4330426d8dee31a209fc12f0c72002406482011f724f62097c00901921beca8a812f0be643b41008b8b07120c8c06485c52d422e6c982412f825e16ec19083670b7606a487c9360825f0c8418d8cc9001203241438adb0bee4c4c5fd8ed5162a2e947cd826d1e32433413c8c152a520efc5894129a25a314a064d2d7093e54340ba832306360aa42f6923724a204bc09481052d2603241a38d6d26ba1cc417440c98bda48dc190849f001204fc1b5912b01925692080c10125b50f7e26a8e0483b729dc62e81db1ded0f7637692888333156418941238332048c48f43cf833a0a721e1d3f324be115419988090fca1d541ae835f05d6405c05f819305950e16a4d926921d50dd61ba838483b72c1c0ed43bd83220a8c07587a3013d0e1e11586ed05d61f843ed88890fce1842026c04d293d0e0e250838686e343ec21e436d89f2309a1b4c313119a136c9e5400f801e45b21b1c00f22cd0d46007946c862f003cb3e42db801e4f9a16cc00f21110b2e00793208573003c9a542b5801e4aea14ec00f0fad0a2e007873c850b003c3b7409f801e027a13dc00f0ecd) (q (ReplayFast.packedGroup 6 0x1bac63c8fe72ad217040a540df80ee079c38d8c71041a037a0afc17d0a22071403b8a2d16da079c63b86eb06564f0411583f502be338a0e5c38d02a104f60c38bb503ba072c09e804b18fe39340f041dd827a09c460f8a2d21d203fc18e905316d904f609e817d18e22e5c0be83ab02ea12543d840f7830e2ed2073c0e701ed073e8769437281a20920bec17d00ee061c3918bb5032b08c43a4831282fb06540c38a2d18fa058c635817d22122e2c3268c1f075205420cac1e318f9053634a814c830f061c0ca8c7d039704f46384195830e31f4516817d171643b41d583a50402560460f417d811a05f460f4187818e14440c38195188e568c5164195835a307a0c3c1ad050e01640a88a29184e061c620416382c604f45e241838b9200a400f94f3114e0c9a024c505073a1724014801f1cca026439f8e35009202d20b1c1830bf21bec32e813d18b20654025818302c64c3407c9433032a012c37d818302c64c3407c95390bf205441ea83bf05fe3d3a0c1c183039e4e140e541cf839618e400c85c52cc5072e09e8c9b00324c3407c86fb032a012c37b94330cc6191a0cac13d1946060e00c813d032a072c0ee8333039e263c05f86650dca078c4d2823f059a060a0eed54b039f201445b8fb710020ccca2796788397065419980190dca1bfc4589325116622fc3f3880906ba0a9422a83330cca263c0c980bf0d4206a63ff886b050a0ad402a82f4832b17e437286fb2cbe078c37f88b30fce559a0c1caef19c6259422a86a1032621ac13341638bf2598a0acc0bf029f064c125414b8cca0924342869524824854577412987d2054208ecc2f01fe28fa081c3570461040664f8697194503de44d872111ae0f0a06fc22b28c641040458313119a0da41fa82cd05a61a7406f83ce81c70834373808b04560ccc07b88cd28c60da4671869f0d3a038c15c40f786661b9c2d692a32082235c46c88df0426081c2ed87dd11521fac44388090c120bb406f922d06be0ddc26e818f001d039e39087e51136235c3f486e70b5a3f2c9f982ed066648b492f88d51572037c34f869d09b60ae2065c1831d950236a3996e326190216247855515ae4d4203ac28705a2225a037c2dd1d5d012e0c0804b00dd01c688480ff155e509c641404b809601c403a8adb01c901d6072820100e902062dd962f0b76146c9d34071800a01bc0c086a720fa489466b86550b8901be0258013050e04f45e0808c80db01bc038868880270c7c001804b0216039c0098181000a109c5fe814b0dca2f0438088bd10ea03dc2a88573010201b434186870daa1b5c0378bf5010a0e9c961406d8ae615d435780b526ee01b466c408182162f0421382870df60204065843b071211ac241859115f6087c61392c9189503de00288a514d9039e00986fb030216ec192842717fa341c5f44075952651ca009c3250df6000c01f804b030216ec00980750c721b9437f8cf704024e9caf940758096004c04781810b7658bc0a8401380262b6c87640138e0622fc40488b50fe6000c0098ba302b251ca009c703117e202445a87f30006004c03a9472802722d441f935103020e2406c80050b76004a047c4f706d9012e02583250096039c07b800300121c8c03d86e5030219940818c1f176a2c6ca3994410b960c7c27b820f041222d445988bf16da1fcc3f38809011d03de004872300f60f6c0c08639039631dc18f8c4881cf1c5c0c08009000a03dc0808545023a04a42dd80130dca002407380d90222053a094c11d0dca000c0858b7d165a50145e290cf032a51ca08ec1010006060431c8c49023a3c2c0859621165a50145e281a9240104760c08009000a16ec00990ec8203000c0258ba316ba2c241959291023903de18f804a81872c242a28b1a81232c2458990e913cd012e09e800900960242046c6fb1701012e0c08003011a0c9c0b18101000a5b642dd88f100121b9434d804b0e7215442b88111285e1c0445a80c3183e4fc409440c382221c0445a885b107e1a6c2dd817b083210d41c49351018603da0bdc2ab2906305a025c1810006023419380052db2012c478834b061a02d4a1795e50e6647e20b1d69b061a4e32080c003011a0c9c004800526460e943d58bf920f50236046813d0012024628e8938811b0244001818119fe0232048c1810b76000c67f8346811f572c92191d1124101d658d8b6d24862ed2002c075000a023c37b86dd0d9e03941a38201216501d603a8005011e000c332809100121b740808271064a0c7409e90e71506058c275817b17664ba44ff417b89d604f499690e923e222cc4f886930fce24843df81eb2b95058e09e8bad02f62882080c075011e000c04880090dee1b74085810118862c3ca048bad0e2e058c51080ff2c424c320b1c31f03aa2d8c8a0816323e206a6a21819584f22482080c07500120244047810b09d6585c080871715060c7c5154101811e02442758075000a1b7437b80090216065499688bf101222cc3f388b50fe61994a218101039e0c7c0d4892124860cacae582a7165640ec46441cf8122023c27580750de6002408590e7170106a65b48545178648020cac4eb000600245708bb31c2a03fc4ff81d52282090cb278a7e82f72d8c07f9052811f023c00280750d9e05ecb1783a5274e1eac84e90fb081e1cb4342417b80ea023c00293a10dee) (ReplayFast.packedGroup 6 0x4f608585f302b606040aa813c82b706040858ca282ab042c86188b31f7a540492c414d97160e94822414785d608040e7408f8006023a09fc6610551044607c8109a46e004a07dc539002503de3898fcd223a21fa04ec4e90139023644d87212b6e200c3fd92428037144400d90211fd9007607f8b0880373fb40988fed263e16a42098fef0256034485d801b003a008407b8189018e023400486f32a86399405a83272db2500a07bc0090de6065c157831f02a9034e5f682cf1405023604685111fda4c7c098909b0b510236288808d01ee035c06985a881ef02341a08511018e0b82046c6f30802023414d80f701f6144489740fb801215c40fe40f78a222f6a046c51102b605447f6813112e101760048012808f0d3c0ed93b116022ba42a98efa8007000c2838e1f0da21c34001812b2d99000ea1980f9065e53d407b943100ba011c3728003038e42c2001cb750216004c0b180fb189628c400181411912583ca8f4047865e01741d194f528660424023890108321424264848b01f250c40098543011a058c001818b0221023602e81c7011901760a3813f286253d41978a37074650cc08480471202106428484c9091603e4009860300ba4ee4293405d874653d4a198109008e240428484c90db21b4419794310aa2209c39a873929e21ab402e8342828f0e8ca7a94330212011c480841901ee142426486d5091603e4197943100260cc49158c630402293c17887db2066074c7d88b74827f011ca7a80f7064d011e1d195b5073650cc07c94f501ee50c400982170642058c0238147027e1bc45b341478de2289209fc1410de240fc5d84047a862004c07b94f5065e50cc07c83a32b6a0e6c10b813f0642058c0a38a370a1213242458717008e4ef48998b890b5a0974b4d8caa808f50c400980f729ea0cbca1980f907360e8c10b8163028e28dc28484c909161c5c81e82ed0fb6573c2ea95a7008d051e5208a9502da2dfa09fc3a32b6a0e6c10b85090992122ca1980f9065e53d407b9431028e04fc0098717079a28dc14f8e072a1e0fe20a3c32f28620e8c10b94330a12132436a848b01f253d412e94f30d121a5420c818b0026051c1e68a370a4e217c46e87271969051e009810b01f60446293922710b903dea7a80f702220c740a34111863650c407b8111104e15dc18e82ff1f1207e2088c3a301ee0c6c00c8163130203640e38f85040222d43ee967b05e103de18e832f01ee060428483a309921b4436c96d9214210f4141834b0e6e1ce43409027063103dea1880130e2e0e8c51b81112b6a1424a19839d01f20c6c18e81830d4e03dc65589ed05fe0e62088d431146e004c38b850928660cc407c831d01ef298481e409f91061164a5f408f81860eac3d8800c8063271c4f7400d801a02a4018407598a6226a006c14d018643b42dd922b02a203641c4800d002604445a988bd10ea22cc7de88b510b600c407b8165011e309c03a8977013e4c320b2c6df0b7648ac06c90ed06462e8c9f9833324be1a540eb8551244a06dc0d5414d818643b42dd922b02a203641c4800d002604440258c3e822313dc3a990f0801b030c37290ed0dfe030c2dd922b06ce00c4192831f1f8e0c8c025834f116a1f7437d82dd05fe0034a4d8ac922c103de025871b0d821c7437f831f116a05c44ec403182a2030c876814d0b7648ac37286ff11663ef445a8111107e1f742dd922b009603641c493a121da03dc50c8a51039a0b5c0184161a93608c207bd0ed0fba16ec915804b02c230fc07280f7153e2d74a4d831d16110536061814d1e1219b45bd414d818605440a690ed09ee1c0c45a87dd00320c84018c0310461053611880c321da1b9437f88b50fba0064a4d814b86422c2209ec31f16f9030e0618163064a0ff2083c45506c503f605f824a813f155493385430aaa56e49858a9b247e0cfc19e962308de0c5c04f882d0f1a455490d85290cd2126420e40df985e506c51f40c38df63ea437d80c3026e03f2061c6fb020e037c85d9645000e047c09880c2820f04ac7d480fd8cc6001a06fc6fb0cc60544822800711a6037c9e3810681bf13dc4698c2e81870d646ad8e031b7a3a5c0b480b9031e070cb57879e80ef08fc118401382962ed409e801300ee059463f80df01fa039c0b3851115be0534061416780ee004c0b2819518fd03f63488b1a81cf1c4c073407780ee037c00980fd291a0eac06f80fd0e462b7c538816681fb01dc0b5817d0e46307c623874928960c4c07c80fc82fb31ac0b5c01306b2037c9bf83250aa205fc97a416786262aaa0a6c18712d90526199929280f74a44118407780ee004e0a4814b18fa2ed40e0813d02fe078406f8c7f00f6004c326808c8293052463e414b8646037a09ec32501bd03de86188b50fe634640a6911681bf04f463e817d0a2203dc06f807706661bac51687810296061c176816702d6338a0c3c3330fb61f747de8803172a497a0b3c2ed05d603e411d80fc829701dc38980df145a24bc60f817d0a221bac07b83330f024fdc4ca835d25ea200c40288010aa21f743f585a1135e4ea4176922d22e62c74a178c4702ce3dcc15b944f1c59037e06f814b030e05fc5da80771636157c11840df863a037a0afc22b07e9037e0c38bb5027a037c63e414b827a31f206fc15f00ee037c0f38c7116da31dc346820d0656))))) (q (q (q (ReplayFast.packedGroup 6 0x93c07484e3078203048099049107a11ac819852708321a2487d84368183154c24680c110e220fc42d91db0a4e00ec20e92e305ad03062c98591018211cc4198831102220a416b96ed007626b2127c553091a0952018c1650302154ca8a80e50b761c7c28a825d071217bc2fa80310cc20c4443785910512093c4dc826c84bb05940c08553202620f4188833e849f05544eb8f9882f30c949d080e5063a05f40bc814c842f092c3e041798b764e8ca0d81790fb6092c85a868904920974185813b042e093c10a802e852316ec12580d905e210f4148918282a7054c12741c1800a1cd40e08faa8193472c06489d6813f3ffc04f843481ef1a3c07b4349849610d21a3c6eb19c50d0e7bc839115d10d068f28f08867f077c376827920550cf6389871700ba058a19dc1d90f750ce63158230848f1694aa18266811f41b40474217842e091c1274311a0663ef42e0816503020c4420c86831a3a1a548f58162866f123425f4335ab6e0532197d03d0d924e4a05ec319063605f40a69213030102ee05e80bb1b250c9e5788616850b0a14145c28b0eb10c6618c83230822076218cc0f918da3f649f243178b5e077482740f381f6093c079963c862305947d8818085eb000c7d441978096132a0adc29f046105560cb81550aa6056a178c24b152e093c07d80292c790ba6125825885af0f6c1c9415187e60542168c3b902a10b361dd8150856b0edc0a842af87ce054214fc64502a10a6e3258150850b0e2c0a8428387da054213cc3bf02a109d6276815084cf145c2c042618a2e12a20abc51702ad004e29d801284b314f4009424f8a7e004a125c4270025091e21480128487108c009421b8ada004a10bc4a5002508562538012841f195c1a441fd836e0f2205cc0b906f5071e27381c683f30e841c1400f80a6003a0f0c723224d071e2a4864880db01b445341018a5221843fd959c80c30c8c004c061041e07e42828217002600244c292512bd610c421693e524fe0d3c0e1812b024a39c40be406183f2071c080897b041e04bc13280610435071e10781f902fa151c009849f038e29e400641c7841e05f42a38013093e071c44287e505da083c87b81f8838f05f42a380130b96083c0b880031f52083c0fc94351a5104be282839c820307e409781e10202083c0018151042a077c0fc871f029a05f40c0816304ea0efc009849f162e071c31d9223084e16645db41c7838e1ad412141e18202083c10a81df0e3e0eac048814d02fa06040b1827500262c3491b81fd02e203e42d986748203083c09f81f9020204be004821a8203083c001815103be003431e824702e2040458b81c70d6a090c1df81808203004c2a3812f03c2236c08042478436083c96b87b50b8e35ba10ac31d0429090e32d821f1f45085610a821b8026085e2a3817c842b05340fc800902c608540b881f9064200240ef871f042e106400a9080842f083c0fc849f27c2570210ac20f03f2141431d420f81ca15340be41fd8d2a30240e3413f800604fa0fcc17d0a9605920f5c1f903fa07ac6fe41fd8bf63bd20fcc3df1bfa135c7ce41eb9b86135c2fe8f9a83cf06fc1c2401199820044663416b9cea1c1c746413d882e0f840a84107820e093c09e410b82d604f482d810a801b003465041e3801a0f3200ac00d002907860068a2e83bf003465541dd801a51f20ecc00d273d075e0068a6083a700345c841cf801a4a020e6c00d28a1071e0068d7e8387003454441c1801a51820d5c00d295d065e006947a832b0034703418d801a3fda0c5c00d137d06060068c6282ff00345e9417d801a293a0b8c00d195d05b60068ab282d700345634167801a2c9a0b2c00d1925058e0068cb482b700346334155801a325a0a6c00d171904f60068a74825f0034529410b801a2aa2083c00d14c904060068a2481cb003461e40c3801a0fda048c00d1675023e1cf818c8103558c00940758202326a025c49f0025006605f82a5020d003600c83250019006600c80750216326c025823120be4d6a025c019011e012c03a823102162cc45688b2a8033006404780750b760d1c7c288b50fba508c072404b863e003600c800d010201d437d866100320034123804b26c2080411881510c9a01d467b8f84811f023c025400d801a0c840b14071817e0ef2006c0750462042c37d80c3027a0034321821f147630ac0b18f8300e100361188091041204f4061821d00ea042c37d865d007e28fc0068c2f025e32ec7c184f529bd0246048813d8186000c006c21d0019030e0a6823122be00642dd807504621bec0728b3313ce030c100935b003a4f0a061c0030cc2465a049cb33059e2f2a03ac0750216024c03a80c3027a1bec7c1803e8127024c09ec3210279051e19d8b7c827b01d4192816281bf2a6407f89c480eb26040a882310c9a2d4c45a87dd284601d2054d5d7143101d69ab800c803302a4047818100320d84a59823100ea037c45a87dd11361c54a4d8b3881bf17cc5a940758be601d445a8b5280eb1c74a598a512cde30fa00cc361015217cc86188b50fba1c4c06f82310032526c0a393ed00ea03fc4f3401981520d842f990c3116a1f7406f823100321534a4d82ed1f1a2c2200cc5f3218622d43ee823100320c8ca4d89e681bf056c09e80c30be6430c45a810b0fba000c06f413d8032030c09e81d92281) (ReplayFast.packedGroup 6 0x23e3758333029208f4671408d8f8e0012043c237046a02bc89a40838ab23172032c4e718b9012626c8c5c807f0014063834f27623a0c628402794da032485b91ca802b00141188c85164a07149e78d0c801b00147f680c71d064ec452f82751e990026118820d16f90016006800500120eac00187b11e110036002813f0013021c01f800905ea0012004c0c3002a012418e800500060024006808f0cb605f4013806502e206543e793ef07120442032c04b0b82020c12586dd01e61b6a013d1c903010056061802700ca0052024c31d029a0234024832d011f009c0b14049804e0c74032834f05fe3cfa013c0050006009c0ef80e5007e0c940c0800d004e0014001865b043e2c547a7808f009205c4a8481f0811f01940b281cf04ea3a3c09a8f9a8093062c0248004804f06040138087864a00fa013c00900ca0014001800d004e021c0ca8165039e347413a8419113a092a046c06502fd009e0028003013214149fb808d02e2023c013849d2b69023e66585051cca1bdc35885c3016a1484a72408d92f60122043c00d010e00241268334810f0c7401fc03f00cb00140468065010e023c18d8090811f0c8437b832306823c2433c808f1216415426283308123023403286f7010e0014190822502e2000c10e81031f52198c7568107010e05c4002800d00063ea4a84408780ca00141908003011a0b1c04a866280cb0c6c002809100ca027404685c106420014048804b010e0bc204ec505287a086c1474091810e060403281630aba02f2043c00504ae01960c08163010e0194048816513520732048c08700ca0554046809102ce496446b87dd293605b2048c49302aa078c2a1809101ee05c418887db293607c2043c31b0299019618d81d3011a0014032809d0012021c0b881ab01e20e241d58317001903c60048005010e06ac0e987210fca042407c82ef04023c240ee800c813f018c13b409d800a012ca3f83890636019404683ab001a021c0b88163029a02440ee832680cb0194192800880cb0c6c046800500ca062c04e808703290276002804b064a0eac10c96c10522027c12190fc80cb0c6c00281d30e421f9404e800d00ca0bb204ec08d000a0274043c0f1010d027618d81d3112e001402581710b5e179c106809c813f00140018963075619e404f81f921f90276085816c810f012c125808704960272080c2791e95027602580fa811b00140018661013a0232072c279030102761548004811b077cb2f8321001a16b408181d70bc5018e057905680c35aa4123400581ca01840b28005063e0764a258180800b0534072806302fa1c64002892e80c700140a68061050e0c9438c808c80c3018c072806103020c6417687e3108a123404e84bc81d31c4c24686e910c5023619c809080c7018c138808d001200140ec93ef0319018e002808d01ca05f403181710e2a02440b794de80c700fc04681d902fa0394004800500c6537c197833d2a29018e04681d901ca002400280628183092c21d408d863e02340e1832502fe01ec048408d829a0014072805d02fe0c94048871901190176143854500b9020e12585c123be1f4c344406784562bba018c0ff066d001601881d7064a05f4002800d01ca072c3518397030100160338031001a1a4400280e503ae020c0b2818128960c940ec408380ba0734087818c80cf00c400680e503ae06040b186e9091a1a340b8871f0e36030412580e90642120418e843b02fe0534041806723be1a1c0ef8249036a333a033c71b0d2a4fcc03388d7027622a412c85ab04364ddc34440e982c606040b281b301870c740a640c182c60c8418e81c3064a05348e4817c806303040188181018603940b281d92895030601881710d1e060404880c3064205f418e814d018201740b180150dd203a4394866b067503a63d3817e818305fc072848d0e3e050406081630aba0402060c0e5000a043a018c71f0b7605e40728181091a00c406081c10bea07ec0b1855d02f61a549b588d710b6149c20c843d086a03a4355417b82f203940c08031018207ec0b1855d0b761c7c341841902f605e40728181006203040fd81630aba1ba442f88dd20862174420848d0e3e085425e83972a76125210ac319002a053418f81d883f716ec0e085f5000a07ec34290110e6d07ee00285bb038217bc01893a10d4e1abc23f8660838305e40728181006203049d0871f07120e941cb9013107a40cc0fd8419084210b40bd940b0aa2058c00281c10e7248642d341fb8e3e06041c480e5074a0e5c809883d1f7a05e401880c10b764894344869503f60c7c9b58163000a34740ec830d03be1b1439c827927e907ee91285bb0d120afc38f8181071203941d28397202620f4424839f02f200c40609299152e4d8401481fb04c2184cb1981df000a09e490e8162818316ec9d0871f00ba092c060824f02c64894344839707120e7c1d786e90d2a0924809883d1f7a42d410a87268063060407281790b764e8438f81652a2a00c412592250d121a5412480c1049e0e241cf83af2026071c41e8163216a34740ef86ed04f240ac10ac55105d203ec09d8215061600bc132814c849f092c91285bb0d120afc2fa8349087a4a64074c31f05bd03062dd824b0d120e941b893a6806354540b280e5030212342dd86650b961c7c2a9803113020e949d381df0dda)) (q (ReplayFast.packedGroup 6 0xf41b78f3904a61f0c128405b800a014405885131eae3fb472c831d215a08d404382371e7200b46f180b327620f64aa4403b80a200140588659259e41fc3e2805b005e07b4000805503de3c3c0f2821d063a09c42898fed1c6610342028f451e960dbc06e803b04a61f0c128834f1e7100ee0028e330162037415385131eae00dc01d8d3b1b320a5408b81251e42378c73b80bf09b20bcc7be82b91e723d642298ff51eb9037607080dd1bc6045c6cc405b80b602c608081350162052c0a6808d07ae3d2c0008055024204b485d81330226378c6cc8d3b2bf639dc79080db0066063c150815302a20ad416882b882a7052c00082290461054616c82cd001d0536002814b0002015408080b10a1645d43e2821d1e8a0f441388f4b06de048409690bb0266010c6f18d991a7639dc11080db007647840f2828a829726e4080c10102263c82080c00500a20534118814b0f8e3b0c120823b02a23d6c00080930c4204020a6c2311d860824589814d02a30014118814b0f8e3b0c164823b000208e4ae1414d80a200140588ec304620824589851118a22ebc27289bb064a288a0a5c0050162142c09fd0bb087e011451e835514f5044e02880b102424d7c86c82b7149502c60028fe3000a01440898fed111e0f5c1ea80b1163200ac08a8a4a826b029c8a241139e9642ec0028f57055e01fc7f68f451a76252c0288f5b1e8a474c79080a515ea197c7ae82050bda09f41fd8001047209a457181432a162cda083cc9504ea3192082c107020a197c0ba8099228904160828c95027e04d2082c0050a16041492a811282830a7c656413f800a140c92a413580a208c4087831d028605dc5cc41138a86328c4ba831d1679041e00286f5020e142c3844107822201440028653063a05dc10e814305ba041c18f8eaf21764f74095826b1a2e393c5e48d810b5205a451c410582260c74118813500060414087c29b19450416118804b021e04d40888197000613240828153085a092c0a0813f148654245264141800a16a409381b8827f043c09a8111032e03e4025810502a6092c64a854b253a40f209ac0050a16012cb464113800a012c089850b2d19044e001811280df01440a1806e8227001402581110992065c0bb821d27ba252c0958fd903ee39447628c95275607f2088c50b0009043e002804b2a21042e028821d02ee050c16e8cb6820f014410e817702860b7475b40f7a0de49da078c27918c90396a0590c126d5037e20c94830495031e00281bf05d64a4c3f1832910ea4e549c8409180a2030c6138ba3037e08c41c28b0901be30bc063809081bf01445d183851612083494980c786560c745ae40c3800a006c61f8c17018608c40638051000a2e8c189855106661ba428885a10b4a11ac0db898f19c6023c402880104561fac411944f185648b4aa084df02a1031e028800517460c4c2a88333012206dc92d40c3846201440028ba3260614440c3409580a23312048c051000a2e8c1af9293100a08043f5962d20e230ca028c00505fa014202cd365000101461188005012a01640488411050e03c406384e5012e31740289449184d025600280f1018e04cc04a405180b2014404880c30fb61f8c7de884523b630fc18d855924b22d72061c05905d902f604b8a4480b30c8406f8107017a03fc18d8058817b001406f841101ee024414380f10646030c4f38a19091a025c4bf837880b302441918a19000a02442088c2700b20a1c078832301864aa417591012b6e1f6c62988490b76039400280f10646031c27280bd0ab2227c271848b05e1041e0488209003a0c8c4f340f781e20c8c52240df800a104402c80f106460244083810b0642037c07b829f18ba28ec61595a31905042e07881ba81bf00142088091163e044c54c944b0122037a083c00500b203c414d820d037603de190821d1d9103c60028323012239643e389030c7208c40788411050e309c51a8c85039609fa078c00501e2240c31c87c71cb203dc0488583050e08c4a258c590207072c13140f7800a02442c1828701e21f1c0288c3f185e21f40a540f1800a1f1c72c809106320a1c19180e50e2603c46178975029503c6002809104620c6414380c709ca03fc51f820d0396491405440e580a20c8c0488c3f01fe2942061c091144603fc60b4095839208da028c005018e04b4002832101e21f1c10e809500a2030c97c80c709ca03dc00b80e51d8503de00280f1068a025400d80f3a1763f644fb40f1800a025402883210186024497c8231112603c407f801d220208247a5909b1d8103c600280c7025a001404a92f900a2006c9c78d9881cb024407f946500390146002846b0642024497c80e5161203c444991010462082476080510f6103c6002809108d6039418d8b5d0e320c84584801b050e1f1c4ba8c2e81cb001406183210646031c27286a30712428421f40c3800a030c97c863901220c6c19180c709ca0e3c4fa8a19091a02540728a3f0f8e224c52282310dda09e419089e70412526c76087db0bd621241ee84e30b66154c524824b1a0d039600280911432006c14380c709ca072c809884311024bfc19089e68187001419180c3003628d2061c005003602446138287018e139407f941b0fc6211425e848d18a102f637386e918b902d60e59452813b1564646409580b20012048c1ad0009) (q (ReplayFast.packedGroup 6 0x47c005802101a20334053802d07a616a40024077825203b47b44005814a08dc05386bd014605542bf820f1d0607b415494dd055e3e642c58004806b007c01080d1019a029c051802d005203bc1e8811502f604e408680770afe011a005c1810376034406680a701460294016811f03b2002c01a83d30d7a08dc2d4857f0135002e005803582f605fa005c1bb03020764016831d023e008406280d1019a029c05180a507a61af411b8265063e16a421d82870afe10640ed80350016056c60a8ca906ea0ccc81e817182de03fc0b84035992a074401a871305662312010c021032e04ac0c18180839f59cc11841838042065c095804b09920eac7f241458256077204dc1db03e6077c0f58efa808f077483c800d041d008606280d12b4a011c09582b90996073c05180c5019a007c01684cb19a6034421d8145008e029c04d85a923960f44012865f0306047cb5b911503b237ac0108a771d06340450f4047814e00b406880c50876026c06685a907a23f94023406d8da203ba023c1dd003e00940149153014e028c8e580a5032a1af44e4806d03ea045402342b989921344368812b01dd099600f80250052454c13289c8848f12142d4402183be07ec123826700422a9413a8224856f029c9c04261803605e40168029004e0984a5c42b3912250e4648420f82ce089453b8c5081ef132407b84a1041d05ae0f681cb03f10146a6e8c50804f0144013400582d60012157c0510685006e00d800481a70144069409380a2024a0c1c0510305011e02880468553014452f42a7861200120c2c18500090a860288524835f06bc002429580a2329a148c3b50009083e1078004838b0714002428f860600120a1c05102850a2e4d8800483ef07dc00241a5800a01440d241d180a2074213fd4ef000909de028954e84db0144769426b80a235da134c05114b60012131c0511731097e0288ce884bb0144600425980a231ba12bc05114d1095602890e284a701444ae425184be0012127cba9000909360288a8081570144055423d80a22d0a114c051163108960288b00843f224c002421b80a235a210cd21f000908569cd8004840b58c400241fd80a257820fdc05113d507e60288b4483e7014457441f180a2257a0f6c05112e507a60288fda83c758b400241df80a24ec20eecfed00090766028955483af014454e41d3aa8200120e7c4c300090736a46800483934cd400241c3a75200120e0d391000906f697c800483774c7c00241b980a20b8a0dad37f000906ce9238004835b419400241aba06e00120cacff10009063628980048317144400241818e2200120bfc709000905f6382800482f71bd400241798de600120bac507000905c60288a0082df01445d1416d80a2280a0b3c051069d05960288bc482c70144170415580a20d320a9c051179d05460288bca829b194c002414b8cae001209ac05105b9048632c800482271c1c00241018e160012077c70d000903860288ae481bb01445dd40b180a22f5204bc051169500e60288f04804315742a98c94802f001400480971b721c1c00b8021016236bc71d90bb1fbe047c6be80230146029c6b284d90072065c265963919a6128c8e596491b6e35cc2c483c48073002404b8db9016236bc010811f1aca38ec6be818f2176008c8e98d9300ae02ec6c682a101ba360c11d87ad0072431a06ec5ed22e902ee0028fdf014a011407782370ca60d52058c0971b7200847ef80a721b500860028009012e36e400b8da900fe36bc3108d8d0162364c15090bb004602ec02a8705004204c402f811f1afa02940538d65031e0374675838106fe0df46d980e11b76186c35c865f0796527c06c40e1a3d2113c3ac91dd266e09c4b308d8281bb001404b8db9002e36a402f80a700fe0f446d74021800a02c46c980971b72005c6d490bb004601fc6d786211b1a00840218d8323861eb2058c00500a236a404b8db9002e01fc6d7913d004230041e84097816200246d782af012d02c60588fa51b5102c60048283012f04dc6da4077a926001202dc091143101660488a12807b01445d7403b8b52427c2d04009800a02c401e865900763b0c2898fed046200241068ca2801308c401d8ec3041a001402882310162144c7f6803d0cb2195c01d8ec300b23d7403a8209178a2cb4a79805b1e420c7411d800900020cb4ac18f3880b70014058803d0cb2195c64d9067012d01660028051046202c42898fed007a195c01d8ec31fb63c8411d9619000100f67ad823100a200ec7618241047a3c8486c8000807700140588e59000a02c4af4803b24da0014058803d1eb619649b180011bc61f1401d85131eae010c11081ef03e6016c7ac91870cee3d2c26c8059037a1ad202dc0011bc6135c02c80f5058a292a02ccc5d1eba1a141159124807b014401d926d26c6000403b8f2121c6553c525403b800a02c472c803b1eb600f49b1800100b201dc7904059800a01440588e590a2600ec01e936300023d6c7f682dd1fb6438c7ae831d21de17f45748f38807b0014058803b1eb639647618231048208f402c8f208077001402880b10cb200ec761803d05ba257c790950716dd00f6002803b0162396401e8f0f0472000411880511d8608ec1598f20807b0144138803b1d8602c471981e90462016c000805504763c84206840526be03747a28f4b056e) (ReplayFast.packedGroup 6 0x4a407680cf129e017c4f08f42801b00cc0ee8cad03020e6402082c10166077411a802d00a2003432f83d3006a3c7a006c1dd1e363c8c11a802d0242003418e83d9010e554c0ef405180820b040598235005a0b0c0ee8231028653cc18e83d9010e013409080511ea23d046f48f6300d313640ef405180ea4a74a2d404d803e029402f4041846e0e62006c1dd043a05dc037400b82960652003d0bb0052002c020800d000d01067ff8636801b42ec076800901a253142444007801610e40148f4302520a0c00480071fde007c1ce8040801700a40ee8fd91296002405080a7019a4eac00280ed21b6002c1ce858f030600348ba90911d8101060c18051182d00de26a8294805300a4019c17b01dd00a60ee80331ebe4eac031801702c63d8c11880371e2200a405880411ea61a1c3388cb0805300cc11883130051011e0908074806f3c8c11c8001006e4d5452b804303de3d840908220808307749d58461013e34f2014c1dd00663d7c9d580171ec601044eb815100521a5c7b081531fbe0d22020c1dd2756018cb6b8627226e06c411b95e6806707740198c5d013a32b201bd14526a900ce0148f61006618741cc40338aa200cc7a6965d006e42b4a2f403780523d840ee803503ba08c411c8f6301de1b3c342936300ea08347624035824203c2019c3c7073100a631c8180804b09e47a640238666037200bc0632499003e7ff918501f5003685d894b129e060412885ed014e15ec00b80a5046616840048001001a0e7c007400d9296029c2bd90bb019a028c0ee8353064a0c740068047044a272c08b926d1a010086066818101de38ec8a291ec802f0014937400f801e3c7c0768f22801f07740a1829503063d347af82890ab23d1c59283b30bda564a005ce7901da39d2002c00b0042033c06880cd03ca00b40078023056e00147488e8b1cd601fc74383b30bda02ec2e58e550182397a002c2b701a200840028035001e005c0118033003e029405180cd226a16a418080b703ca01c40b480251ef23ccc6ff87611e2e07bc0dc8ed11c8e3f0c9a14025804603440108005006a003c00b8169056e00cc00580a50146033489a85a9019e029c0c1802502f2063c06d92b301721df4a6e917e804b05a4016801f004a0b9c01483b30bda02ec906814d063e0b940ff83e50d72096c0268dd51bba034c4e74023805a029c1e880d1001e03140668d11000a0c040108035002e00a4051802d003e009417385a91aae060c89a8cf325661df43c491551a0a002c6a7807f1a920ecc2f680bb241a07fc0b581b91a89003e05180cd018a03440028021006a44d42d482b7001e00dc011809b01da163c0c18cef2d6a309a01ac029003e0c7c086400f806e00a406680d1000a00b400f802505ce16a4010800f0136163c0c180ed0252002c0628041076617b4906814d017607fc18f80351ac6374c0b489ca806b063c1e283e5006a06e46b840419be2369c0c780b8806f003c04d80cd01a216a406280cf016e0794075807703b2051402082891bf235446d88053006e036c9a08285230101066fa8d4b1f0e3cbc029818f088a36ac06d803302d201040348f8f05a208bc16c82a51f2503ae007809b0052028c002802d003e0094173800b0042031406780b7014e02940f283b30bda172c906814d01760b940ff86b904b60c7c0868155027235440758ece82ab36547958d351bbe05a49a081b91f8638b209cc4450272357468d8d2519ea181c0c782ca827303ac76b8ea31b0a181cb1b40eb84fa1ea411d89e7003a363a04dc00b0042031406780cd03ca00b404d8e8d1cda344c1448e89076617b405d85cb1cae3984060c23b0f51026e0f2802d025203b47428e691a1e0ecc2f685cb1ca602ec3d4823b1cb9003e066800b0042003c04d812901da3a1405d81d08137002c01080c5019e033405b802d1d1a39b46e48d1300ae0a2422282a303363a2413783b30bda1d6499b8e56801f00a4010801f000a033406885a9063e043400580c5019e003c06780c501820a24068817f0176026a060cd511b623cc40b4835b02d9003e09480ed0b1e0644014801f0306309c18f810d0272003c07580bb1b4d003e613819103d500160058021018a033c06680a3014a00b40aa8005003607740a2826925c2187408f80c1001e076c0c8809b01da163c0c18c2703d704e407582f31b1503ae0c880b901fe5aac69890e501d504e6677918d1ac5026e04d8d6719ea37e409c8dde8137014c1798edd1b1e349404d8ef883b707446e482f31cc107460768dc505e63972007c0c501a2033405b81e5002e05ac7488dc71cbe344474581831cfe036c1568033053a0ad4007416b818a03440388d2305e633ca038c0d1002e007c0b4816b03063e5479982cd00ae01c20c1c39704ea309a0b5c0cf01a205aa0bccdff1bee01fc6f9416b83220f948c68dff1bba53741ad816e81830014005802d014a09a497081790146055401080c501a201dc1d9814d04a609840604035806a05ac0c18e7d01da3a020c1c3e5231a163c6f6416b9b4603b46d040359a8603b46a34005814602940aa800b0042031406780d1019a029c0168035025600140a683b307a201dc0f6816b02fe0e5c0ef417f9f1636ac7c38f2f1d12352c09cc057013711140b4807080ef01dc7b88f7905123db203bc0771ede01fc7b54005806a)))) (q (q (ReplayFast.packedGroup 6 0xb54306874d0bb6039c2c284b10a321d3a013c0bf029e0082012c1930dd61c4c22a855b27e6235c46c87dd11521fac176922d05b61e8466840218b5a0ccc375951324be259470692bd015a081c108821311ae08b40c780bf0fba0bb416d96828033083451f40158292544c466904128c6064c0298018801304441188029240e0734025871715be002407080dd0a8618ac1d5823c801300a456f81cd071208c4088802700122c941049463192a09fc31c8aed002900260148231004e0444903804b0da207342c180091626154c97a8024801300a411880270222481c02585830da20734104956128c645c4194802b04fe0084004402b863e2e3a014c231005200ac0178033001a08241c29463037e2942019c111007a1aec0b680b12936152c38985590fb640a444b9033049a08f41ce80df0756007c480402f805208c4017949b0fc2220401981ad043205449b38164806700bc06e86bb025e0264937402f8052003401582310412518c001802f288e043a017c231001a0352015c0290462044400d827f0c7200ac06e80151a1a54245768227279e32441c493eb029603da015c001025600aa016c2791df100ae0148231005a00ac511402d805208c401581e7007900ae104827f022213447e084cb09420e240cb8639026a154c0158aed075609b2015ceb9040a48c4148806a805308c408880e11626279c014801b164a5324015802d01f2134411883ab00060d5c13a80c6805b154c0df82ed0fb61f8c819879910ea3ec40b98595083201cc235843a80570004088812b032d00a60008b1301c2044459e831320ee15442ae8b250b4a049c0cb4027801a009c56f8b24804f0444903804b0da2073412c800d0b06154c1898025967a09fc010831f004d00860518fde802f00040068017164a0cb40c583130aa206d44f382592b5a47240db81270fbe065c00e40178626156412c401195aa0036167823080170484b17400981920702003c165147e316483b8ca2800300340008009011a002c0038111027d002e1d680f28003001c088800900160634096813321760624143800709ca005c05280a7019e034411b83d700020c7c192843f04be0e2421d876b03822bd411893cf27920254049825903fa071c00886011399005e4a590bb002e02cc4fb4017891210fa005c0070222002c046805b000e0024118801700024f3c0968133017a03fc6bc81bf289600f200bc00d0041002e00482870016003401282310052005c0b7809100b223b450a8a1b28b61c4c0714017800e1394015944b016a005a015cc5d00560a7c0818c5a805700f40af8c5c8053197c0de4025801a002c00480210462000432f81bd0456317402783750ab20c4c0b84021846e013411a400d831a001a005c17b00120a1c00384e5020218e40a5800b0462003402c80172896316200bd44918950036143810300b5002e118817b0202052c08e800700120a1c272805b039603fc0548af7108d00260c580078042001c2098180800f00cc118800b000e002c0068009002745146b0906d23ca010c002802e8013002c006813500123c8c9aa829501260f1c01240098012002c00980ed0252005c7a191850b41005e0c0800b011238ec6a9963901760002009cec501da04a4760906f1d7d002e006800b026a004c0c08121043a08c400b802b2a0e3abc049945b007608f200bc5510b41004e00481af0052004c118800d043a04d400581dd0056541c7638eaf00c6005c04982372cb500ae13692f502c900a60068135078e00a41ec906d04621014b39402988ce11940ee8229035e00a4006800b043a032c0f88b1f0666161c79e4013801a087401481350b0e2c7c76080371d5d0036019803503ba003412a81e904ee004c016831d005500b6006802104ba00cc8a18405034601ba015c00103ba01a46f095dd1e6e012479d40138026003412e825503ba09dc01981e9006a000408b926d023604540c48b8500560c740fd83d92bba2912009c297001b008401a81dd008e02ac0388413081a003407786d30d9e070c8a08625087e046c09281a7086a0a4c33b846103fe56c41338243005d00360108071081a104c21f802100e242f40368075050e104c2068405008e003414980290066002c0ee80ef063a10d43678419005a1ad407a8463042e02bc10d8157002500b60ee816701de1b3c019868500820142006c06d00ea0a1c014802100e2104c004840d008e00cc01a800b03ba045c08d926d01de1b3c149831d086a059c20c80130d0a00b48b08225001a075a009c695002e004c072803e80eb000c0104071808e00d40e74047808e0602037c033027a58a421a40478042104c206804680d307cc1158256808f0a6421f40218066001c0c0865f004207da01ac033006a077411a90ad26c60f1cb0c808729e60c740c0802d00a2010476280471e75014601681dd1d823cdc023c20d03f2048485d4041805a002c0ee804100a23af41068047217501460f981df0552134c090808b028d01060ee8f4100d237a2016c00b03ba0784016403580660ac2016c2571e8100362c78e73096e35e2005c02d001a0774005823126ca00041158cac805b07740168cc3001a00a4077817b26ca095412e813503d209dc1eb83251e7659740f9810506e900b60068033030203bc367802d0012035c09a865f2746017a016c033001a) (q (ReplayFast.packedGroup 6 0x5404189400f8462003c0058033193600040334033800608c4007800b0e264d84019816f02a2054c37590710b66011c3f4403380164d84118800f000e023c94885f10d9e0a2c01994a504824102019c00b002e00041878b33004306fc00fc325148900660018287002b062c2d2400f800e003c00a81650032078c0a8401997f6056a00ac003001e001c0058713002e172c118803b26060a6c31f902902a2074c1438897063a08f2007c3330015001e1188015002e00ec18e800f000e000c145817b0316009c8a0824700be007c11a831f0042024400c4021826a0a2c0bd818b004e00d48a0824700be007c11a801901fe36446c3823b1b2d006600c802101a63a9200ac003001e001c14586dd0d9e05ec0c5800b002e08c400a816703b200e4114831d004e45042d28061217615441d88217063e09cca48805b0eae15344f340159d9a0054192803f003203fc01a8da4802b04d47668f2d041a09b2007c007031606ca003c00702ba0054019804f001608c41898559001d013e0018231000e0a1c005871302ca337c022c325047900ce0018231002e0a1c005871326c200cc02181e32afe054435a8235045600047814043849a18ac0704033800e057400a823100160c4c2a885550be217dc04086d50b7e03ec022958a802b08c400b800b0046037400a820d190a078c9b091e3279e2bba003c0030016001c613823101ba28d407f83f500864f3c0f18c84800f001c018c231001600dc0188199144500c6a35800a800f000c02d82870016200c40288010fba20fc4438fbd000e4d840f185f70712506c0548a4514920a3451140078462005c98180068017005c00587170e3200c47d98b8f063a0072018c0170016042c38c831d171d002e001801700620a1c0058231192a328c106897500662cf2024c31d007500ce00b80b1063a0c9401d8a51037e4a4a018c003002e30fc145817b0016005c1188c65195a328c24693ca8017000c00b80330016012414581b30d9e080419285ef01860e2417587e3108a3194528854d0061012600b8049009e010463295a314a1013e192800a8093005c64a400b800600cc00b82310092002c14381c502822cf431582152965002e00b82a7009208c400581408093012415380170462012e0588cad15ba2cf2024c135002e050c0198f350016005c083400b80162fec36a86cf2cc1010e19982ed07ea1f6c3ee8fbd0fce200c9f9925f245a0d741af800108aa0a940ce80bf06a206a48c486a08083000c61f403f80060c9402d403b85420cccab240378006016c01e95a302d900864e28262803b092caba4017806606ea002c05b0007000c08882b9006a252c050800507d5003e1188c5900130834820833300024c0c10683130fb60524a3184550fce064c15280bf202e06a411f95090d41000634e869f0dce1c4c00485ad002e000431c800f066600fc02a822b006d003e004800f011608c2007c00100560024245804902de132c26480f90712375c2f282308003002401085fd0c0e00ec00e871f0082012c24585f9007a00041c4930f110a1f9417680f90222132a000c4930916528c26784c90fb600040ba8fbd001e37ec17984db1145010638f85ad0dce1c4c57f88a910f61f6c425838905da03e425c816f0212134401e84e52439007601d80170e46007401d86e700861fa446b82f9007a010426d9042808300ec004804311ae1b9c3f4803d0b5a1c4c57f91c50fb60bb417580f90082177c44b40418e26228c314855d11d601040b7404d8f660baa023c0491151010e004803b0dce1c4c2d688a90fba0bb407c804b007a124c020c111032d00ee010822b00aa005c00485ad0d3a1a7c3738713066600de020922d008e010c40188a909b600ea010c01700121a7434f8713006e0ccc80b803f07ea0d1c3f487eb0c7e1f7440282eb06ba176c03e8020806f002401b8365002e16b43738723007a09e4306888b0eaa007417b4037801216b43738713006e0bdc3f488a90006012e0b78049891a00f201bc0170e460076070831d0541005e004871312da1a4410887e10fb640a444087e715fe0aec930848b071217f41b29017112e12bc724816e801300740b2801d002e09c434b869502a6489420c81610fb640cc3f38231001241c40b787250556092a00ec33300f6005e34b869d0d3e17e434a82310456012419983132ace0d1c3f487eb03261f743f9880505d60d74100820305a6005c136831d134a012c5be401785a60c4c199834703260fd42a880370012005c00e8ad5063e279a01bc31d0e46059c01b89b3170e012e2639116806f57942dd936101b20924015812116f20c1401b8a7716c90126391816502a60384af2831d04920a8404b8305205a41c2021c35f00860d72023c0ad00864bd201dc03d06661a7434f86e70076011c31f85fd05ee24440204047807a1b9c34f869d066600ec1ca803e8087063c07e40418eaa1fac46f880520860d7c0ac835c807f16b419986e7068e0bdc4b281930fd21fb43f587dd11122014981860d06ba015c07e403b8b5a25b40cf87db0bfa5092000c119000100de08f8000806b04ac0004033826e0002017c17d000100ae0898000805302444ed402782620002006c16f001a2c22012c6c7030900862d68021040e084c05f802504220ccc3758713004e015402b82fb060e1fa43f688a91112) (ReplayFast.packedGroup 5 0x3162009c003147e0164a0d87e3108a03fc2a681230979001600386390022003c118800503960a040048aed2a1229444f381a5149100460b282310022001c001820d02de18e40a581cb050205b4022932680230544000c001064a08c4000801100260c74001822b0dde05bc0b682a100f1004e0098231000e18e40068011003205b2009c01502ca004601182310022004c528801b000617e411880110052004c0118a51049e08ac003802b001a016c51a94dd0bf2087c0168a228053004400a8a3f00470c94000401d800630ba008c23100020044001801d012203fc377822b00920c1a00ec0070c72003400cc003012203fc2a686ef0456506c18387e10fc60ca4444884503561a54305860f0d96088c03f84bc8023000c04880ff0462000400a86ef045629bc18340018462000400c816d0022001c31c8adc8033000c0088091041203fc003863904565b3a008c0e10002279c00180010052004400c93bf1649006607f8b2528960a52008c01b000e18e42fc80130095000611880070c720004104822b048a526a000c0030bf20004127801b000e00ac09a8231002a08ac59680e116122c9400694dd1dba006418f8010803308ac377832b27820c1c671813b01f206dc85d81888003000411880070c7217e4025400184620004391831f00750006000822b2ba641c43f487dd2936038200ac003003205bc118820b0029006611885ad0c7e0834026808b0456083431f84b32d9d0056001805b064a2c22009c0010456574a007c65f000d003609080068017537465f40078006001c007823100160034004816e801b0034003800f0462002c389800901ba0a2c01e817b091a4f2c0a8400d8016001c007823100120c9401b4007800e0054006818b03aa4504009400d8006001c100800b003205bc00694628033000c0038201043a008c17587e310ea21143ed90331f7a0a1c118800b0e26006401e804309ce021400e4019800e080400594632902096200ac0150046001c100801905d5008e11880070402002c01180dd062a45c200ac007043a062c24a8012801f000c192800f00b6001c100801502da0bac07f854d0fb61f9c01881c9054e26041c480dd29ba514a018c231001605447c8831d012d00560138003064a016c00382710462080400a800a80331f744018030802b1c4c375831320820baca3188cd029215440c98455054a1f6c81480bf00a6006413d88971076199c43180e909220a72007c231000e08040058165062605242a881b7002a09aa003c00f000e00d4118863f001600240a84035801e001c118829b00670634147400f801e4c4c00b800f02f60a2c118800b02ca))) (q (ReplayFast.packedGroup 4 0x534118800102a24a44599800f0fba200c010835e801f00140008007029a002c118815125222ccc00a941b003d002e0058005000e0534017823100020ca439c855102a20cac5c1800f0fc621d4add831f1489003e003814d29360c74599400b800a001c0a68001001632340028007029a00040a88005000e0534118800101060c4a001c00318b9002e0028007029a00046564005800a002c0078713064a042a007c00f000a00441928b6f0016328c118801106ae518a007c007046218e400981cb041a003c00880050462002c4ba8009064a2cf2007c71f0bd22bdc442400b801e08c400980050052002c00c801d27fe337a00ec6a703565a7c18f82bd04d1006600580130052003c0028011003200740d286a716de06ac1949170803b4ffc7e740198462001419283568017006c0078007046200ac0098011002e0064b6381a516de04d40058b1e8033001c0158231002e1c5400c81a5193d00660088b6f043a04d465b40178d8e08340c24013801e009c00e80170c7200ac118820d004a006c0118a5d041a068400c81a50025009e020801d000e00ac1188027000a004401685a50aa20c4a016c20d0e26008c0d083250025000e00181828053000c02e402380060a1a00cc003186d00560018c328027000c58440058006001402c8013072e) (q (ReplayFast.packedGroup 2 0x2c0068cad0036008c003802b0462083400b8c8d018e3f3c5228325189d00360028c9a801732b400d8c8d00ca0052004c0050462002464d4005801a000e0008005000e08c4015814d0006006c0a88015195a0c4c2a881b5148a061ca0d4003800a001c0a6800100060014003814d000232340058005000e) (ReplayFast.packedGroup 0 0x300660014000800902a1001600080050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35837 : (runProg 6 (evenMask 217) (s35837,get4 s35837 0) p35837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h56 h64 h68 h76 h84 h90 h91 h94 h102 h107 h110 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z4986,Z864,Z864⟩,⟨Z1852,Z5696,Z1852,Z1852⟩,⟨Z2626,Z7286,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z288 102),Z3780,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1092,(R Z5122 u84 84),Z1092,Z1092⟩,⟨(R u102 Z2067 102),Z5837,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2761,Z7457,Z2761,Z2761⟩⟩,⟨⟨(R u26 Z460 26),Z4104,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1447,Z5270,Z1447,Z1447⟩,⟨Z2279,Z6923,Z2279,Z2279⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7631,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z689,(R Z4596 u107 107),Z689,Z689⟩,⟨(R u65 Z1701 65),Z5576,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2453 u107 107),Z7084,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3427,Z7795,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5023 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1900 102),Z5766,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2649,Z7334,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),Z3824,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5155 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2848 u56 56),(R Z7491 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4188 u84 84),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5293,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2308,Z6965,Z2308,Z2308⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7692 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4671,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z5611,Z1746,Z1746⟩,⟨(R (R Z2501 u110 110) u128 128),Z7138,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3471,Z7831,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z983,Z5045,Z983,Z983⟩,⟨Z1977,(R Z5789 u107 107),Z1977,Z1977⟩,⟨Z2674,Z7384,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5188 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u58 58),(R Z6543 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z2938 57),(R Z7524 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z609,Z4375,Z609,Z609⟩,⟨Z1577,Z5511,Z1577,Z1577⟩,⟨(R Z2347 u125 125),(R Z7000 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,(R Z7740 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z778,(R (R Z4727 u56 56) u120 120),Z778,Z778⟩,⟨Z1779,Z5638,Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z7173,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z3741,Z194,Z194⟩,⟨Z1062,(R Z5069 u84 84),Z1062,Z1062⟩,⟨(R u71 Z2018 71),(R Z5813 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7419,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3898,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5241,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2209,Z6895,Z2209,Z2209⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,Z4467,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5552 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z7037,Z2423,Z2423⟩,⟨Z3378,(R Z7764 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z804,Z4931,Z804,Z804⟩,⟨Z1821,(R (R Z5669 u56 56) u120 120),Z1821,Z1821⟩,⟨(R Z2581 u58 58),(R Z7248 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z875 26),Z4995,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1858,Z5703,Z1858,Z1858⟩,⟨Z2634,Z7295,Z2634,Z2634⟩⟩,⟨⟨(R u102 Z293 102),Z3789,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1101 u30 30),(R Z5126 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2081 u120 120),Z5842,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7464,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z481 76),Z4119,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1471 u30 30),(R (R Z5274 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u76 Z2283 76),Z6934,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7641,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4619 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1712,Z5582,Z1712,Z1712⟩,⟨Z2461,(R Z7097 u28 28),Z2461,Z2461⟩,⟨Z3443,Z7801,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z919 27),Z5029,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1914,Z5772,Z1914,Z1914⟩,⟨Z2657,(R Z7343 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),Z3835,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),Z5865,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2863,(R Z7502 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z585 76),(R Z4219 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,Z5297,Z1553,Z1553⟩,⟨Z2318,(R Z6972 u28 28),Z2318,Z2318⟩,⟨(R Z3233 u64 64),(R Z7696 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4684 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R Z5617 u107 107),Z1752,Z1752⟩,⟨(R (R Z2506 u110 110) u128 128),Z7147,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3491,Z7846,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5051 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5794 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2681,Z7392,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5222,Z1182,Z1182⟩,⟨(R (R Z2183 u110 110) u122 122),Z6695,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2943 57),(R Z7529 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z629,Z4399,Z629,Z629⟩,⟨Z1594,Z5517,Z1594,Z1594⟩,⟨(R u62 Z2360 62),Z7011,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3323,(R Z7746 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z785 76),(R Z4913 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1789,Z5642,Z1789,Z1789⟩,⟨(R u121 Z2551 121),Z7198,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R Z5102 u84 84),Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z5817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2722,Z7437,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z421 65),Z4071,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5246,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2244,Z6899,Z2244,Z2244⟩,⟨(R u57 Z3030 57),(R Z7593 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z663,(R (R Z4504 u56 56) u120 120),Z663,Z663⟩,⟨(R u94 Z1643 94),Z5560,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2429,Z7055,Z2429,Z2429⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4936,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z5676 u107 107),Z1829,Z1829⟩,⟨(R Z2586 u58 58),(R Z7256 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z882 26),Z5013,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1862 68),(R Z5754 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z7303,Z2639,Z2639⟩⟩,⟨⟨(R u7 Z305 7),Z3801,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1108,Z1108⟩,⟨(R u57 Z2093 57),(R (R Z5847 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z2790 62),Z7479,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4153 u84 84) u107 107),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u94 Z1481 94),(R Z5280 u107 107),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u76 Z2287 76),Z6941,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7648 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4636,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u38 38),Z5586,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2475 u64 64),Z7105,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3449,Z7813,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5036,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1957 102),Z5777,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2662,(R Z7356 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2143,(R (R Z5870 u56 56) u120 120),Z2143,Z2143⟩,⟨Z2868,Z7513,Z2868,Z2868⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4239,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u27 Z1559 27),Z5302,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2332,Z6985,Z2332,Z2332⟩,⟨Z3256,Z7714,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z749 71),Z4708,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5623 u107 107),Z1758,Z1758⟩,⟨(R u57 Z2516 57),Z7154,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z5055 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2689 u56 56),(R Z7401 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3879,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1196,Z5229,Z1196,Z1196⟩,⟨(R (R Z2188 u110 110) u122 122),Z6887,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),Z7557,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,Z4416,Z644,Z644⟩,⟨(R Z1602 u91 91),(R (R Z5529 u56 56) u120 120),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2401,Z7018,Z2401,Z2401⟩,⟨Z3333,(R Z7753 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z795 76),(R Z4917 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5648,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2564,(R Z7217 u28 28),Z2564,Z2564⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5111 u84 84),Z1076,Z1076⟩,⟨(R Z2052 u38 38),(R (R Z5825 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2735,(R Z7444 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4084,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5251,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6911,Z2250,Z2250⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7598,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4560,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),Z5566,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z7061,Z2437,Z2437⟩,⟨Z3412,Z7778,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),Z4973,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u4 4),(R (R Z5684 u56 56) u120 120),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7265,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R Z5018 u56 56) u120 120),Z909,Z909⟩,⟨Z1871,(R Z5759 u107 107),Z1871,Z1871⟩,⟨Z2644,(R Z7322 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z314 7),Z3811,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1119 94),(R Z5151 u84 84),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2100 57),Z5853,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2838,Z7486,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1499 u125 125),Z5288,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2296,Z6950,Z2296,Z2296⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7683,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4648,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u38 38),(R (R Z5595 u56 56) u120 120),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2485,(R Z7132 u28 28),Z2485,Z2485⟩,⟨Z3456,Z7827,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z5041,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5784,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2666,Z7364,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5181 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2154,(R Z6363 u28 28),Z2154,Z2154⟩,⟨(R Z2874 u120 120),Z7519,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z595 76),Z4248,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u27 Z1565 27),Z5309,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7736 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z761,Z4716,Z761,Z761⟩,⟨Z1767,Z5633,Z1767,Z1767⟩,⟨(R u121 Z2535 121),Z7165,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3733,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1053,(R Z5061 u84 84),Z1053,Z1053⟩,⟨(R u71 Z2010 71),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2706,Z7408,Z2706,Z2706⟩⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨(R Z1207 u56 56),Z5237,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2198,(R Z6891 u28 28),Z2198,Z2198⟩,⟨(R u121 Z2963 121),(R Z7568 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,Z4443,Z650,Z650⟩,⟨Z1606,Z5545,Z1606,Z1606⟩,⟨Z2407,Z7031,Z2407,Z2407⟩,⟨Z3372,(R Z7760 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z800,Z4925,Z800,Z800⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5663 u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2572,(R Z7238 u28 28),Z2572,Z2572⟩,Z3551⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3764,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1083,(R Z5117 u84 84),Z1083,Z1083⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5832 u56 56) u120 120),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2744,(R Z7449 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z440,Z4092,Z440,Z440⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5256,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2259,Z6919,Z2259,Z2259⟩,⟨(R (R Z3069 u91 91) u107 107),Z7614,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4579 u56 56) u120 120),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1689 65),Z5571,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u107 107),(R Z7072 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3420,Z7787,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z853 65),Z4981,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,Z5691,Z1847,Z1847⟩,⟨Z2613,Z7274,Z2613,Z2613⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z866 26),(R (R Z4988 u56 56) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u68 Z1853 68),(R (R Z5699 u56 56) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2629,Z7288,Z2629,Z2629⟩⟩,⟨⟨(R u102 Z289 102),Z3782,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1095,(R Z5123 u84 84),Z1095,Z1095⟩,⟨(R u102 Z2069 102),Z5838,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7458,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4108,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,Z5271,Z1461,Z1461⟩,⟨Z2280,Z6926,Z2280,Z2280⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7632,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u94 Z690 94),(R Z4600 u107 107),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1703 65),(R (R Z5578 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z7090,Z2454,Z2454⟩,⟨Z3428,Z7796,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1902 102),Z5768,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2651,Z7337,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z3825,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5156 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5861 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2850 u56 56),Z7497,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z582 76),Z4199,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5294,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2310,Z6966,Z2310,Z2310⟩,⟨Z3211,(R Z7693 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z736 71),Z4672,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1749 102),(R (R Z5614 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2502 u110 110),Z7141,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3472,Z7832,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z992 u28 28),Z5046,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),(R Z5790 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2675,Z7385,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R Z6555 u28 28),Z2164,Z2164⟩,⟨(R u57 Z2939 57),(R Z7526 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z620,Z4383,Z620,Z620⟩,⟨Z1583,Z5514,Z1583,Z1583⟩,⟨(R u62 Z2351 62),Z7002,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3320,(R Z7741 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z779 u12 12),Z4732,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1782,Z5639,Z1782,Z1782⟩,⟨(R u121 Z2547 121),(R Z7178 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3742,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1064,Z1064⟩,⟨(R u71 Z2019 71),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7421,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4052 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5243,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2210,Z6896,Z2210,Z2210⟩,⟨(R u57 Z3021 57),(R Z7590 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z656,Z4500,Z656,Z656⟩,⟨(R u94 Z1633 94),(R Z5553 u107 107),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2424,Z7046,Z2424,Z2424⟩,⟨Z3380,(R Z7765 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z808,Z4932,Z808,Z808⟩,⟨Z1823,Z5670,Z1823,Z1823⟩,⟨(R Z2582 u58 58),(R Z7252 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z877,(R (R Z4999 u56 56) u120 120),Z877,Z877⟩,⟨(R u68 Z1859 68),(R (R Z5705 u56 56) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,(R Z7297 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z294,Z3792,Z294,Z294⟩,⟨(R Z1102 u30 30),(R Z5128 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨(R Z2771 u125 125),Z7469,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,⟨(R (R Z1472 u25 25) u30 30),Z5276,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u76 Z2284 76),(R Z6936 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7643 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z705,(R Z4620 u107 107),Z705,Z705⟩,⟨Z1714,Z5583,Z1714,Z1714⟩,⟨Z2463,Z7100,Z2463,Z2463⟩,⟨Z3445,Z7808,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z926 27),Z5030,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1923,Z5774,Z1923,Z1923⟩,⟨Z2658,Z7347,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z3837,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R (R Z5866 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2864,Z7503,Z2864,Z2864⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4220 u107 107),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u27 Z1554 27),Z5298,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2319,Z6976,Z2319,Z2319⟩,⟨(R Z3234 u64 64),Z7701,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4699 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1755 102),(R Z5618 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2507,Z7148,Z2507,Z2507⟩,⟨Z3493,Z7849,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z5052,Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R Z5796 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2682,Z7393,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z364 71),Z3876,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,Z5225,Z1184,Z1184⟩,⟨(R (R Z2185 u110 110) u122 122),Z6884,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),(R Z7530 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,Z4404,Z632,Z632⟩,⟨Z1595,(R (R Z5518 u56 56) u120 120),Z1595,Z1595⟩,⟨(R u62 Z2364 62),Z7012,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3325,(R Z7749 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z788,(R Z4914 u84 84),Z788,Z788⟩,⟨Z1790,(R (R Z5644 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2560,Z7200,Z2560,Z2560⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,(R Z5105 u84 84),Z1073,Z1073⟩,⟨Z2030,(R (R Z5820 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2723,Z7439,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z422 65),Z4076,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5248,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,Z6900,Z2245,Z2245⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7594 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z665,(R Z4555 u107 107),Z665,Z665⟩,⟨(R Z1657 u128 128),Z5562,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2430,Z7056,Z2430,Z2430⟩,⟨Z3386,Z7771,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4966,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1830,Z1830⟩,⟨Z2590,Z7258,Z2590,Z2590⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z884 26),Z5015,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u68 Z1863 68),(R Z5755 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2640,Z7308,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z309 7),Z3803,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 Z1110 94),(R (R Z5148 u84 84) u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2095 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7481,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4155 u84 84) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1484,Z1484⟩,⟨(R u76 Z2288 76),Z6942,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7650 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4639 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u38 38),Z5588,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2477 u64 64),Z7123,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3451,Z7814,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5037,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1963 102),(R (R Z5780 u56 56) u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2663,(R Z7357 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5176 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z5871,Z2145,Z2145⟩,⟨Z2869,Z7515,Z2869,Z2869⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z4240,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u27 Z1560 27),(R (R Z5304 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2334,Z6986,Z2334,Z2334⟩,⟨Z3257,Z7723,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4709 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,Z5626,Z1762,Z1762⟩,⟨(R u57 Z2518 57),Z7158,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3727,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5056,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2694,Z7404,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z368 71),Z3880,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1199,Z5231,Z1199,Z1199⟩,⟨Z2191,Z6888,Z2191,Z2191⟩,⟨(R u121 Z2957 121),Z7558,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,Z4419,Z646,Z646⟩,⟨Z1603,Z5531,Z1603,Z1603⟩,⟨Z2402,Z7020,Z2402,Z2402⟩,⟨Z3337,(R Z7755 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1814 u67 67),(R (R Z5650 u56 56) u120 120),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2566,Z7220,Z2566,Z2566⟩,Z3546⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1077,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1077,Z1077⟩,⟨(R (R Z2053 u38 38) u56 56),Z5826,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2740,(R Z7445 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u65 Z430 65),(R Z4087 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1358 27),Z5253,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2253,Z6912,Z2253,Z2253⟩,⟨(R u121 Z3045 121),Z7602,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4564,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1668 1),Z5568,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2441,Z7063,Z2441,Z2441⟩,⟨Z3413,Z7779,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),Z4975,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1843 u4 4),Z5687,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2610 u122 122),Z7267,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5020,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),Z5762,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2645,Z7326,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z315 7),Z3818,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R Z5152 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2102 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2839,Z7488,Z2839,Z2839⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5289 u56 56) u120 120),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2300,Z6955,Z2300,Z2300⟩,⟨(R u62 Z3181 62),(R Z7688 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4652,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z5597,Z1740,Z1740⟩,⟨Z2487,(R Z7133 u28 28),Z2487,Z2487⟩,⟨Z3458,Z7828,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,Z5042,Z971,Z971⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5785,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z2668,Z7374,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5182 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u58 58),Z6395,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z2875 u120 120),Z7520,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z599,Z4251,Z599,Z599⟩,⟨(R u27 Z1566 27),(R (R Z5310 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7737 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z768,Z4720,Z768,Z768⟩,⟨Z1770,(R (R Z5635 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u121 Z2538 121),Z7166,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3735,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1054,(R Z5066 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R Z5806 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2713 u120 120),(R Z7413 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5238 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2202,Z6892,Z2202,Z2202⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7578 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z651,(R (R Z4459 u56 56) u120 120),Z651,Z651⟩,⟨Z1614,Z5547,Z1614,Z1614⟩,⟨Z2409,Z7032,Z2409,Z2409⟩,⟨Z3373,(R Z7761 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z801 76),Z4927,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨Z2573,Z7241,Z2573,Z2573⟩,Z3563⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3775,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1086,(R Z5119 u84 84),Z1086,Z1086⟩,⟨(R u102 Z2057 102),Z5833,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2745,(R Z7451 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u26 Z446 26),Z4095,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z5257,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R Z2264 u12 12),Z6920,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3071,Z7615,Z3071,Z3071⟩⟩,⟨⟨Z683,(R (R Z4580 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5573,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u107 107),Z7073,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3422,Z7788,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R Z4982 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),Z5693,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2619,Z7276,Z2619,Z2619⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z869 26),Z4990,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u68 Z1854 68),Z5701,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2630,Z7289,Z2630,Z2630⟩⟩,⟨⟨(R u102 Z291 102),Z3783,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1097 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z2071 102),(R (R Z5840 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7461,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4111 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5272,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u76 Z2281 76),Z6927,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3106,(R Z7633 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u94 Z692 94),(R Z4608 u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1704 65),Z5580,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,Z7091,Z2458,Z2458⟩,⟨Z3430,Z7798,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5027 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),Z5769,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2652,Z7338,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5862,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2851,Z7499,Z2851,Z2851⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4203,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5295 u56 56) u120 120),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2313,Z6967,Z2313,Z2313⟩,⟨Z3231,(R Z7694 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4681 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1750 102),Z5615,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7143,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3475,Z7844,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z5048 u56 56) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1984 7),(R Z5792 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2676,Z7386,Z2676,Z2676⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3873,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,(R Z6563 u28 28),Z2166,Z2166⟩,⟨(R u57 Z2940 57),(R Z7527 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,(R Z4387 u107 107),Z621,Z621⟩,⟨Z1588,Z5515,Z1588,Z1588⟩,⟨(R u62 Z2354 62),Z7004,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z780 u12 12),(R Z4904 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,(R (R Z5640 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u121 Z2548 121),Z7195,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3747,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R Z5071 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2021 71),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2719,(R Z7424 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z4055,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5244 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7591 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z657,(R (R Z4501 u56 56) u120 120),Z657,Z657⟩,⟨(R u94 Z1635 94),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2425,Z7048,Z2425,Z2425⟩,⟨Z3382,(R Z7766 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z811,Z4933,Z811,Z811⟩,⟨Z1824,(R Z5673 u107 107),Z1824,Z1824⟩,⟨(R Z2584 u58 58),(R Z7253 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z879 26),Z5000,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1860 68),(R (R Z5706 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2637,Z7298,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z302 7),Z3795,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R (R Z5129 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2777 62),Z7470,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4139 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u94 Z1475 94),(R Z5278 u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2285,Z6937,Z2285,Z2285⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7646 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4623,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R (R Z5584 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2469,Z7102,Z2469,Z2469⟩,⟨Z3446,Z7810,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z935 27),(R (R Z5033 u56 56) u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u102 Z1951 102),Z5775,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2660,Z7349,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z326 71),Z3840,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,(R (R Z5867 u56 56) u120 120),Z2140,Z2140⟩,⟨Z2865,Z7510,Z2865,Z2865⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4223,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1557,(R (R Z5300 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2320,Z6980,Z2320,Z2320⟩,⟨Z3254,Z7703,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4700 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),(R Z5619 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2509 57),Z7150,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z7852,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z5053,Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R Z5797 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2686,Z7399,Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3877,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1187,Z5227,Z1187,Z1187⟩,⟨(R Z2186 u122 122),Z6885,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z7537,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨Z635,(R (R Z4411 u56 56) u120 120),Z635,Z635⟩,⟨(R Z1600 u91 91),Z5519,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2367 62),Z7016,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,(R Z7750 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z790 76),(R Z4915 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z5646,Z1791,Z1791⟩,⟨Z2561,Z7203,Z2561,Z2561⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,(R (R Z5106 u84 84) u107 107),Z1074,Z1074⟩,⟨Z2035,Z5821,Z2035,Z2035⟩,⟨Z2726,Z7440,Z2726,Z2726⟩⟩,⟨⟨(R u65 Z424 65),Z4081,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5249 u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,Z6901,Z2247,Z2247⟩,⟨(R u57 Z3032 57),(R Z7595 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4556 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1659,(R (R Z5563 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2431,(R Z7058 u28 28),Z2431,Z2431⟩,⟨Z3388,Z7772,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),Z4969,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R Z5678 u107 107),Z1832,Z1832⟩,⟨Z2602,Z7261,Z2602,Z2602⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,Z5016,Z887,Z887⟩,⟨(R u68 Z1864 68),(R Z5756 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2642,Z7309,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z310 7),Z3806,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5149 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R (R Z5851 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2825,Z7483,Z2825,Z2825⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4163 u84 84),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨(R Z2289 u107 107),Z6947,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7651 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4640 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,(R Z5589 u107 107),Z1736,Z1736⟩,⟨(R Z2478 u64 64),Z7124,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3452,Z7823,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5039 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5782,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z2664,(R Z7359 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3859,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1161 71),(R Z5178 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2149,(R (R Z5872 u56 56) u120 120),Z2149,Z2149⟩,⟨(R Z2872 u120 120),Z7517,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4243 u56 56) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1563,Z5306,Z1563,Z1563⟩,⟨Z2336,Z6988,Z2336,Z2336⟩,⟨(R (R Z3258 u125 125) u128 128),Z7728,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z754,(R (R Z4711 u56 56) u120 120),Z754,Z754⟩,⟨Z1765,(R (R Z5629 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z7163,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z5059 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z5802 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2695,Z7406,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z369 71),Z3881,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R (R Z5232 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2194,Z6889,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z7562,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,Z4431,Z647,Z647⟩,⟨(R Z1604 u91 91),(R Z5542 u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2404,Z7024,Z2404,Z2404⟩,⟨Z3339,(R Z7757 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z797 76),(R Z4920 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5651 u56 56) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2567,Z7222,Z2567,Z2567⟩,Z3547⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,⟨Z1079,(R Z5113 u84 84),Z1079,Z1079⟩,⟨(R (R Z2054 u38 38) u56 56),Z5827,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2741,(R Z7446 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u65 Z431 65),(R Z4088 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z5254,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2254,Z6913,Z2254,Z2254⟩,⟨(R u121 Z3046 121),Z7603,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,Z4576,Z679,Z679⟩,⟨(R u1 Z1672 1),(R (R Z5569 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,Z7064,Z2443,Z2443⟩,⟨Z3415,Z7780,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4976 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z5689,Z1845,Z1845⟩,⟨(R (R Z2611 u118 118) u122 122),Z7268,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5021 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z5764,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2646,Z7332,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z316 7),Z3821,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5153 u84 84),Z1129,Z1129⟩,⟨Z2105,Z5856,Z2105,Z2105⟩,⟨Z2842,Z7489,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5291,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2302,Z6957,Z2302,Z2302⟩,⟨(R u62 Z3182 62),(R Z7689 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4660,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1743 102),(R Z5608 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2489,(R Z7134 u28 28),Z2489,Z2489⟩,⟨Z3469,Z7829,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z5043,Z974,Z974⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z5786 u56 56) u120 120),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2669,Z7377,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u58 58),(R Z6411 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2876 u120 120),(R Z7522 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z602,Z4252,Z602,Z602⟩,⟨(R u27 Z1571 27),(R (R Z5311 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6997 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3317,(R Z7738 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z772,(R (R Z4723 u56 56) u120 120),Z772,Z772⟩,⟨Z1771,Z5636,Z1771,Z1771⟩,⟨(R u121 Z2541 121),Z7168,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3515⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3737,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1056,(R Z5067 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7416,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5239,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2204,Z6893,Z2204,Z2204⟩,⟨Z3018,Z7584,Z3018,Z3018⟩⟩,⟨⟨Z652,(R (R Z4460 u56 56) u120 120),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5548 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2413,Z7033,Z2413,Z2413⟩,⟨Z3375,(R Z7762 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z802 76),(R Z4928 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨Z2576,Z7243,Z2576,Z2576⟩,Z3564⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3776,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1088,(R Z5120 u84 84),Z1088,Z1088⟩,⟨(R u102 Z2058 102),(R (R Z5835 u56 56) u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2757,Z7454,Z2757,Z2757⟩⟩,⟨⟨(R u26 Z450 26),Z4099,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u76 Z1439 76),(R Z5268 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2266 u12 12),Z6921,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7623,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u94 Z684 94),Z4587,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1698 65),(R (R Z5574 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,Z7077,Z2451,Z2451⟩,⟨Z3424,Z7791,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),Z4984,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,Z5694,Z1849,Z1849⟩,⟨Z2620,Z7277,Z2620,Z2620⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z873 26),Z4992,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u68 Z1857 68),(R (R Z5702 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2632,Z7294,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z292 102),Z3787,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1098 u30 30),(R Z5125 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2074,Z5841,Z2074,Z2074⟩,⟨(R (R Z2769 u118 118) u125 125),Z7463,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4112 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5273,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2282,Z6928,Z2282,Z2282⟩,⟨Z3117,Z7634,Z3117,Z3117⟩⟩,⟨⟨(R u94 Z695 94),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1706,(R (R Z5581 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2459,Z7093,Z2459,Z2459⟩,⟨Z3441,Z7799,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5028 u107 107),Z917,Z917⟩,⟨(R u102 Z1905 102),(R (R Z5771 u56 56) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2656,Z7340,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R (R Z5863 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2862,Z7500,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z584 76),Z4215,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5296,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2316,Z6969,Z2316,Z2316⟩,⟨(R Z3232 u64 64),(R Z7695 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4683 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1751 102),Z5616,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7145,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3488,Z7845,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z5050,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u7 Z1986 7),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2680,Z7388,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R Z5192 u84 84),Z1177,Z1177⟩,⟨Z2177,(R Z6567 u28 28),Z2177,Z2177⟩,⟨(R u57 Z2942 57),(R Z7528 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z625,Z4391,Z625,Z625⟩,⟨Z1589,Z5516,Z1589,Z1589⟩,⟨(R u62 Z2358 62),Z7005,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3322,(R Z7744 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z783 u12 12),(R Z4911 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1788,Z5641,Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z7197,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R Z5072 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2022 71),(R Z5816 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2720,(R Z7434 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R u65 Z418 65),Z4067,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5245,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6898,Z2243,Z2243⟩,⟨(R u57 Z3029 57),(R Z7592 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z659,(R (R Z4503 u56 56) u120 120),Z659,Z659⟩,⟨Z1637,(R Z5557 u107 107),Z1637,Z1637⟩,⟨Z2426,Z7049,Z2426,Z2426⟩,⟨Z3384,(R Z7768 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4934 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,(R Z5674 u107 107),Z1826,Z1826⟩,⟨(R Z2585 u58 58),(R Z7255 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z881 26),(R Z5012 u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1861,(R Z5753 u107 107),Z1861,Z1861⟩,⟨Z2638,Z7301,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z303 7),Z3799,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u94 Z1107 94),(R Z5133 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2781 62),Z7472,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z493,(R Z4151 u84 84),Z493,Z493⟩,⟨(R u94 Z1476 94),(R Z5279 u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u76 Z2286 76),Z6939,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3121 u122 122),(R Z7647 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4624,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1733 u38 38),(R (R Z5585 u56 56) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2472,Z7103,Z2472,Z2472⟩,⟨Z3447,Z7812,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3689,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z940,Z5034,Z940,Z940⟩,⟨(R u102 Z1954 102),(R (R Z5776 u56 56) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2661,(R Z7353 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z330 71),Z3841,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5172 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,(R (R Z5869 u56 56) u120 120),Z2141,Z2141⟩,⟨Z2866,(R Z7512 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z588 76),Z4236,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u27 Z1558 27),Z5301,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2321,(R Z6982 u28 28),Z2321,Z2321⟩,⟨Z3255,Z7708,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z748 71),Z4704,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1757 102),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2512 57),Z7153,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R (R Z5054 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5798 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2687 u56 56),Z7400,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3878,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1193,Z5228,Z1193,Z1193⟩,⟨(R (R Z2187 u110 110) u122 122),Z6886,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z7548,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,(R (R Z4412 u56 56) u120 120),Z641,Z641⟩,⟨(R Z1601 u91 91),Z5527,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2370 u38 38),Z7017,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3327,(R Z7752 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z791 76),(R Z4916 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1797,(R (R Z5647 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2563,Z7204,Z2563,Z2563⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,(R Z5109 u84 84),Z1075,Z1075⟩,⟨Z2048,Z5824,Z2048,Z2048⟩,⟨Z2731,Z7442,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z427 65),Z4083,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5250,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2248,Z6910,Z2248,Z2248⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7596 u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4559,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),Z5565,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z7059,Z2435,Z2435⟩,⟨Z3390,Z7777,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4972,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,Z5681,Z1835,Z1835⟩,⟨(R (R Z2607 u118 118) u122 122),Z7262,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z5017,Z897,Z897⟩,⟨Z1865,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1865,Z1865⟩,⟨Z2643,Z7314,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z312 7),Z3810,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u94 Z1116 94),(R Z5150 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2099 57),Z5852,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2836,Z7484,Z2836,Z2836⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4167 u84 84),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1487,Z5287,Z1487,Z1487⟩,⟨Z2295,Z6948,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7678,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4647,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1737 u38 38),Z5591,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2480 u64 64),Z7126,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3454,Z7825,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5040,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5783 u56 56) u120 120),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2665,(R Z7360 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u71 Z1163 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6359,Z2151,Z2151⟩,⟨(R Z2873 u120 120),Z7518,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z4244 u56 56) u120 120),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u27 Z1564 27),(R (R Z5307 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2339,Z6990,Z2339,Z2339⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7734 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4712 u56 56) u120 120),Z758,Z758⟩,⟨Z1766,Z5632,Z1766,Z1766⟩,⟨(R u57 Z2525 57),Z7164,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z5060 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5803 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2700,Z7407,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z370 71),Z3882,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1206 u56 56),Z5234,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2196,Z6890,Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z7563,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,Z4439,Z649,Z649⟩,⟨(R Z1605 u91 91),Z5544,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2406,Z7027,Z2406,Z2406⟩,⟨Z3341,(R Z7759 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z799,Z4923,Z799,Z799⟩,⟨(R (R Z1816 u67 67) u107 107),Z5652,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2570,(R Z7228 u28 28),Z2570,Z2570⟩,Z3550⟩⟩,⟨⟨⟨Z268,Z3763,Z268,Z268⟩,⟨Z1082,(R Z5114 u84 84),Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R (R Z5829 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2743,(R Z7448 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z436,Z4091,Z436,Z436⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R Z5255 u56 56) u120 120),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2256,Z6918,Z2256,Z2256⟩,⟨(R u121 Z3055 121),Z7604,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z680,(R (R Z4577 u56 56) u120 120),Z680,Z680⟩,⟨(R u1 Z1674 1),Z5570,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2448 u107 107),Z7070,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3417,Z7781,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z851 65),Z4978,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R (R Z5690 u56 56) u120 120),Z1846,Z1846⟩,⟨(R (R Z2612 u118 118) u122 122),Z7273,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z5022 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1899 102),(R (R Z5765 u56 56) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2647,(R Z7333 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R Z5857 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2843,Z7490,Z2843,Z2843⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4184 u84 84),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5292,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2304,(R Z6961 u28 28),Z2304,Z2304⟩,⟨(R u62 Z3191 62),(R Z7690 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4663 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1744 102),Z5610,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2498,(R Z7135 u28 28),Z2498,Z2498⟩,⟨Z3470,Z7830,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z977,(R (R Z5044 u56 56) u120 120),Z977,Z977⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z5787 u56 56) u120 120),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z2670,Z7379,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z342 7),Z3864,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u58 58),Z6519,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2877,(R Z7523 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z603,Z4371,Z603,Z603⟩,⟨(R u27 Z1572 27),Z5509,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6999 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3318,(R Z7739 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z774,(R (R Z4724 u56 56) u120 120),Z774,Z774⟩,⟨Z1773,Z5637,Z1773,Z1773⟩,⟨(R u121 Z2542 121),Z7172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3517⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3739,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1058,(R Z5068 u84 84),Z1058,Z1058⟩,⟨(R u71 Z2016 71),(R Z5810 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7418,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3886,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5240,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2207,Z6894,Z2207,Z2207⟩,⟨(R u57 Z3019 57),(R Z7588 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z653,Z4464,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5550,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2420,Z7036,Z2420,Z2420⟩,⟨Z3376,(R Z7763 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z803 76),Z4929,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1820,Z5667,Z1820,Z1820⟩,⟨Z2579,Z7244,Z2579,Z2579⟩,Z3566⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3778,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1089,(R Z5121 u84 84),Z1089,Z1089⟩,⟨Z2061,(R (R Z5836 u56 56) u120 120),Z2061,Z2061⟩,⟨Z2758,Z7456,Z2758,Z2758⟩⟩,⟨⟨(R u26 Z459 26),Z4100,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5269,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2268 u12 12),(R Z6922 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7630,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u94 Z686 94),(R Z4592 u107 107),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1700 65),Z5575,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u107 107),Z7078,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3425,Z7792,Z3425,Z3425⟩⟩,⟨⟨Z859,Z4985,Z859,Z859⟩,⟨(R u68 Z1851 68),(R (R Z5695 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,Z7283,Z2623,Z2623⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35837 ok35837)
