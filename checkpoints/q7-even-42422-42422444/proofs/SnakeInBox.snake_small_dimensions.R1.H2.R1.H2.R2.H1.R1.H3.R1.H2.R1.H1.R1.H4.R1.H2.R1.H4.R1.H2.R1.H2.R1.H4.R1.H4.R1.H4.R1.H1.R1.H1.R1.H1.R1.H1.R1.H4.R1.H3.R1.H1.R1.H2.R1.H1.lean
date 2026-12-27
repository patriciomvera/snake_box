import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s35073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 85769960357916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161600707) (lf 12483231802) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 7305586274501646270484) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 900799099506311300) (lf 837755301926486044) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1017911383462019235) (lf 119857237147676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 113813212455107) (lf 13691191372) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040927409) (lf 7674755344256643710998) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805715085) (lf 116553870213131) (lf 10805715085) (lf 10805715085)) (node (lf 11068532857727317475340) (lf 8486322023603420708908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432137) (lf 1044912088490803208) (lf 14027432137) (lf 14027432137)) (node (lf 3326217) (lf 118759605174308) (lf 3326217) (lf 3326217))) (node (node (lf 819738705199775878) (lf 8043483061248158040088) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091751) (lf 918834385313693750) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869909) (lf 118756383162376) (lf 6241869909) (lf 6241869909)) (node (lf 3375413) (lf 999903583229689918) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 2080595991) (lf 7527091322972686172188) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 119852807929920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 7305703368091958116372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136196747268) (lf 116557292929064) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125355869642914) (lf 94566053412904) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 14228062292) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 909811792090578970) (lf 811091) (lf 811091))) (node (node (lf 5570224147) (lf 112155958018059) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 94566053576748) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 127555698212902) (lf 3277077) (lf 3277077))) (node (node (lf 119307817394327) (lf 8633850929201975492632) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651826838) (lf 12214517814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177917086) (lf 1071984263790706696) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326271) (lf 999910180299456586) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 918820090991345692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035937878814244998) (lf 8043735289215570313288) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930565173323) (lf 7674755343157132083220) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 647179) (lf 981879282806915083) (lf 647179) (lf 647179)) (node (lf 88859811120685952352403462) (lf 5771886632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1053962167626055770) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 828759099197227040) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329093) (lf 14228217940) (lf 1946329093) (lf 1946329093)) (node (lf 11215841098488869093392) (lf 94566053756972) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641470487) (lf 1044923083607244808) (lf 52232641470487) (lf 52232641470487)) (node (lf 3490077) (lf 104465953177642) (lf 3490077) (lf 3490077))) (node (node (lf 7969822190145161576596) (lf 1026904284635594776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12752216218) (lf 12482773050) (lf 12752216218) (lf 12752216218)) (node (lf 6913024067) (lf 1044916486805815308) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 118761215098948) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 102263641554955) (lf 1122439) (lf 1122439)) (node (lf 88521290514584) (lf 8412634117704157593628) (lf 88521290514584) (lf 88521290514584)) (node (lf 128107668971721) (lf 8412670172889455689804) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076833871) (lf 127553415495702) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433759) (lf 1026920777309929483) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 1053962166686400552) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 891789700288266252) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 7674737335355692335136) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 7453277314084833198088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 101166881472560) (lf 3457321) (lf 3457321))) (node (node (lf 120409073901723) (lf 8634058094784834912280) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844192414) (lf 8634031091878768312378) (lf 105015844192414) (lf 105015844192414)) (node (lf 59930162274341) (lf 118756651384844) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342673) (lf 999917878088810570) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 86322065875085) (lf 774704902110019612) (lf 86322065875085) (lf 86322065875085)) (node (lf 1017928978064261315) (lf 954875276826345536) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608643271) (lf 7674539170375017906196) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 106507) (lf 954848888546885643) (lf 106507) (lf 106507)) (node (lf 6778298403) (lf 8634112140179386712092) (lf 6778298403) (lf 6778298403)) (node (lf 129206375243971) (lf 14227783764) (lf 129206375243971) (lf 129206375243971)) (node (lf 1908945) (lf 127557845565462) (lf 1908945) (lf 1908945))) (node (node (lf 11879456905) (lf 1105984) (lf 11879456905) (lf 11879456905)) (node (lf 96768634421388) (lf 7527109346167288709164) (lf 96768634421388) (lf 96768634421388)) (node (lf 941365585509941392) (lf 5903624711100845686792) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260685) (lf 972891879727824932) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669479) (lf 8633995060882726027318) (lf 135802102669479) (lf 135802102669479)) (node (lf 761933) (lf 972886380290555912) (lf 761933) (lf 761933)) (node (lf 3506485) (lf 114361557975108) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 6375596055) (lf 8412535038512355262492) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 1026940568519524416) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 118759605043220) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112710479126669) (lf 119852807553035) (lf 112710479126669) (lf 112710479126669)) (node (lf 125355869642884) (lf 918834384642424872) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162629) (lf 1053967664244621398) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023651) (lf 891797393312874522) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1026932874555457612) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 7822338316140471222316) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 1044917586049024008) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 936839987327434790) (lf 3277079) (lf 3277079))) (node (node (lf 88520954912905) (lf 7527091320773662916632) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416630936) (lf 119858981978166) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 6051198665889813790732) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 122060287705182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 35736342732825) (lf 1026906483658850332) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 116561655005256) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 1044957169273520148) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81605370723245044590002182) (lf 1053936880133685292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 819750800901554310) (lf 524328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 1053967665184194660) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 101165807730720) (lf 25233924214) (lf 25233924214))) (node (node (lf 86321931657363) (lf 704523) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409680) (lf 981879284820557868) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672326) (lf 828753600028393480) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244321) (lf 15570763818) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 7527172385566955733016) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8633977048683239768122) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 7674521151578461880332) (lf 15772459235) (lf 15772459235)) (node (lf 3490121) (lf 15571025988) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 702645113813434392) (lf 1122313) (lf 1122313)) (node (lf 1335331) (lf 8043735265026314502172) (lf 1335331) (lf 1335331)) (node (lf 1044953874766045382) (lf 1026932871938097228) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1648378493358686254) (lf 118759605059606) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187857) (lf 918836587893719098) (lf 1187857) (lf 1187857)) (node (lf 90068884532267569981440010) (lf 15301640232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 999880489391865876) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 972891879459389472) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 983047) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328146415636) (lf 900819985864589366) (lf 169328146415636) (lf 169328146415636)) (node (lf 104576584825608357357895706) (lf 855785093397463048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244331) (lf 127555698294832) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539944263818) (lf 125354526933016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 1053944574500323386) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134568224772871192612) (lf 101164465553420) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424597) (lf 127557846040656) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 87971467575436) (lf 8043555121041219354652) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042021443) (lf 112158239719488) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 7305631310497920057364) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155211) (lf 1035913685262712860) (lf 1155211) (lf 1155211)) (node (lf 6778331173) (lf 10469965852) (lf 6778331173) (lf 6778331173)) (node (lf 8043708269824413548682) (lf 119860995244116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857454665904) (lf 7305631313796454940698) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14027202705) (lf 109960223178824) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 666607516205088776) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 972874287675736102) (lf 3211535) (lf 3211535))) (node (node (lf 1261025489527685128) (lf 1026904284635398168) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 100617327796375) (lf 8043735279319965663286) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1044946173351772168) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 130854232637508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 12819112095) (lf 100066027552796) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 125352379449408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 909808493555908628) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552835717) (lf 1105960) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628003282983) (lf 102258876825640) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939107644646129676) (lf 128650914381910) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 828752502127362080) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 13691347020) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 8633995055385167888428) (lf 16040583343) (lf 16040583343)) (node (lf 1531274456545656852) (lf 972862191034384392) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3490073) (lf 972886382303821862) (lf 3490073) (lf 3490073))) (node (node (lf 119307280490633) (lf 7527109335172172431384) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 1053942376416755766) (lf 1531963) (lf 1531963)) (node (lf 193520355475488) (lf 828743704692031500) (lf 193520355475488) (lf 193520355475488)) (node (lf 3457347) (lf 130857454469230) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 2214797329) (lf 10469507100) (lf 2214797329) (lf 2214797329)) (node (lf 1477224663142154308) (lf 981894677983346760) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15772434634) (lf 7305631311597431685142) (lf 15772434634) (lf 15772434634))) (node (node (lf 1433745) (lf 837769590141796359) (lf 1433745) (lf 1433745)) (node (lf 8486322024707295297670) (lf 112155958018088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 15436021862) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 118759605141536) (lf 1007723) (lf 1007723))) (node (node (lf 117108525703317) (lf 14630838362) (lf 117108525703317) (lf 117108525703317)) (node (lf 417827) (lf 125355869110316) (lf 417827) (lf 417827)) (node (lf 14564360392) (lf 972868788104249352) (lf 14564360392) (lf 14564360392)) (node (lf 3309861) (lf 118760543928362) (lf 3309861) (lf 3309861))) (node (node (lf 85232590831888008332066826) (lf 112160387203096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 918836584336949306) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 7674539165976971395084) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 972891882009526342) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926082057) (lf 1035911486239457304) (lf 40134926082057) (lf 40134926082057)) (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8634058123372137234508) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 8191210135125922136086) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 981886982677020730) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 983080) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 14497022075) (lf 5436465225) (lf 5436465225)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 702645107438092312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 981884780365217846) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 118759604944904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 7674737344151785357360) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 774704900767809564) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 981886981401952314) (lf 175926222913568) (lf 175926222913568)) (node (lf 127558718603428) (lf 118759604977676) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359063) (lf 130857454731374) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715013) (lf 1026937269984591936) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143526599) (lf 828752501322055700) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 10470088732) (lf 42334217805837) (lf 42334217805837)) (node (lf 88255274378863047984037892) (lf 900814488306286632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 1035944470581657684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 747682203357724698) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 13422362631) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 94563771875372) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 8191020976244990836744) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462613) (lf 774702703086764056) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 954863184614424630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054863) (lf 999917873659625480) (lf 6376054863) (lf 6376054863)) (node (lf 3162431) (lf 999907981276201030) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 14966579355) (lf 8412553052910864777244) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 983104) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108541542600) (lf 7674737328758622568468) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046280383705464964) (lf 94567060209708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540203047) (lf 102262634922024) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362968260748) (lf 1026940569861783642) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147495) (lf 8191102054232423186464) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946329107) (lf 1035944471588290644) (lf 1946329107) (lf 1946329107)) (node (lf 35737416622121) (lf 8634031084182186917932) (lf 35737416622121) (lf 35737416622121)) (node (lf 118761551708308) (lf 7453205256490795139080) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277083) (lf 127557845696550) (lf 3277083) (lf 3277083))) (node (node (lf 119309428072601) (lf 837753101628162072) (lf 119309428072601) (lf 119309428072601)) (node (lf 11585104749883086422042) (lf 918836583665762362) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 1044957172092092478) (lf 3342661) (lf 3342661)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 88521357631641) (lf 109961632350236) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912455614601) (lf 125357748158536) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 1044923084546768918) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695883) (lf 918834384642424839) (lf 1695883) (lf 1695883)) (node (lf 26940786647049) (lf 1053958868151468072) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 936823497538797576) (lf 14027448519) (lf 14027448519)) (node (lf 1007709) (lf 8191210140623480274976) (lf 1007709) (lf 1007709))) (node (node (lf 7822122132367603810436) (lf 15301927012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 11543707692) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 909801896485928968) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 122060286967850) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 954846691940007960) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309487) (lf 8633995063081749282874) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 127557845958726) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869319544422404) (lf 774704900767711243) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12013838499) (lf 10469687324) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 125358016593996) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994799) (lf 118757322686486) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288604689) (lf 12483354682) (lf 3288604689) (lf 3288604689)) (node (lf 59926672416781) (lf 7527091331768779194412) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396576851988690042896) (lf 5903588682303826657288) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 828759099465662500) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 702645109048705048) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512780695877238806) (lf 8633977046484216512566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489179290) (lf 972881982243979272) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244337) (lf 999917876343980080) (lf 3244337) (lf 3244337))) (node (node (lf 51129505521685) (lf 918820090991149084) (lf 51129505521685) (lf 51129505521685)) (node (lf 5570601027) (lf 125356808634426) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 1044943974596919308) (lf 56631493189671) (lf 56631493189671)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 10478164982626875768844) (lf 10469310492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235342531) (lf 918844280247222336) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 972859992816402452) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 900803497552822404) (lf 900805696441352220) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1351717) (lf 8634103132980131954716) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1026937269984608340) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958097) (lf 1044946174291296278) (lf 1958097) (lf 1958097))) (node (node (lf 11879456909) (lf 125353386082368) (lf 11879456909) (lf 11879456909)) (node (lf 11068532859376786243596) (lf 8633895976193365557292) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724066449) (lf 8781280757807751200776) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 127555698196516) (lf 3178765) (lf 3178765))) (node (node (lf 819742003801809030) (lf 8412417942723020161048) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015777091735) (lf 8043699250522946633782) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869901) (lf 999873890375729160) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 127556101013566) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943859833552900) (lf 125351037157440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805189808295) (lf 101165002424340) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95117487743109) (lf 116553870016523) (lf 95117487743109) (lf 95117487743109)) (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 1053962166686400598) (lf 59928551710789) (lf 59928551710789)) (node (lf 811059) (lf 972874286870429722) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 981896874993221643) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 11543248940) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 675614715459846152) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162391) (lf 1071957877524906022) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 8412697182392592056374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062686) (lf 5534689831825006821388) (lf 14967062686) (lf 14967062686)) (node (lf 3350935) (lf 127556906319946) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 1318945) (lf 954848888547180572) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 8486457146985404858440) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 972891878654083092) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 1026915282369413164) (lf 385055) (lf 385055)) (node (lf 100617059360931) (lf 125351036977192) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465227) (lf 128657491050586) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 792721499911225376) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704491029) (lf 8053768199) (lf 5704491029) (lf 5704491029)) (node (lf 11215908654132681310224) (lf 11543429164) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 47834326425623) (lf 6493992579054663139336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522845) (lf 12348588074) (lf 3522845) (lf 3522845))) (node (node (lf 7969822186296669536392) (lf 1053925882802470936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550815898) (lf 7527172404258653405242) (lf 12550815898) (lf 12550815898)) (node (lf 6913024035) (lf 8781316788803793485836) (lf 6913024035) (lf 6913024035)) (node (lf 3293511) (lf 999913472794427460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 9060401163) (lf 1237127) (lf 1237127)) (node (lf 88521290514576) (lf 8633995046589074866204) (lf 88521290514576) (lf 88521290514576)) (node (lf 119311039013001) (lf 8634031101774372962380) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076833839) (lf 855785094336987158) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695903) (lf 100064887242806) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 119854821228584) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 118756652048396) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 972886381901168672) (lf 3195139) (lf 3195139))) (node (node (lf 30238247673875) (lf 15435874315) (lf 30238247673875) (lf 30238247673875)) (node (lf 3422855189) (lf 8412553067204515938358) (lf 3422855189) (lf 3422855189)) (node (lf 50033349713947) (lf 7674638242969750470664) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522857) (lf 891813893100847152) (lf 3522857) (lf 3522857))) (node (node (lf 120409073868947) (lf 981868289704280088) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844126878) (lf 116560715481146) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603340847750594628) (lf 127552744407052) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3277139) (lf 127557845991498) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 88521223348365) (lf 7379472334386467536924) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734143692867) (lf 112155958018112) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643239) (lf 720657307058569236) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 221195) (lf 981870486713761803) (lf 221195) (lf 221195)) (node (lf 3020234789) (lf 126454307012636) (lf 3020234789) (lf 3020234789)) (node (lf 129207314784459) (lf 8412697198885266473044) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908913) (lf 1071975468637208598) (lf 1908913) (lf 1908913))) (node (node (lf 14026940553) (lf 524299) (lf 14026940553) (lf 14026940553)) (node (lf 11812577420) (lf 7822257251347178405932) (lf 11812577420) (lf 11812577420)) (node (lf 1728595) (lf 6124985639985762959368) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 1044957170347261988) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 819738698689347608) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 918834387595395126) (lf 135802102669463) (lf 135802102669463)) (node (lf 761885) (lf 8191246156226359771144) (lf 761885) (lf 761885)) (node (lf 3522869) (lf 14497022020) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 6375858207) (lf 8486322014807327686684) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 14630469696) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 999900282278887444) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552868493) (lf 128652189450280) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368103) (lf 954863182198259752) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 125352379449430) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 7674737332057157451802) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1053954472319729740) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 918828887755554860) (lf 16040468655) (lf 16040468655)) (node (lf 1531274456545771588) (lf 5903651732698609958920) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3293463) (lf 118758396428326) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349909) (lf 819738700836945944) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416630936) (lf 8634103147273783115830) (lf 12416630936) (lf 12416630936)) (node (lf 6376005665) (lf 6124985642184786214924) (lf 6376005665) (lf 6376005665)) (node (lf 3506497) (lf 15571026104) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 2214830105) (lf 1035913683047809052) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 1053952271081717832) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139978) (lf 8781650059574266019860) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187979) (lf 11543085063) (lf 1187979) (lf 1187979)) (node (lf 1035923583015338118) (lf 109959216431144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 128658162139236) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 891813892027105312) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108257235091) (lf 1026940568519524363) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 119858310889516) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 747672309497905160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277089) (lf 14496071722) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 109961363914776) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 900822188109135930) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 693631311247785996) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 130856380121156) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666164741) (lf 819738704393715736) (lf 22541666164741) (lf 22541666164741)) (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 972891882211819656) (lf 1053954470104973388) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503516619794991923246) (lf 999900282413105174) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 954865381221548043) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 101165137092630) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 999917875270238240) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 1106040) (lf 47832447000599) (lf 47832447000599)) (node (lf 20669825044) (lf 918834384642506806) (lf 20669825044) (lf 20669825044)) (node (lf 104576584816600607743361050) (lf 101164197117960) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260715) (lf 936845484885573680) (lf 3260715) (lf 3260715))) (node (node (lf 8043618171440365453450) (lf 126454038577176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 102262635151418) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603340847750348836) (lf 891813890684928012) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3473749) (lf 1071975472529522768) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 86321998758028) (lf 8412490002516081475612) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412161093) (lf 13690830912) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 7674566191972782178324) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1269899) (lf 1053928081825431563) (lf 1269899) (lf 1269899)) (node (lf 3020201989) (lf 819749693805658152) (lf 3020201989) (lf 3020201989)) (node (lf 8634004080183119200394) (lf 8634103163766457532500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007735) (lf 7674566195271317061658) (lf 1007735) (lf 1007735))) (node (node (lf 7674638256168252833928) (lf 981894678989979720) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 900814488306450476) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 7305577260705321746440) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 855785095410728998) (lf 3244303) (lf 3244303))) (node (node (lf 1261025489527668744) (lf 10200875032) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015642742935) (lf 8412670160794827784246) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 972891877848776712) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 909835988728627270) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966595743) (lf 7379535384781250838556) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 15301640256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 936830091722784788) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552966797) (lf 819749693805658123) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 954865381221548072) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114897932) (lf 15704342614) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1728691) (lf 828753601639006240) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 981901273039798283) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410598) (lf 918828890037256236) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119311307530389) (lf 828750301493461000) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162395) (lf 1044943976341749798) (lf 3162395) (lf 3162395))) (node (node (lf 119309428007061) (lf 8412553050711841521688) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576050203) (lf 128655075131446) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520355377184) (lf 7010429357724455305228) (lf 193520355377184) (lf 193520355377184)) (node (lf 3178821) (lf 972891881472655422) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 4362346521) (lf 7527172387765978988572) (lf 4362346521) (lf 4362346521)) (node (lf 1477220814650114056) (lf 119860189937736) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7315742821) (lf 7674566193072293806102) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 837769590141796363) (lf 1695889) (lf 1695889)) (node (lf 26940786663461) (lf 981896874993221672) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 15704457322) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 999900283084193824) (lf 1007707) (lf 1007707))) (node (node (lf 117108257235077) (lf 14630871130) (lf 117108257235077) (lf 117108257235077)) (node (lf 417811) (lf 126455380754476) (lf 417811) (lf 417811)) (node (lf 14564360344) (lf 1044926382142177288) (lf 14564360344) (lf 14564360344)) (node (lf 3162407) (lf 127556636950570) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 954846689658306584) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 8043699252721969889338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 828750301761896460) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 8191291226307494019142) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 83571944390680) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3422871587) (lf 1026906483659030556) (lf 3422871587) (lf 3422871587)) (node (lf 50033081294923) (lf 119860458373196) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 891795194289618966) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 1026922976333217803) (lf 2214731785) (lf 2214731785)) (node (lf 59926403964965) (lf 6863008545114027376684) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448841) (lf 14496522308) (lf 5436448841) (lf 5436448841)) (node (lf 3514795) (lf 972868789983297572) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279848181766) (lf 6346382606463792283672) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633159703) (lf 1026920777310011446) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 999900281473581064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 972886382974910512) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 819740897712603164) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 119859250413626) (lf 1597507) (lf 1597507)) (node (lf 15369781412) (lf 999900281742016524) (lf 15369781412) (lf 15369781412)) (node (lf 3408215) (lf 1071984269562069086) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 2214846487) (lf 6863008536317934354460) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 1035944469373550656) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 828753600833699860) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565667) (lf 981879282806915112) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 126458065109076) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 828753601236353050) (lf 1007715) (lf 1007715))) (node (node (lf 5570207763) (lf 13422878792) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 1026915279751872556) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1044916486537379848) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 936849888703545382) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507029) (lf 7822194189957278826520) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054815) (lf 127557845450760) (lf 6376054815) (lf 6376054815)) (node (lf 3211583) (lf 127556637884486) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 12819095703) (lf 8633913981795782049820) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 7822338331533634011208) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 972886381095862292) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 918828887084204043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 88858040197222780681601030) (lf 12482723880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968260748) (lf 125358956118106) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147479) (lf 101165807517728) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704425491) (lf 1053958868151468043) (lf 5704425491) (lf 5704425491)) (node (lf 35737416605737) (lf 116559775957036) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295908500) (lf 7674566185375712411656) (lf 14295908500) (lf 14295908500)) (node (lf 3293467) (lf 1044957170481479718) (lf 3293467) (lf 3293467))) (node (node (lf 119309428007049) (lf 102264782405656) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276699) (lf 954865381221597242) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 7674512144379207122956) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 118760543928388) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 83571943604235) (lf 188423) (lf 188423)) (node (lf 88521223381137) (lf 7822338307344378200092) (lf 88521223381137) (lf 88521223381137)) (node (lf 128107668906183) (lf 126457259802696) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693613) (lf 828752501456273430) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302663) (lf 918834384642424843) (lf 1302663) (lf 1302663)) (node (lf 1333091880732508196) (lf 116556286296104) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966989007) (lf 666609718919331852) (lf 14966989007) (lf 14966989007)) (node (lf 893021) (lf 891800691847757856) (lf 893021) (lf 893021))) (node (node (lf 954848893111279762) (lf 15301640203) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12282388643) (lf 837769590544482358) (lf 12282388643) (lf 12282388643)) (node (lf 51133398278219) (lf 936823494652805128) (lf 51133398278219) (lf 51133398278219)) (node (lf 3309863) (lf 15571025962) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 116558433779736) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 918836586618650682) (lf 105015911309471) (lf 105015911309471)) (node (lf 59930162520133) (lf 972867688861040652) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178833) (lf 1071975471858434118) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869320014209030) (lf 819740903148535836) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15235063971) (lf 8412697168098940895260) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 126457528238156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 127553415708694) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436088337) (lf 12482723851) (lf 5436088337) (lf 5436088337)) (node (lf 59926403915789) (lf 7822239236948668891180) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858317001) (lf 630578719186059272) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227913) (lf 7305703376888051138596) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 7379400274593406222360) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 900819989085880374) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410617757850) (lf 8191210127429340741640) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260721) (lf 127557845778480) (lf 3260721) (lf 3260721))) (node (node (lf 51129505521677) (lf 981870486713860124) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033746499) (lf 126456320278586) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 999917873928060940) (lf 65428391780423) (lf 65428391780423)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 88521223397525) (lf 6715389547731715719196) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 954873077803057216) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 693635711039127572) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 900803498022609030) (lf 918820090991050763) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2751766563) (lf 1026906485001322524) (lf 2751766563) (lf 2751766563)) (node (lf 129206509478091) (lf 1053958868151484500) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958065) (lf 972891878788300822) (lf 1958065) (lf 1958065))) (node (node (lf 14026940557) (lf 128652189450304) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 819749698234925100) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 5534689829625983565832) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 8633778871607937433624) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505339063) (lf 8412634131997808754742) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869853) (lf 127552476184584) (lf 6241869853) (lf 6241869853)) (node (lf 3424565) (lf 108863999754308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 6375596059) (lf 819740899860201500) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8053768256) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 891813891221798932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112709673787525) (lf 9060401192) (lf 112709673787525) (lf 112709673787525)) (node (lf 125355399856260) (lf 837769590141796392) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 119854821228630) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 118759605092378) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 981896878281670732) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 8633977040986658373676) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 7674521149379438624776) (lf 1744981) (lf 1744981)) (node (lf 3211543) (lf 8191210143922015158310) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507017) (lf 6863008534118911098904) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416630936) (lf 8634058111277509328950) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 5682263784414951669772) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375425) (lf 118761215950928) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 2214846493) (lf 85767678853148) (lf 2214846493) (lf 2214846493)) (node (lf 1035941177349128326) (lf 8634031099575349706824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 8781587009179482718228) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647199) (lf 1053936877918584839) (lf 647199) (lf 647199)) (node (lf 127005875298467) (lf 128649974513704) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 14630715482) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 7305703374689027883040) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704425477) (lf 704519) (lf 5704425477) (lf 5704425477)) (node (lf 11879702701) (lf 8412697176895033917484) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 828752500516749320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 108863999754282) (lf 3178785) (lf 3178785))) (node (node (lf 7969822190145161576584) (lf 83570937298968) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454618) (lf 8043681238323460374586) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181459523) (lf 675616914483101708) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 127557308121156) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 126452897726475) (lf 1368199) (lf 1368199)) (node (lf 88521290481808) (lf 918820093944234012) (lf 88521290481808) (lf 88521290481808)) (node (lf 128107132035209) (lf 954875279242330188) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503516619794991923246) (lf 101165136642070) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 14630469672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 720657312494387220) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 8191246169420499304480) (lf 3227907) (lf 3227907))) (node (node (lf 47830433718291) (lf 15704342539) (lf 47830433718291) (lf 47830433718291)) (node (lf 20669939748) (lf 837769594302578742) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357961290) (lf 972874285662470152) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162411) (lf 118759605272624) (lf 3162411) (lf 3162411))) (node (node (lf 6862900449933387776138) (lf 119856968712216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015575691422) (lf 981886979388653626) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603340847750594596) (lf 7305703363693911605260) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3375445) (lf 1044957172897398858) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 720662262378037388) (lf 7527046286976412385308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530236715075) (lf 981896874993221696) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726957799) (lf 828750302298767380) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 352267) (lf 1026906486007955484) (lf 352267) (lf 352267)) (node (lf 55528357437477) (lf 1053928082765594652) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 8634058127770183745620) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638077617) (lf 720660605593452570) (lf 15638077617) (lf 15638077617))) (node (node (lf 11879587985) (lf 918844284475113544) (lf 11879587985) (lf 11879587985)) (node (lf 11611177100) (lf 8412553061706957799468) (lf 11611177100) (lf 11611177100)) (node (lf 5839167571) (lf 6493920521460625080328) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 101166210170918) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768329) (lf 837753097467265048) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 112162400469046) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820749) (lf 1044943974328483848) (lf 6241820749) (lf 6241820749)) (node (lf 3359031) (lf 122058139484228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 10805829787) (lf 8633895967397272535068) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 1035953265466703936) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266164902) (lf 127555698065428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 9060679720) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239321546787) (lf 1026920777309929512) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928820162573) (lf 15301640278) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023603) (lf 999917874867585050) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 13690830855) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8043699245025388494892) (lf 12819226791) (lf 12819226791)) (node (lf 1531274456545771540) (lf 693629112224530440) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3326231) (lf 127554489450534) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394325) (lf 8412535036313332006936) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416630936) (lf 125356540198966) (lf 12416630936) (lf 12416630936)) (node (lf 6241787937) (lf 666609713483513868) (lf 6241787937) (lf 6241787937)) (node (lf 3522881) (lf 127558248497246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 2214830097) (lf 1053928081825726492) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 13422477384) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973834978) (lf 693636808805924886) (lf 15973834978) (lf 15973834978))) (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 15301804132) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 909828290536620064) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108525670547) (lf 1053962166686400523) (lf 117108525670547) (lf 117108525670547)) (node (lf 450611) (lf 8634103141776224976940) (lf 450611) (lf 450611)) (node (lf 12618104419007622332438) (lf 7453232278088559411208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178789) (lf 909835981346619434) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 7822338305145354944536) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 109963645616186) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789603) (lf 693631312992616460) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 1044946177512521798) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 954846692946640920) (lf 22541666230281) (lf 22541666230281)) (node (lf 2885984291) (lf 8634031075386093895708) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747592) (lf 13690912844) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943847) (lf 127555698081814) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731789) (lf 102260353220615) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 128650914381864) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 101166210834470) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 127557845647392) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 983051) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 954863182198341686) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 891813890416492552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 118759067516976) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539877081226) (lf 128653061865496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 12482953274) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 909828289194442764) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490133) (lf 127558248759390) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87971467526284) (lf 8633850931400998748188) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505183301) (lf 116554004594752) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 972865490374623252) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1663115) (lf 85770967646236) (lf 1663115) (lf 1663115)) (node (lf 6778363941) (lf 837764092583575592) (lf 6778363941) (lf 6778363941)) (node (lf 8634058124478226456714) (lf 1026937271326900308) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974947) (lf 972865490777276442) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1053952273028038728) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 918828887084367916) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 7674512142180183867400) (lf 5839151123) (lf 5839151123)) (node (lf 3260687) (lf 101166210383910) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929301) (lf 6715389545532692463640) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322647) (lf 8486457137089800208438) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087639) (lf 8191291192222633558024) (lf 6376087639) (lf 6376087639)) (node (lf 3391803) (lf 936857586492899398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 10671579287) (lf 7527109337371195686940) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 15435874368) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 127553281490964) (lf 15638257865) (lf 15638257865))) (node (node (lf 6346382602072256233604) (lf 837764092583575563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239724199971) (lf 1026922976333217832) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082829) (lf 983126) (lf 114912724082829) (lf 114912724082829)) (node (lf 135255098540210) (lf 747685503637438496) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7748434236364146507923) (lf 1026937272333533268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 14497259730) (lf 720650711733633032) (lf 14497259730) (lf 14497259730)) (node (lf 3195163) (lf 972891879862042662) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349897) (lf 8486340027006813945880) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532957909034) (lf 12214796342) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520221159456) (lf 666609715228344332) (lf 193520221159456) (lf 193520221159456)) (node (lf 3195205) (lf 999917877283504190) (lf 3195205) (lf 3195205)))) (node (node (node (lf 738671712145571973) (lf 3506557) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 4362346513) (lf 8633977032190565351452) (lf 4362346513) (lf 4362346513)) (node (lf 119311039013063) (lf 8634103157169387765832) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742797) (lf 972865490508840982) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302667) (lf 100064618348598) (lf 1302667) (lf 1302667)) (node (lf 22542605918217) (lf 112158239719464) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 720650715424620552) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 127555698163744) (lf 1007675) (lf 1007675))) (node (node (lf 117108525670533) (lf 125353386246244) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 1053936878858616876) (lf 3959873587) (lf 3959873587)) (node (lf 14564262040) (lf 8781397851398063046664) (lf 14564262040) (lf 14564262040)) (node (lf 3211559) (lf 118760812396586) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 8043735262827291246616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 8412634134196832010298) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772442819) (lf 720652910756888588) (lf 15772442819) (lf 15772442819)) (node (lf 3391821) (lf 1044949476047454278) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760533807327459983364) (lf 10201653272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6644097059) (lf 1053928081825906716) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 8634103159368411021388) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 909809593067536406) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 1053944574500093963) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 819749694476828716) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 5460866824533992112136) (lf 5436448785) (lf 5436448785)) (node (lf 3547567) (lf 101166075953188) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 6715317487938654404632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 100063611715638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 127555697967112) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178801) (lf 1044943977012838448) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 837755296490520604) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 8486529196882861523002) (lf 4765294659) (lf 4765294659)) (node (lf 15571132580) (lf 127555697999884) (lf 15571132580) (lf 15571132580)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 4228128799) (lf 819740898383806492) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 1053958868151468096) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008828350631) (lf 7305658332095684329492) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 109960223064104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 1026915279751708712) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1053958869091172436) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 792718200034115610) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 13422911560) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 1035922479140831276) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 8781316786604770230280) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 118759605190694) (lf 3195157) (lf 3195157))) (node (node (lf 88520954929289) (lf 8412490000317058220056) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 981884780365398070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909938767) (lf 1071975467697684488) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277119) (lf 1071965575314260038) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 918844283200045128) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084363) (lf 1044943975133790228) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253969) (lf 918828891312324652) (lf 253969) (lf 253969)) (node (lf 88859811084653856798556166) (lf 112155286831144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758972044) (lf 1035947769116541018) (lf 13758972044) (lf 13758972044)) (node (lf 8121147447) (lf 891800691847544864) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 14228185172) (lf 1946361877) (lf 1946361877)) (node (lf 35737416572945) (lf 981879282807259180) (lf 35737416572945) (lf 35737416572945)) (node (lf 14497259668) (lf 972865489569316872) (lf 14497259668) (lf 14497259668)) (node (lf 3391773) (lf 891809487940616234) (lf 3391773) (lf 3391773))) (node (node (lf 6789122479188201341064) (lf 954846689523925016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752216242) (lf 102260353269818) (lf 12752216242) (lf 12752216242)) (node (lf 6778806339) (lf 972858892767887372) (lf 6778806339) (lf 6778806339)) (node (lf 3211591) (lf 999907975236206660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 85770966892555) (lf 319495) (lf 319495)) (node (lf 725166411895472272) (lf 918820091662532636) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119310502125705) (lf 128656283091016) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315497005) (lf 828753600967917590) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433735) (lf 918834388870463542) (lf 1433735) (lf 1433735)) (node (lf 1333091880732491784) (lf 14227767336) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040730831) (lf 720652914447876108) (lf 16040730831) (lf 16040730831)) (node (lf 208915397443676) (lf 936836688792551456) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 954848892909928580) (lf 15301959780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 7527109351664846848054) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278171) (lf 828759097586614280) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326247) (lf 130856380121130) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 1026904284635775000) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 112162668904506) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930162520101) (lf 828753600296828940) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211601) (lf 1044957172628963398) (lf 3211601) (lf 3211601)))) (node (node (node (lf 684626317392527492) (lf 819740903416971292) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013854883) (lf 8634058096983858167836) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1053954471044661324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958121) (lf 7674737329858134196246) (lf 1958121) (lf 1958121))) (node (node (lf 5436219409) (lf 109960223064128) (lf 5436219409) (lf 5436219409)) (node (lf 11068262641749675245580) (lf 819749695953223724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448525) (lf 7674476113383164837896) (lf 14027448525) (lf 14027448525)) (node (lf 3260681) (lf 7674638258362913259556) (lf 3260681) (lf 3260681))) (node (node (lf 6715326495144419672198) (lf 7822122132363240767512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 909801896486141960) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 1071975470382039088) (lf 3309873) (lf 3309873))) (node (node (lf 10478164982626875818004) (lf 1026906483658653724) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97322144410151951708749891) (lf 1053944575440011322) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808136231) (lf 127557845483532) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 88521223397517) (lf 6862963500321660567580) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 13422362688) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 7305604288900155785236) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1138699) (lf 954848891969896476) (lf 1138699) (lf 1138699)) (node (lf 3020202019) (lf 125354795368476) (lf 3020202019) (lf 3020202019)) (node (lf 120410282221763) (lf 116556286312532) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040730801) (lf 999917874599149590) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805715081) (lf 9060679744) (lf 10805715081) (lf 10805715081)) (node (lf 11812577444) (lf 100067101294636) (lf 11812577444) (lf 11812577444)) (node (lf 14027399313) (lf 5682263782215928414216) (lf 14027399313) (lf 14027399313)) (node (lf 3244301) (lf 1044943976207532068) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 702645112806801432) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 8486421108292781178934) (lf 101717107859607) (lf 101717107859607)) (node (lf 761941) (lf 7674737322161552801800) (lf 761941) (lf 761941)) (node (lf 3473717) (lf 111063023042628) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 4228112407) (lf 8043600157037493141532) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 704576) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 936849887495585812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 119855827861544) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026915284114751620) (lf 100059853537320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140421) (lf 14630469718) (lf 51132727140421) (lf 51132727140421)) (node (lf 13651140118577370775602) (lf 127555698114586) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12013707411) (lf 1026932871938015243) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 109962706092076) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 972859992011096072) (lf 51132995625029) (lf 51132995625029)) (node (lf 3227927) (lf 891803990382641190) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007063) (lf 819738699360550936) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515702) (lf 981884782378696758) (lf 1515702) (lf 1515702)) (node (lf 14966964382) (lf 5903624713299868942348) (lf 14966964382) (lf 14966964382)) (node (lf 3408193) (lf 127557308973136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 4362346527) (lf 981870486714056732) (lf 4362346527) (lf 4362346527)) (node (lf 1646665) (lf 954873080219074632) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 999917874464931860) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647215) (lf 1053936877918584843) (lf 647215) (lf 647215)) (node (lf 127005875364007) (lf 8053588008) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 126459138850916) (lf 6376005711) (lf 6376005711)) (node (lf 16577773750) (lf 855785095008075808) (lf 16577773750) (lf 16577773750))) (node (node (lf 83418980732527781374738436) (lf 1106006) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 8634058105779951190060) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 6494001586253917896712) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211553) (lf 14497021994) (lf 3211553) (lf 3211553))) (node (node (lf 7969822190145161560200) (lf 10201071640) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 8486403096093294919738) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 7453160222693544607756) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 122060286967876) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1630343) (lf 1105931) (lf 1630343) (lf 1630343)) (node (lf 88521156264080) (lf 112160655638556) (lf 88521156264080) (lf 88521156264080)) (node (lf 128107668906121) (lf 116561923440716) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648378493627121710) (lf 891813891356016662) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 7600842271574581133446) (lf 918836583665713163) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884478223274941366282) (lf 125352379449384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 936830094608564244) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 1044943975939096608) (lf 3260675) (lf 3260675))) (node (node (lf 30238650343447) (lf 15704612970) (lf 30238650343447) (lf 30238650343447)) (node (lf 20669939732) (lf 102266795671606) (lf 20669939732) (lf 20669939732)) (node (lf 104576584825608357357961242) (lf 1044931879700398088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 999900284157935664) (lf 3195179) (lf 3195179))) (node (node (lf 8043492070650799079562) (lf 8634103130781108699160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 1026922976333447226) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 972874285930905612) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 999917878491463760) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 87971467575444) (lf 7822194192156302082076) (lf 87971467575444) (lf 87971467575444)) (node (lf 55530505150531) (lf 1026932871938015296) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 720657308803399700) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 614411) (lf 1026906483658555403) (lf 614411) (lf 614411)) (node (lf 2751766533) (lf 128653330300956) (lf 2751766533) (lf 2751766533)) (node (lf 129207314768067) (lf 981901275053113428) (lf 129207314768067) (lf 129207314768067)) (node (lf 1712305) (lf 720660607338283034) (lf 1712305) (lf 1712305))) (node (node (lf 14027071633) (lf 954873081225707592) (lf 14027071633) (lf 14027071633)) (node (lf 96768634421388) (lf 8633913990591875072044) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 828743704423596040) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 83567179005976) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 954863182332723254) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241820701) (lf 7674755336560062316552) (lf 6241820701) (lf 6241820701)) (node (lf 3408183) (lf 15570763844) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 10805829783) (lf 819740902141902876) (lf 10805829783) (lf 10805829783)) (node (lf 56630687948871) (lf 1053967664244621376) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 891794094777991188) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 9329115176) (lf 112710479093893) (lf 112710479093893)) (node (lf 56627600613411) (lf 12214255656) (lf 56627600613411) (lf 56627600613411)) (node (lf 100344827939109294114947140) (lf 15435874390) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859795) (lf 127557845598234) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 13690830859) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8412634126500250615852) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 7674539163777948139528) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3424537) (lf 7674737338654227218470) (lf 3424537) (lf 3424537))) (node (node (lf 101715094446217) (lf 819738703118647320) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515672) (lf 126456051843126) (lf 1515672) (lf 1515672)) (node (lf 193520355475536) (lf 6493920523659648335884) (lf 193520355475536) (lf 193520355475536)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 4362346525) (lf 85769960554524) (lf 4362346525) (lf 4362346525)) (node (lf 44535120437257) (lf 8634058121173113978952) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973834954) (lf 828750302432985110) (lf 15973834954) (lf 15973834954))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 1035927981531652230) (lf 954875276826345512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 128658296356966) (lf 7449731147) (lf 7449731147)) (node (lf 3080313) (lf 936849888300892192) (lf 3080313) (lf 3080313))) (node (node (lf 86321931657349) (lf 14630469639) (lf 86321931657349) (lf 86321931657349)) (node (lf 483379) (lf 1026915281094344748) (lf 483379) (lf 483379)) (node (lf 119311307448473) (lf 7674593206973476683784) (lf 119311307448473) (lf 119311307448473)) (node (lf 3227941) (lf 936857579513495594) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 918817892639277080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 7822338323837052616762) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772475619) (lf 7305604284502109274124) (lf 15772475619) (lf 15772475619)) (node (lf 3244363) (lf 8781560015069509140550) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134926016521) (lf 83571944112152) (lf 40134926016521) (lf 40134926016521)) (node (lf 3422855203) (lf 954848890963263516) (lf 3422855203) (lf 3422855203)) (node (lf 1044953874766045320) (lf 8412697194487219961932) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040943823) (lf 1071957876451164182) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473613) (lf 981886979388424203) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 15704342568) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465229) (lf 114361558327376) (lf 5436465229) (lf 5436465229)) (node (lf 3416479) (lf 1071975469308297248) (lf 3416479) (lf 3416479))) (node (node (lf 84022336846697872777953286) (lf 1138808) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 100061330014262) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 936849886690279432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 127555160539184) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 10201530392) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 8634058113476532584506) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15571132642) (lf 936849886958714892) (lf 15571132642) (lf 15571132642)) (node (lf 3539285) (lf 1071978771601277022) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 774704905868115996) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 981901273039798336) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 8781370836397368541204) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 10469212167) (lf 1155085) (lf 1155085)) (node (lf 6778298373) (lf 94562295316520) (lf 6778298373) (lf 6778298373)) (node (lf 8634058123378647646346) (lf 125358553464916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974931) (lf 828752501724708890) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 109960223457352) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 954857684640202796) (lf 4228259887) (lf 4228259887)) (node (lf 102157552558725185994768402) (lf 972858892499451912) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3293455) (lf 891813892429758502) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 6862963498122637312024) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 8634031089679745056822) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087631) (lf 1044949471886704648) (lf 6376087631) (lf 6376087631)) (node (lf 3522875) (lf 118760544862278) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 12819095707) (lf 8043618171436002656284) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 15704342592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 7453376399873705295892) (lf 15638241481) (lf 15638241481))) (node (node (lf 7526974222789667537028) (lf 94562295316487) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628540137507) (lf 1053944574500093992) (lf 56628540137507) (lf 56628540137507)) (node (lf 13960323274) (lf 8634103167064992415834) (lf 13960323274) (lf 13960323274)) (node (lf 2023543) (lf 7305658338692754096160) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1026937269984591883) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 8043735273822407524396) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761551708308) (lf 7305631303900850290696) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244315) (lf 999917875672891430) (lf 3244315) (lf 3244315))) (node (node (lf 119307817394313) (lf 8633913979596758794264) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957909018) (lf 900822184887844922) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 1071975471321563198) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 87045020344130017658339344) (lf 900805695434719260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035271) (lf 1026930674257133640) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 8191075027137100775446) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433739) (lf 100064886784054) (lf 1433739) (lf 1433739)) (node (lf 26940786663433) (lf 13690830888) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 101164197568520) (lf 14027448523) (lf 14027448523)) (node (lf 1007725) (lf 1071957877122252832) (lf 1007725) (lf 1007725))) (node (node (lf 702645114753925252) (lf 15301640199) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691405347) (lf 128654404042796) (lf 3691405347) (lf 3691405347)) (node (lf 119311240331416) (lf 101164196904968) (lf 119311240331416) (lf 119311240331416)) (node (lf 3227943) (lf 118761215098922) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 8634031073187070640152) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8486421110491804434490) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442787) (lf 7305631306099873546252) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 999917877820375110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605864921497911300) (lf 774704900767711239) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11208532131) (lf 85769960734748) (lf 11208532131) (lf 11208532131)) (node (lf 58829174300739) (lf 1026932873280389196) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411994831) (lf 936831191234412566) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957257) (lf 1053944576715079738) (lf 5435957257) (lf 5435957257)) (node (lf 59926672416805) (lf 7379517379178834346028) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416017) (lf 5682227753418909384712) (lf 5436416017) (lf 5436416017)) (node (lf 3178761) (lf 118758261997604) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834835) (lf 6862891440528599253016) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578646) (lf 12214337590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 1071957875511640072) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211569) (lf 972891880533131312) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 85766202261532) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 8634103149472806371386) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 6375612447) (lf 7379517370382741323804) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 14227767360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 8781397857995132813332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 112155286634507) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94569074278532) (lf 1053936877918584872) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162635) (lf 128657088397396) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007667) (lf 101165404864538) (lf 1007667) (lf 1007667))) (node (node (lf 3422740499) (lf 954875276826345483) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 1053936877918748716) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 5903633718300100444168) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 999900283486847014) (lf 3227925) (lf 3227925))) (node (node (lf 101715631349911) (lf 8486276976612030644248) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 1026920777310191670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062734) (lf 1044957168468213768) (lf 14967062734) (lf 14967062734)) (node (lf 3309887) (lf 936859785516154954) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 14966841503) (lf 900805692213428252) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 112163608428616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084331) (lf 8781541973183208931348) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647185) (lf 954857684640038923) (lf 647185) (lf 647185)) (node (lf 88859811120685952419553286) (lf 116553870213160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13960323212) (lf 126458467762266) (lf 13960323212) (lf 13960323212)) (node (lf 7986798679) (lf 118757993562144) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704458261) (lf 14227767307) (lf 5704458261) (lf 5704458261)) (node (lf 91880723694654925561987088) (lf 1026915279752052780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470535) (lf 8191075019440519381000) (lf 52232641470535) (lf 52232641470535)) (node (lf 3440925) (lf 118759067353130) (lf 3440925) (lf 3440925))) (node (node (lf 7969714099905612644488) (lf 981868287690801176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466155454618) (lf 1026922976333267002) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 8191020978444014092300) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 127556636950596) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 9060024331) (lf 581639) (lf 581639)) (node (lf 725166411895472272) (lf 8043699236229295472668) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128106595147913) (lf 13422755912) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 101165136429078) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 1026920777309929479) (lf 1695879) (lf 1695879)) (node (lf 58826892337187) (lf 704552) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893198023) (lf 101164466003980) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 127554086797344) (lf 3162371) (lf 3162371))) (node (node (lf 954848893111279748) (lf 126452897874022) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550824099) (lf 7822257256844736544822) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 792708305771692040) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375401) (lf 127558247759914) (lf 3375401) (lf 3375401))) (node (node (lf 120409073885339) (lf 10201251864) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192430) (lf 8043735281518988918842) (lf 105015844192430) (lf 105015844192430)) (node (lf 55531981545509) (lf 891789696731267084) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244369) (lf 1071984267951456326) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7379382255801213173892) (lf 837755296490422283) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235080355) (lf 981870488727535644) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 128656551526476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927441) (lf 1044943975268007958) (lf 16040927441) (lf 16040927441))) (node (node (lf 9731940489) (lf 116557292929088) (lf 9731940489) (lf 9731940489)) (node (lf 11068532859376786292772) (lf 8412535047308448284716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448521) (lf 972854494452875272) (lf 14027448521) (lf 14027448521)) (node (lf 3293449) (lf 972874287541518372) (lf 3293449) (lf 3293449))) (node (node (lf 711652314142883974) (lf 702645110525100056) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101717107957911) (lf 7822338321638029361206) (lf 101717107957911) (lf 101717107957911)) (node (lf 761947) (lf 936823494653018120) (lf 761947) (lf 761947)) (node (lf 3326257) (lf 118760007991358) (lf 3326257) (lf 3326257))) (node (node (lf 10478164982626875817996) (lf 1053928081825529884) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624729795) (lf 128655343566906) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 828744804740546580) (lf 65427854647335) (lf 65427854647335)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p35073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c013817e8e43209c390513785d60d0289ac08d21b514fe29f90128fb71eec37b470f81921f6c38751338e6a1ef2898d0430c5d44be03284570c2e110a88bc3fb222d42de85b80c8a11f0c6c84747cd90921f3224ac095092944b602c80c90e1e211c37b8077000a4442895c34701cd42e606490b902e1126604a8498a253019419380e6a24f088c04591268eb70dc43ad5127823a0dc486d5125806a027a38bc0c90e2e448e3fe88290cd1448637d8768a23b130c02c83fb2239447e02c911d889a10ca389c0c90e261bec03b47198e32032288dc059031a05c288cc6310549445e321847ea22b1bec3ef51138e1e0322888c2a90579443688680c89063213c41886a6a21f016416a803900e51de637d8778a187063407982d7062a1d6a84bc3e906851d6e02c90c30ffa1d6c15d800f000a425a861c0590dfe1cac86150b7a16e0afa886c7150f3b209c3ce510b8e4e1cda84cc01501924264371476d8ffa1db2884c123220d06060318180a20f018c11e817e8f6f20dc3db47c58f461f1284dc79f0ffa1cea3a9c75301911c4638880c88e930ecc064909b039d095e3a48256a14b09dc85251058df61c1a881c11d02dd0b961d982e4a20315fc28885950acd42160329084a1ff0ca41f150fd811a0b9287dc33b07e11e564278794a1f3209c3b550f78fc21e8c386470b8eda1ff438550f582060c141a450cf8122040c18290cea1e720f43d449d793ae04f409f8a6c93af275c0a189848d971b2c878c6dd1076213c4264761905a1d82877c06302460602379c6f30fd942161939084a1db41342d847f7909e1fda41ec83f107943ae38b80c88fcf213c3f350e9869e0d9a873c34f06c91bbe37786dca15f04048574793869e0edc3c9885910721b2a03ec107033a01f2376c0ff0dd9422606780d521114396031823b070605f2830c34f20c1438e1738767819242643b34765908e1d92822c04d2089438613885fd05811d5e41b87568e931d2437dc8370df5437e0f88256a1a3017416b90d0a1bb063412b50db80b6032485c8174a0c30d9483083b6a1b321643c950d7821e09921f3c0e307cd43561b290d3a0e61b2a3bbc7670eee0d02868c03700e51c164248704a11b42341a050138d4e1b74809882ea19f014405a50c990921d9a85bd0b70ead42ce02e90c88ea71c3c42387028ddb024402480b48dd71f1406486ed0e311b863a9875b0dc21bac37b87c32165433638980c8a16742cc03b47bf906e1efa865c75b0ffa1f0a864c2710579431e1fd8545086d431608e90b4a18701cc001816ea1830134812477790921dda85fc095217b135c07350bba172032285ad0b501911c9e41b8726a1731c9c85bc8370e2542d638a861302dd1df6375877ca167001c21950b180a20a7a857c09104164222391c8470e4542b621c86350c4942ae0c3807ca153016c01c80f3031a429e039908b8192422c37b50a5865a01941c082c8a147209c39c5093a1261d4a850c22102dd427e4238752a13b018403e473590921cd23ddc8470f75426e39a909990921c420f4c09303d11d6606783488e531ca44138758a12f05bc03990958e46424e42386f68e3b212438e502f812a40ba848c6eb0eb52066427881885531d6c06486eb0e2d0a86150801d0551423e13882baa11b03243ba908b908e1c3a844c04f0169421e032832d210b09dc164408380c2020a425c01f00620a7a1f0c84b0db907b604981ec87bf0f8407083de8f23038c1f146f58dea1e42830d0610f25420e13e827f0d694206296907f8fda1b34379c6f3108541f62c5824b0b6141ee05484bea0f31ae43645077839607f283ac137037d416682c8792a0e720ec3c1c84f0f051bc641e86f10f520faa838c33507d51f6e37087db09f141be0878262a0db1afc2158548a0d708fc1f180e50b4d41a63d583eca0cf09ec019506584a60fb23d2c7a50f1b21643c65063849e0fb23c2c78507da1bc43d4506190b21e0282fc36720671b748198784a0bb05ac1bb483390661a9a3f4c83f0fd11cc637987308fcb1f943fac8590fe9416e3fa905990b220e282bc6a70ff220fc41947f190b21fc282ac73f20a720fc3c25051891612da827c5af209b20f441f8802a0971434295504984f20f0a823c061021201f2822c06108ce020a80fc3ff203d410e04a84df07fe1262820c12302ad40fe06780d30b411e664238798a07b034c071825e887b019c21e503b8f82184e41387288c13182430986b4a073036406f8032a06f17ac81ac6dd101640ce41f885084f709e413d86b4a063019c26f843ca05f138424c502d80c2043c0db846300fd40ae27480e6a05308cc2d041b5820e01840da807ca04f06b42ab4267819a036c131426184ce033c130502580c21194040502381c2098a810c0610212020280fc09509be12422d1c23304b9167e2d180e30b3d407626d85a4a037136422c843ca0331b741f5884d109e1e9a377c8510de21e1442686ef10763fea80bc5830da611d432a90158aca1b743fa901390b2212a808c6cb0bca403e41d8809909e2022806c6d30b06197417f900b8dba1dc44168852a0131b4c2c184750ad5401e2bf8566a00b04a4099820ea0071aec36650018266079a7ffc6bd0d993ff628d851d00653fee366869906c93fe636a835507920ed27fbc57f0da6165428885649feb13cc228c42b08a1) (ReplayFast.packedGroup 6 0xec225843323cf1f6c03a4f739ee63db62258f6ca3cb012405b419d825606728f1c235025607928f0c56f2001477e1948348a3bb1ad413d80330b960a9a8a7c22706e205ba416c2d7229e0c6c13890d10dee427c3b2908f05d20dc441651db824a08b410281e4a3b303c402084ab013d07a60f281e9026615d28ebc04d08ce02028eac6f700ed474e1058260a3a3118c04251cf847605fa8afc5d722bd47362ac85a0a397136c2d346198c32187c35a438b86fe0e2c201c40308021ad23a4c08d063a1d2238ac08d063a0ecc38a51c9a1920ba2849d0930579471e26c843e904f209c3fc8564a38b412415251c384d6443c84982baa383117403f51bf80c608ec07351bd806a113c25580752377441404e51b9895613e28dbc66f0c9d43960d190e5236b006c84e51b38b9217ba8d8d1a307c546be2bf87b0a35b0cac1a4514980c64522881c7690e4e440a8d5c31f219946a61a491a781ca14228d2c3b30446073a8d1c3e523430d641e1519f865208fc89f502b847e40aa3a7c26d05ce1d3c14c519d8b9e19428cdc3f50861466633780e6a32f048c0c25195872a0e3c35a519389ca11128c8c3fd0d4d40ae198902aa31f1394221518d8b9219428c5c71f0e0d462639981d0a28b03e40fb803d2289461e1a783b4a30b12ac04e5025821640928a2c2ef2289460e26c843ca303183c222517f89b214228bec6f721a145ee40387190dee1f1403b8007086145e62a28174a2ef05c488581d08e43051c39086e6a2eb1bec03b514f81ea0c4c176914ea2e7013484e517187ea10ca8b7c33107c545b681a85e88eef0c4c3bb516b87620f728a7c26d00720b9c8908072a28b026c38582e6a287448403b513b8dba1eb41f6512780e64254850512586620f9288fc31305da09b43bbc77705cd1d3e3a787688353041c0d4911b8096427288bc835100a16ba889c10f0a1144463ec8834a1c3048c0bf50cb882614aa863c45b0885430e0c690a08743111c2aa439987321ab41d050b7a19610ca854c4d50cd1425e044913aa0c30174888500780ba42da3c9c6bd0f251b8602f86e090b3086c85442e5811a0b9242bc317212d2156047911690a70c84893485180be4382427c4cd218d213610d914e9093019c8a2484780ce450a41fc21b223520de10d90c29067131488f482f81124492416c6d520c120ae029829e80ef016403b407380b201ca03cc05900f101d602c807480f7016403d46478da2191a322c6d10c8915a636985688acb1b4c2b241cf8116073a15dc05d0575027e044809e8143022405042e7811a0b9a0e8c08b03a1075604581d48867017c219409b8112026a23ec08f08f910c602f8430886f017c21b443580be10d20e9c08b03a50b0602e82c0857b017415e42bf80ba0afa0bac05b02e905c602d817082e7016c0b9416f80b605ba23dc08f08f50276044809c85d30234174447f811e11fa1dac6d5076915ae369856a8acf1b4c2b348298da6401a1dcc6d507710ede36a83b6904f20fc419472f907e1cba405c83f10152086427882e8fab213c3ea476f909e1dba39ec84f0e791b9641b86e48e9f20dc3a7471f906e1c7a403c84722251b7e42386de8f97211c41047af908e1f2a3d6c7af0f591e5e3d787968f171ebc3c547738f5e1dca3b1c7af0ec51d0e3d78742900b201c40247fb900e1fea3f6c8070fd91f6640387d88f93201c3e44741900e1d021fec82d07f92076416881c902b20b440a47d7905a1f5a3e3c82d0f8d2036416880c8dd32164374481790b2205a408c85910211e8e3d1882a8fc31e8c3f047b98f461ee23fec7fd10511d463fe87508a2f209c28b474b904e1d2a371c8490dc51ed642487b48dbb215c36e483590aa1b72417c84d0db91f8e42986dc8f63214436e46a7906a1a9a374c82f0d4d145e3f1851687fb1ec41fe40158dd20052373c6e700291b9637280148dc71b8c00a46df8dbe005212bc0f300b2095a8b4c3b304460c741e9508f80ba423a850c11d00b642828b0c21922c1459e07f8049213944be26c912ea2031b4c880501b80ce406a248c095092102ee04880ba8173024405c42c980ca0b22249c0950925125e04a849685a3019416842cd80ca0b32165c06505950b3e03282ce887f019c21f417d80c605f20c2c063030901fe030807e810b018404240b7812202da05ac091016905fe031817e810301840405001812640020f3c09303cd079604981e483d7024c0f5444180ce1102221c067088540c61ff9030a043013481050c1821643028b2c18721dd458e2e5840884af095c0395161811604640f881cea2bf1754019515d8f0e1dc64168770a2b70b5c84b50d181ea43420c1c06303050676031822f033a05f28acc31701f20fa419f407d80c608bc0ce807ca2af0b4c1a050ab809203fc03090aaa207088c02e8371220544363cf83d68b3b167488683d6888b019c22251558466169a87cd03d0b4d1ce687c87388f3f1ff43cf47d38f461f4a823c04d208d454e28084b68e67211c3995151811203bc17a803f0135453e08b818902dd45360498239227d452e1489010a29308bc073514784ee0a923b3c17702691c563b382e88ac7018402680808abf158c2af901281931c5406441b5809a06d28a2c45f0101450e08884d901cd45062889016a27f044489ec4db01cd44ee3a9809e80fb05f400d807ca273)) (q (ReplayFast.packedGroup 6 0x393e06d80cd030e0994727518b813a462c0a3537da6e635b29bdc5870b611f6e00980050fb54de601d807508421ed437c537580ce4dd49bbc44d089e38ba9bac06700c2344668984491a21393e03180611c9d058e0b3816321314dce226844f1f0947a61fa91e89fd74bac1b247798ef20d027d9c0db00ce018c7428fd106e217f47d991251fd54dc606f936f81b6169a9b6c7b5083d4dae0308d989c9f37fc7278d0f00c601849b4c1891a41393e0318dff00c234ca6ffce4f031a063c6ff4e4f9c1a062c727536785821ca40ba5365831a3b4a7eec0db019a099279dcf3b1fba17f47f9536383be083a990c78306cd21a69908868a6c3019c03180611cce35b40c68eca9df30b5c16a8ef8a6bf019c0308d6d05ae3d8a9aec01700460a929adc46701094d6637e87c1089a10c4003807487a708741e95357862a481a9aac31520c11b8637082bc8f4b1e941f653538d5e1acc140535186b20efa9a7c235269b06940bf517586460af23efd1750fbd4d2e02480ff00fd4d2600f8025005600c47fe8538a68f40e421f534589ce10fa9a1c61725714d0606980d10cf54cfe0868262a67b0c6407790cca67715840ea5339811a356a99bc22b064a0f5a99ac221023a05d2999c4070d6906560ca817ea66315c480f532f86360b02996c12f030945de110811d03e206248bb532b81fe0202994c75d0f461992971d2e30cc94c9e02985f2a64b094c991d2290d9d19262718649080e124a436c7e3103a1912434c869028621b2990c13d027e221a89cc06322714c7e03282cb0052039a98ec83b1012178a98bc659262d4c6e0258082a63316ec2f152d98d2e1a6496c5317882a178a98ac41724ad4c4e24584bca5ff171c97f53118b921932259c7e30fae12ca987c48509754c36059830aa617196c146833b06054c267c88d7708963e72983cd491e2a112c78b53059e1a3c643218f22a6071ec48298364a127424c03b53018b161b2a97fc6330bdd372604a80930af1371697f8dc9093a371297fc4a1094a39da97ec3fb21314bee94985b0a5f3163436552f788ea3fda494c65d12514bd641d878321d1230e04a88c29193434c1b348c38cb21954461918d11914bce048801900524bc6152830ca5df024418552ed8bca4bae4068786a5d30d3409e8366a5cf0d341b352e5826e084a971c7fd21d5499693286dca5c30a2c819d03321cd4b7e2dd85e4a46b161c41a87b10fda48d2494c0950cae196c49452dd88ea159296dc50f0a594b4e04a809325a54176361905ca5b314b496bc3670fdf1e2c3f752d58122024c10852d38a3215ea303c6070d694b463f1880d0bc54b3e00c8029054924ae1bb86f50d9124a6495918d12514b3636a88208deb1bd442252cb869e417a964c03500ea44144174dd183ee07c46e852c7a4be14aa962c6c910762024410869b0bc91bae3758430a58742540b752c1864e4ae2350c6950d42152217dc78310420bec1b552bf8cae0b841f090d907694af67fb85950fee20042d852bb811a0c4c87552b984ee0b2a95bc05d04d61b7a95ac5fd08694ace08e90b8a563023c2668806a55f0434956c23101cd4aae08692a98466039a953cf8b089e3e92952c4e708854a8e1f687a70f521e0c950c83d1ff54a7e7f88f390bfa3f6294ed00f0d9117a62dd85e8a537128424e8db4a3cf479c2185299821e04046dd4e1f862a0c6470f52978ac211ea384d0a30e12027294ac221023a073a88ad11509f14a4e4028834a523045c08e8da4a51f04c40f6528d8dc61be285cc05b2171442e11081cf221605c2890d12121f94a2e177928984e243f2943c107036e01fa942c5d125071b1435a528181560c2a93fc31304da0bb4173527d81ca034c165801d010149ee11a812b0309499e26f9266a177086c85d8172a4f3161c2d7880110061f9c91a527787c60eec8d85275820602e2939d0530f5149c60598214a4df16e42f2526d8a1a14b20afc12503c9056e0af801b02b549ae9248534a4d3146429a526787fe10fa932c7430401498e08280b8a4c30d343c58364a4bf1fb441a525d8afe16c292dc5190a6d49663299216a4af1f9c40485e30d4214aa92ac58d083612c2929c5c924a318dc2f7524f8166077c109524d8a3214ea925c7e3103a191a924c6af0bdd491e0ef9245891615ea921c5c90c9549062458574a47f1d0441a523d900216ba91dc1df0aed48e641d873d040148de41d86cca46b20f429686970d9948ce12985b4a463055429d522f8b9a172c01952138b16484a916c52d026e085425f824309da16d2915c5190ae944ae1a2912aa41316049045229a1e60fb2913c1510a6d48960a182008ee71dcc1805223878e0fb2910c1b3041d487e39f8743107a487636e86930d99486e1f0834f21b20ee290cc34f0771485e047808d24154856906873ea427022c0449211849e07fa907d1010ff2483641e86cca41716ec32352098a1e15aa903c05d0f861efc8489205a19a002c15e5203811e133c40352018122040407351ff80360a7a353c603102a1a9a8fec3b307ad47ee02982a4a3f31c143de47db88661f6c03b456f89ca08b42b785a0a3ef08cc087913ca3eb016c2a2884f207605d28f9c03d00b603b48f9884d0e461c0a8f9c1f701350f4e18b83e907a547c62e7864aa3df0c5c1f490eb0f3e0f4a8f6c0ef094a47ae0209096a3d3) (q (ReplayFast.packedGroup 6 0xe846b68d639ad611246b743a186860e8269dc06700c234d669a8d3b089234da214c06700c236346c284491b2d0e8621483a10f91353e2248d4e9a47357c2248d62914f018c0308d2308923492214c06126ea34521a1c7c9088e019c0328e3506863c5c9c18e1c868738d43e48447068610a40338e1f27063842214ce350f92019c71293991d950d0e06f8429019a111c2848e2f007638d43e480c100ce090c4538e6726be4d8433f868d06863e72453c21f01e6037c066850900ce018c02b93831c0238f40c68d8f0cfe1a3471f8e2109aa0b5c03986f72562201c71b8089114d10a6717844f1c6a1f240338f95085238e27bbc371106d027e17a809e9c5f019c71a8f850f9238bc1d0c1b307413b8e42086ce9c6b38d40c38ee29c6b113422580c109a2019c032806100ae3ddc11485451c6a4e747338f150cfe1a349848f610bfa03d416b93571db938d63e4844b089a3e4c0d98e349f270304225844d1eee15144374e359c661a2471a4f7780c639dc73dc6891cf53c263468f609dc70e843e44e85830e0db41d44e1f837215526c7c06500ce387418a83231c421a0471f4d2185c23fe2379c6f30d9d33662ca894692bf1e2c1b548a588261bcc2954863849e16d23e4c0c11b1e229466c8e1f0f92036c06693971a411f2666c886300ce3f443e485ab1dc5218e0328063089a3cd47428f7712be218a452cd8f0182229471d4ef3a0e60d9a452c6891149218e2688057045215144318edd81ea0b5c18a880721721bdc0018072914b01940318edd1ef63ce44528e889dbb019c7ec48a58a8a0b5c4524e3b80c21a246cd4e1f80ce387c71d844d1c85387e0308d1699b3019c66c8f971bd711347d24d8f80ce1a3c3458fd90bf334742fc4d2f88963f22690c0611a7a16ac6c94d1d889a3fa268cc27120c1343618d90b29a170b548e14cfd86da0f9266cc0611ae124e61699354915b077c9a848a18b024b6a448d0d321d121ce76d844d1db9217e2d3936a8f93036c06693968e5f1a641b3427590761e0c973425784ea09cc37440c180c2095c06093711a3117fe03180611a0a086c0328d0b00ce344c02b868d0cfe343468e8e1f01f2134c2fe85ff086e003400890b88bff1f043df8613219a00240b840c184ae019c03080c11ada10a46c440c18bfe03041d745ffa316095c0308d6f02c71a246ba40c1a316095c060806500c2061c0b18d6f1a9235146ba867f1aee17f4448863126b9058e12b806103664dc46cc41218b76194c2f240c184ae462c06080610b66200c41e872f032604840b18d71035a34ca0b1c1b3035634f2090c6cf10e5030612b80c102421a0c060868f02c610a42fcc0611b3510a60d983ae82c7019403180611a9234846bb8d5d04d6086c26985fd05a603e442f93548243095c34480c0823f1f2442140c1a31601846c98061231636546b781b31afe0fd40238d97024203043458d628183018c0308d25043601946a7826b19b20b4c07c80c1023d048603080890116216c67e8d2f0496082442e411f862a015c38890eb26aa1b8c84885ff0bf2047c09082bb0dd2058c41c86c910e5030603280611a9e0c540318d2501be036c02b80c10852132c15e8d8f0eaa1b8c08e938b1a5d095e4508257088e4e0c6f542579272462c45686cf1076210c4228783100a1eb42d985af0b16095c76fc28306d5095e0328ef30d12095a724c7cd0ea9095e079806500c63a1479a8f09031a086c01c826b00e6095c37b909f1c920fac3adc3210eb539260328f3500c63a1418a8837057a0db47d9495f80c63a1406d80cd030e06341328ee8915b392422589391142462c456895f1dbe3c467e0867f1f9522b603280230c6247ec4568ef39de60b5416c8f350d1a3c42779cef31e120b5c3468efe9dbf01942fe86891e69392649c918b00ce1a247e84939914237ac49c806303663e4c2258e7b1c5a392476f4f9380ce018c73f8e2d1dce39260c688749273037c9b78fec9123257c43892790d9e24e44218151100a22442c585ae914322849b88e488c5b1e0c1b546298c5a1aa431448a1a3163e4c0338e390d1a38840328e1d05ae2282453c4b51b6d228645686cf108620142d785870afe228492688a69f27462c22586891c6538b606d80cd270d37ae8c58deb1c4e1a247164deb9bd63e4c9ccc1ad1fb93e4e8c58fab0d123e926f5c0631bd64d842258f639cca06347644deb80ce37ac733cf8f08963e6a6f5c06723164e74032868d1bd64d7c22593989bd70184033844723164e7433f930901be0334346850901b60d0c2d38f8c8687126c033806500c6015c225803b1e2e399c7658f63064603cc10d80730dee1be437f92030e0a1df47c98343096a093c04e8deaa73b3e549cdc44b1f114e6678a82d71ec14d5e9ab800d086d4d7e03380651e2e4d7c3468f9aa70b051c2928550a3174e149c7844f00ce4dc47de4e9183ee462a6e7cdcf1d2207d46eb4dcf83ee07c46e75397835609929cac6a50d3215229c9c06700c639440c58e10a723122c325538fa70a4e36030806726e2362a9c5c5710b494e2605984bea70f06e41325385889a112406f80db00c2169c6c15383836615529c0c3fb08f54ace11092b2a6ff0f2c1da52f5907634ae3c183649a0f0a448734cf9a5ea1b3a67bccf71a1233d40f98d0699ef33dc67c81f51a5533de0fb81f119ed) (ReplayFast.packedGroup 6 0x19fc68142b581be033428484b500c221bc06f80cd0a12126c10d806500c2015c0fb80ed056a217c6a98d47063219fc6aa4cff855a0d0c29185f919c210a40b181b9030e030408b806500c2015c67f8d391a9a35f46b0821b07ea011407c8315084e344c6ac4d41843603e485c4d3b853e17ca67fc2ad02c60d0c29185f919c210a40dc818719fe0302698c4bd0a1133fe08b80611a46086c6988cff01f21a246b34d318d1201940308d67062a354a691c0610d12350267fc44701be0334284849b07f6132c06d806100ae42e421385450f9a11ec2ac85a10d12367a670ccff011e018467084b50d12364267fc08900c221be3448d008bf30ab429180610852348c1a18163037234ec0c380c110de17e418a80f900c24ce40308d7f008a0fd410d85f9022e015c2138d131ab5109e39284270e2121be291834302c606e468d8d3a90bf045c403871b2709109e21381708853148c347868b0851216e81d84368bf301940308d4f1a95148e2fc82ad08960d0c0b181b900ca3ad4291868f0bf20ab4225834302c606e476182d7116117e629182ad089603040c3805710b617e434786891edd216e29182ad089601943448f2c8a470ab4226844b01820d0c0b181b9030e01942918f290896113402b85f910b61a2c7b5485b889a1f2e2258fc48bf3086c079811721a20b5c18a86f70df61c8c84f883f0856109c90245238896019c43943dd8a461ad21a1c2ad068634bc1ee80c10686062c156844d089601943468f6d1e563c44868831509a617f437b87cb0cd10f761568343089a112c7e0434381820ab409b806300c20d0c1ee81bf0bf2109c43745f986860184060813700c60f740df885b1a7a0ab442f85f91b35217e0308d3d1a36364a2fcc21b00ca01846a8811701be036c3468d65062a03e485c854510bd0f761568e3b0bf2363c0608117068601846c984c501be037406d80cd00ae098c0f78cff1b0e35e46b18da106da0f741d88d9d019242e4851854526d64a5481481df1a6136760308e3b1b3a364a6d0c2ad1c7617e40308d930182045c1a184c51ac6036c066826319fe363c02b90b51b3b08a49c74d8f80ca01846a88315064635943408d9c9ac701846b14d8780c2036c066826319fe01946a8805706420dc411390b51ac703f43458d6499ff02240458cff040e34c21a1c061018206241a18d3c82c7058c06081371c9d0d0e0c38fdc82c70ab4030834302c6358a69bc4491ad5058e030834302c50ad601e8089022e086c68280ed0e0e1c0c39386e5100e0ad40b74ce1888e037c066850886870ab42268067273a03041a182ad0896019c0328e671e2a4344784434380ce0d0c733482d845215140b84343855a112c0328f15089a3e2437b909f00ce018433f868d26123d842fe831905ae42cc7a142ad80ce0d0c15693731cce1a247ca4373845205ba156c2ad00ce0dcc7168fd886e70ab41a1844700ce1a2470f837288ef3efc2278fd486e73eec2278fd0855b019c15683731d8a019c3458ee686e7030403382ad00ca3adc09b83432726036c01090d1062a1bdc3b2837303de11dc6eb8dcf03ca3af41d8928a88ef03041a182ad00ce0dcc0f781372726019475b90d10dfe1df418a82d701ea033400b913701690dce03380631ca2045c09b939300ca3adc86886f90e3a00dc02b81471db6102c6898ebc855b34dc1568477068603040c7844700ce01940318d1b1e5e39f47b890d106e63f4223bcd1b1a6e019c3458fd486e7045c0c780370df21c749c242ad9a6e0d0c060818f01e6036c066806700ca008400b81ef03ee07c41568f2f1bee3aac05a81e505d60ec41b990cf1e0a3d3c887826b063644821b9c02101b607941d8806700ca3cbc7b88d8f21a21bdc3b292891e9d0ab61a1806700c6113c7398343089e019c0328f270436030408b81ef0686113c6c381f103ee063c079803700ce015c1568ce11bf21a2c6f28d8f21a220dc37b86f906e60dbc391883f1bbe02344168d13100e144c23b85c523210ab61a180c1055a113c033868b1f7d0ab601080db03ca0ec40338d8f1c3a368470082ad09863f3270ec0db0042079c22780670ae216ac7de4e019b1e036c01081e50762019c6d082ad0992130c33e8fce9b4302340478f4c9b1f019c18a831b1e790ab60668017016a0bac10d8117031e03cc01b806700ae201c38890b50dee432403990d1055a43f479e4d8783e2019c7544d379a6e086c03180670d1239fa69bc3430182111c06f80cd0a1234dc6c3849b00ce1a24347818f006e37e47ba8d05220a43426c3c0df019a111c28484b500ce1a2434786831fbe0c8c0c780f300ce015c7e68f75240645f269bc06700ca1a247994d1b8b56462a682c1f71a09344e04682710dc5342601e8d0581da0272438c14710cb1c7c39b47c9807a03b4748434386861a2403080671b1917fe2f784538d5e14ea1d0c6890bdd0d0e03080671b0e35b41a18d89037234dc2d5938c823f1b2408f84528687018403384470aaa3622060c44700ce018406087c906860e846c785ff2706344a2ffc44700c217fc6c284470bfe1344032806300c20fd468d8d290366151471682291a82354c341806700ca01843148da100ae0c8c2fe887110ca10dc3df8251219917fe03180611c3e4e0c6828d090a8a17fc0c385549b1f0e841a1806102c50e861a1806700c2)))) (q (q (ReplayFast.packedGroup 6 0x1b442dd8653190740d42f2463f8da2050c73e8e170ca618fc641824f1c152a361d38e27028628b4546932f8d924bd61a692f4a65744ac019930981620c2a436c6d10b76194c43652cba2564a0407348fb9b3e23ea95ac4d70a6a146c28c8498a55f43a41b3834d16c54a9e29d81510a021552949cfcf0d994a2e04a92899ffa14d293cc14d0065499635e8ba09c5738ac524525f803e02c4925c49909fa12fa91ec0e307c926161278984a09b16c482686c8a45b416c2b5521b845a098c0f380d3005e126290bc24f195a4af465d520d8036007c905c1e701c612628fad1f5024a14ea902c3c91e5d47f605f891a9e9b02fc7a651fb817e245a47ec0bf11f9245605f8914a3eb14d429d854f02ad479635d86caa3c31fdc91e51c3826e0d9a8dec3c706e9465e0599271042204dc0e483670d4a15aa8c8c50301cd462e09f8366a26f009489b5185866a0fc2887d10f0d9a1aec656517d8ca6482a8bac0b322b3443c367514584b2039a89bc0df093143c6059938912fa135c8785121880e1262887c83b10861f9c402922ca2171b442df86b9220b20c491b50f38daa4b2a878c49921cb101c2f750d3846a04ac0f34eab8d9a20ec3c187e71d55434614185f28fcb3fdc3f28e24a1774bd436750b3a42a3b6a840c1e7077d41de1e39062a0e720ec367472f90421ec441d90530e5e1b2281ec1c91db540ee12782029c97497c2974e4587c21fd47fb8cb29c2f385c72585ab1c893f760a1813f13113f2e7e58c889f9f18b441d49d394d6274c6454f938aa23dd4367883b108a1fdc3d6906314f23fdc5404f75998a334462f8cb5085616547eb4f6f997632b42878f929d8b330c2878f6e92f725ec4bc4d3981fa1c3a641ca490286389a4eac68f097d274e12792bd19051ea63d483f092fb1a2425f497b92f606f469c897d13a63f2c4ea4ec38a1a3dd24bdc1bd1a723b0c4bd89bda54e35c24bcc1bd0aaa34e44de8ec512f11ffe3fa87fe9f97093c95e4fc5803e0a927b6c50d1ed935666ac81c49f7f41343674fb3a09a16d27cec42b0c013e4e6668f75150d3dbe54781431edd3dd60a18f6c9ee343cc8314f6f9966334c7b6c6bb210132765368c1d193a321483186bb0f5348343d44f6b986633345d68f3d150d09d613a8ffe9e9f334c5d98a8f069a050c7798ffe9e9b019c030891b1e4e256279ec24f1e5f48a47ff4f29853a17ca793c5010c6e11b2788d05306cd3c2611680e69e0b016c85d4e2b84962702713ce271c1a16ac715490f817e243a434c06300c206fc4348e429db7093c0fe4ec58286390a75ec4611d793b0e0a1824f1c193af622a86289d6f04940ae4eb581fa423273fc6d10ca639fa721ce151c8616ac7234eab8a5a3aa635283669d231b5490d4ce9907a1cfa673c1431cfa33a467385ab19c939fe2dd924a9cfb050c9324e7ba1e21b3a060c24f018139e611682628e93088c3a4471584461c523c9c6d50f2539de07b93589ce7022499e4e67845247d272cc31d23f9394e18991449a97194c6a54d478d76351a23bc4ed08ed027e01f809e9a5f34bc7ec4e51844a4cea71fc4d3256938f607891849c770ca49574e37823a442a71ac0f123790b9618e82e490af03e442b485589962152428c31f10a1213e02f884e86fb09f41be4d0189863402509c2391425341601e8d04832b08bc0ca45e98ca617a2717c12b269d38b611f91249c4b161c9364e2182124392426c05b109920be075882e9273182c49c48c38cba230a70ec0492655367611c91e09127367405b47738112023444988790ee6223a700d24d092937e60d0903c8dc317f43704de583be15e26efc1df1baf15dc6d0c6b30785367e045808d2431367600f804f249a125a0ffc6dd0e8607fa6c8c2950601363e0ef8d1a9b0f1fd42b5481f84ee0b223b9d217052a1dcc40f4d7f901617926bec28d0cb649ba6bcc02d00360a921bec37d0599359e13b82cc9ac717242f84d6181ea1b826afc6b3073d356e84a80749ab3060c8cb81c68fb70bb48ac46e18fb61b826aac23f0b49353e138932e9a9b014c0ae4d4b883617a26a3c50d0a9934e66ff8d7088ef113423b4d298d8a171c3124d1d9b3634747ec4d25834a118c9a54d2384d60c8415d4d1f81fe479268dc5190aed344e11c815e9a13161483b4d038ba600ca680c3f7093a11ea67fc60f2689284e270938a93fb1754244864a93e327c41458291142527c64f8829513f90e5e08682648723025403183970722420c35a84070065338611d83e492731aa43579083114f0c9c165486f82124d6a42fc6590bc517e635c85b9263a1b22291c34d20250ab632c901082c717f48ba40bf80c60ab405f81630a46112c73c452380c60184693416380c6018405f8163055a148c2fc8e2d1a3d17e603185f91c5a1a2472c45f9889a018c7168e528a4702fc15685f90896018c73d85228bf3018405f80630bf2346c69245f980c2018c3448d288a47018c453844b089a39da214c4491b29109e2c0850f0a550d0e1358938817f058c05f83ae856b1bc436740c1a52616d205fc5230686058c0dc81870182045c156844701be0334032806100ae10a42fc8ce119fe348c10d8509093612d405f8d4b1abe33ec18a80f903ee34243828426817f111c06f80cd0a1212d424d821b022e018402b83f5008a0ad406380bf09a6109c3828d051a02) (ReplayFast.packedGroup 6 0x20746ef8a70903b1f6460f87d9126a11c440e5071878e41c281ec58b1041207664f8b3b19421b4432b858b049e1b743f187b126021eb43c5881d107a1a541f8864705da3fea3ecc9350fb2377c81e8a1915222a3c2c386d10cae4e7636e87b1273a1e2c41e91a305063fea997c6c5073d40f649a8143207a163c61b8b230da2195c41a87ed25eb3894613503d926a4e3c5ac824f0286334c2c786d10cae1b7441a87430fda07f481e852c96431ac42f7425d821a0d24070825c8fb32c846698b210fb224d46668ddf142e0a542c38e0a96431f645908ddf151d39f697a8ffe9baf0a549974b218fb22c8432986d116f7161c73d4b219bbe2a1a48bc5871d551f663ec938f19a51f6649a87d9271e245c9d186d10b1e194c36e87430f62202c82981431bae2c840e482951cfa17a41b48097082e0d3425f850116f5245e241809527461b442c786530dba1d0c3d8880b06b2050c6eb8b2113a60ef40e4829507b239f42f48097082e12fc2808505122e039a9d1c1430da2163c5a786570f621fa47128caaa743194c397538f8b1e4e0a52dc24307e11f666ef87d90b0e296c2c587d99bbe1f6453887d9193e1f6449a86d118ce2cec32a80990dba1d0c9c78c1ea73f014405d5393866a1a423eccddf27262a3c49a8ddf272625ec3ec93850926135c271908515221b4450c8657273b2a2c9ccc6b90d951f6649a8ddf27261f6450b86d108e229942588a848fb3377c3ec5397852a4d3e1a683648fb31b449a744b18836195441a87b11cfe1f6440584b105e2352a9c9d3932706334a999c4052665257e4af86dca72724d43689383190219545ac80991cfa07246eb50858c62468c31486911a52421281ec50b039215da590cdd7207a2c82597c653165d4e16018801f27094e3e6eb81c92421498693086dc96634e3c32d865916614e3e5a6865d18e92cbe32b8655165d4e3641a87d909614e162038d3aa707050c7554935926a375c0ef93758b0e162c538537180a202da9b7c5870b16296e2c48a5a984b093c89d4935984a327c6ef8c2514e224d46128c1f0da2319c32a93618dba4d7e3c587ad049e0fbc1f8834b066a4cf41b2535d849e0fc29adc29115e14d5e1488ac8a6730cd418352d98caa194c6074eaba5b23aaa612cddf26b624d46ef8c2515221b4491a86cb0d7629e291ac65514cd30963688935267248d46088655028620d43f68e25184948d63688143246a304a99cc6d1049e4ce40a18c810caa4d5c36e43ef8e861eb412783c3077a07241e3921107de025c19a830aa6b7334c5479339186d4d5e3d687431db6080c0e4809707820c2c1e39356a6b319543298c76a6734ce419a933d25e14d5e19a83eea69f39ec32a865314c148d632a9234a67b0a0c183533b8aa23c7299cc14325b2404a978c14325b24a4a90dc0950c6e17bc2fa8407053a00ca906c5c70c6217ba8d1c5c70c6217c2809c24f0f513f2e29081e30aed3e4e26b84929edf025c187452f8f121e2c3f686dd0d3a14ba7b5c6590bf13aa6754852e92f70ffc26f849292f31acc1df49359bbe07fe49a81ff208611c4713897b078e3dac06780e313a639e411d8499005e007c203815d0be617bc31b83a70ac63dbc4bc4f6b83fe24d4713897b1ed644dc04a8f9307b24b2c2718fcb0d223d3c25f4fcb878e410c2388f6e9f270f1c8218471224a0f941a286911edf18c431b8f929ed725ec49a81ff1c4e3dac358835906c23ca489283e5030a0574068834504c60c2c3488637074e38744bc4f6b9c4e0f0c906900103ce486c75b802f0256126407284e307ca12fc7a783070d2218dc2f68e1d0d6a0e144bc4f4f8d16433c2fa497b926a389c0ff8471077a0f04358835906c248340f3921b1d6e08d425f85ef0c6e0e9c70e855112f53b160f391a294d7194c410493583fe11c449a8a6a993b0d34288901294d7307c6488fcb14e124d649a8e7903fe038c24c8e27005e007c0ae8471193a29aa73cc22d04620f0264ec9d3097e025c64e83c7046e0f0c1a58f6b0da216ec329883510421fec41d8e790a1e3fdc8099265196939e65d48fff198932764e983c103923272673cc2b1fee309a64ec6d11ede194c673883510421fec41d9209144e3ffc53f4a6b9e9e274e1ac83db077924d60ff893507820f0c1af835907ca03941a284991f8a0c1a49ac1ff08e2072490681e724363adc1b083bd078e24d464e86d1183e29ac32989d294d71b743d68a47a0c629c249ac471005e126427e802d1d8a1b445238935066a0a94186809714d640641f586530f4e29ec3fb9208948f1b44152830d012e30cc329883519ce1fec9048a4694d7093c9088e7907dd24d66bc8306910f0ef4434c23703cd07fe0ff8e27012a121c2418dd703c6078431f806100ce3c9c00b8eb704ce1544434463fa2564cac14d830683ff375c0f081e30392120c243863f193e1b4453588ff110e4bc449a824f012e194c0ff4a6b812a44ac9958307061609e41418097077a0f1c7058a6b1832418c9088e798e7a1e9a31fcdd70c7e005c75b92f1096a39e2978c01700464bc273cc26700ce018400b802310d2154415283070d1611b2713c4b51c2f1a3c1854a8d874e06f231fc0950906375c0f081e30ae60724243912b25964cac183830b01a209e41418d4d012e12d473c83bd07b20cc41d3827b0d6e2a3431f8a871c17)) (q (ReplayFast.packedGroup 6 0x73c3b9888d1b1e2a42446c58b039e363c4468773120e4d6c61c85190aee072443bc65310ed241e3b98ccc90ef1b4441a824f0e824eec0fe4773911a241c36d81cf1b1e47d43b985190aee297444983b108e24b2c83985bb0a3220243c1881920d245f43228289052a0a5c18f8877141643f43b49319081a14ec372813706a60d9a96cc5bf26014b2e6c78a86a3eb162c48350698a3230c252ec58b14c216ec52e4c318f062a169dd836a94bb1b6c2c48a5d0d764f12483c88d120d255632993a6920f1b4473d86531207195c5a848958da239ea449d1f50a0214ec02784be911b073c28c857703c2363c04a88930906223448186db0b162a1444a85bb22560c1c141853b026e4bb41b54903911a224c2418487039e14642bb81e103923f2c6c78095120630c448392d8920702544818a85112a4b62481c6d1012a240c32993609207093c4aa912b26560c2c1af8097077a48441e3874120d1223644981cf0a3215dc7e58d8f12061b6c241848703c2146404a858b110644ac995888d060e16ec9654883802e02fc8fa8882a5970a0c13d86b72021240e4498483039e14642bb81e11b1e4f3452889030ca602544849357259648e61ac83d90779240e0e48095120644ac18580970a7604dc91c86cea79b363c9e693d2911b0254446912b26564b2c183835f05060ef41ec8e7d14514f4e3688a8727a3194c73d53cf907a1b3a9e6d35f108a1b3a96cd12b060e0a0c7054893839e14642bb81c91b1e224c9e492d918714f262c5858914c94b6628c8a9126b21b4441a87411db604dc09e8537018232044f784f30a9e317a449c1cf1b1e224c9e48a4127924b649ab53cb8a9e14da9abc6d118662ddc3d8834d20a64d5c1b253c9839e363c9e193c894c316242c58a60a793073c6c786d11cfe1ec441e86dd26be3ffc51853c79ffe2eb2520c5890b162902449cd8f1126304c5288c330b224d5c70548939b1e224a9e2d14b13f1224e44993c38b12162c5334e018b1231e2449ce7f06b21b443d8882120a61e9c1de83c707d60cd4183830b0506224c1b580d3026e38029e0cedb277704dc29d41ff80a614ea0e7c1cf03fe327a9dbcc910b06319a64ec6550ca631825c8c57f17212cde2bf8b3694d315fc2c58a688fb315fc64e46f18de21b220ffc7d9276e07fc1d0c4d70932101c1d041ff8fb2073c9db93bb19421b440e787d9208632442bf81ff270a2cec24c865709c642149cc8c9aa777410c24a84d709c6421465086d11922319c64d857f0caa4e629dbc1cf0fb24edc64884710afe4eea9dfc09501ca038c240803307ca4ef61b083bca777194c36893b9906a1fec7fb8c88a53b194c94e9318a76f073c64b4a5b866a296a9dac511190d4ece32d8820a75b32c47fb8cc0952f143465248a5852a0a4454b47e58b02163463741cf839e1f943ec88a520864eb49c28497093213f427190850b0e11c46618cd3151e333c61b86b91d561b3409b883b108a1fdc3d692090392083c91183c0a75b332c8bac58719862d5c66986d30cb64eb2452c7d9039e161c89b904322ea07fc24a849709ae138c018802f210a486c2c38cc319a631fc6678c5d0a1e229483c53b18d1e4e228bac7d9039e1f9466593b11986334c54785870a1e45d29d8c587198631fc369850f0cb2106c96353af882e14aa9adca1727522a1273fc6550ca631e20e7c7e50fb2073c73f935aa74307241e1535ba70a126482184e3092e13f484280e301ca1b44238858727422d646628657106a1fec9ad53a18b0e11c49d093af0da21b2c41a86b90d7a1fec5d793b124114ebe28786d108e2195c5a98b23143216fc35c8eab0d9a04dc41d87f7106248241b181c90782083c1e3824325454e863688b4b197e441632b93989cff073c36887d9226e161c0ff8497006200bc90d8e7f1902317c66286550826143c9634e7f8b0e07fc3f287d9274244120ffce7f03fd4e86368904308e2125424b84d709c6101c84285f305064e84377c6550ddd4e8663d907910761fdc7fb8c6ca20b1b443ec9043150239fc24a8c7309ae138c32a90850d961ae465f4e7f8fb243c2436c34d2209208e20d9256839f208c3f287d908e24ebc2c386d1039e33345ac8653052a1ec41f090530fea4d3c90493b11769073e28785870da20ec49d9865310da39fc9d087b107c20c7c09d883d0fea159490484d5044a073c39d87fd20f219a29d9c6d116a2195c1f086cb0fea1af49048bad276307248d053af8b0e1b446628cbb1696194c9d6c2950ddd4d6e90481c9232f46c41e0510f8a024e22411c6d10fb211c4411858703fe443c9868ccd1872331419a86530f6220841f090530f4e1fd452d9196a21f1f640ff80b3061a0a0c88786530da21bba887ccbb0a1e443a411c6d108e212542608823199a331464093590b021ec4405935b1a95208e1d8882327593fee09f8eaa90470bac32985870da239fc3d8886d20a620f418f90790cd2208c86490fd04da3fea9d6ccbb18f2143c80b859519594eae0e483c08fcb4e3c3ec84710fc94ea614a8e0a8fcb050c66287e519694e8636893a093a70d641e189d303cd4e9e32b8b1aa74b19546404ec583ce3b141e052d79b6e15146df4531a5ae14c29d1c29115454c0621593010d9920464088838a603210440a8600a447090c91149358b721ae4808481d869a1b0437447d98fb2) (q (ReplayFast.packedGroup 6 0x3f0c7e9844b1b293f3e24b84070be60a0c2028f4f8a76274e09b88939f9e1b3a434c5890afe31c21d0c1fd19a6073c12283a1112621a40fe8e450a76274c61b8a8f17664d7c4228ffe9127073c12283a125da41a21d0c3a103fa09144494e458b1615fc53e489388e2330c76d86d30afe39123c0c3e10fea4eb21d0c2450742073c25f920d03fa44dc238889324be4e247a788690a760c1c09b89d305060a6c9df8499080e1b1c35a834b06d21e043c587f5108a1b3c9d64893874212fc238889319a6330c659857f0d7643c276dcb570cb6332a122c1fd039e334c28c85771b1e2a3c61b81c90a324eec2c58cab2166091439f4e5b8e7e1d0c82986dd0d3e0d9a655c58b1db52c762888564917316242bf8c6e90ef05ac72d41fd83fa22e424b8405003e00bc0188495226e073c43b8b1d251614ec65580e301ca0a941868209232d32ae0a8921b0aa92c760fe88b9092a2c7424b487783fa22e443b8497270a4b2c66693a916b122e60e781fd195622e495392ed8a36126427e9388a54f32ac45c9069a712073c95392b49cff14ec6c3c1510aa922e665581cf10ee07f473f86b30a1607f443b92cb08e20f0c0e488b90da20f846c38cc49cff1b448348e7f199a194c96587b125da389c44152ed869a2ed2916c29524c139fe1d08e7f06be48b2834c35920d248b2965c57f198948f636285d30d6948b629d84bf197308241e14cab839e21dc0fe8cab10d229fc368865307c21fd43d89053197211c429d8137245a48d67fb8cb4a45b4b9c5d34e27852a0a445504cb993a614ea655c1fd10ee073c6558869199a14ec4e981371c4e12fc04b925f14fe44dc9068f4f060e0a0c14d93bf0932101c36386b506960da43c48741152240ec61c4a7f8afe162c53f4cab90ee07f43688471112632e45a7857f0cae0f843fa8ff71955485e03881928c5f1abc355862e93a70d644e981250785482e05784bea3d7082429d506989ae4ad424c8405254d39fe89b83a1270a39fc25f849906b202bc9df4e7f87424e1425f8499078602bc0ed90389747039491e4a5d8afe2e8a43bc1fd14ba125c20281cf10ee194c368888d116d30c62c48b8c911b15fc2c48c7290ef07f452e8877039e22346184ce789e616ba446c497080a14ec09b8407092a138c26b90430da2339c45b86551cfe22349068c789cff4a4c14185f31cfd339e202840719ce41a435b86b90d7a1ad47008359210a2eba834c53b026e4a4c14190690619339e2bf8589270a31ba618c497080a1b440e793c3246a22da52eca5d039e07f443b8c3119ce194c36888b707c21fd4238850b0d660f0c0e4856b19d21b2a673d20b0b76194c2bf8b4b19ce33a635d8ca699cf0a548084c318ca6073c36891eb116e21a6359851d19d221a41e149fb8afe27ea52ec1cf10ee07f452e8c3114a230cc23883a1241a12fc6158c350d7243c2618c1fd10ee30c490581fd10ee30c452e81cf0da211c46738cbb16a2195c1f087f51fee32b2673c4710742483467384bf21e2485635c86bb195d43c6834850b0d660f0c0e4922d0d9130c60e790f11c4e497c89b8095150e483425f8a8b1e9e1ae418386c905060a6c61850f191262a1a618cffd186220ea52ec1cf14ba47ac878857f1975482e7139388a3d715fc5404a5d94ba47ac2bf8c2aa3eb174c362862ea3d715fc673ccbb16960e8490684bf197e1ae483486b3077a0f1c6738ae48c5f0b1431750698a7604dc10486cd078620ec1a5932099cf0cec3784a5d912615fc53d4877839e29740fe858b0da2194c41a87fb08e2339c32986d10dba1eb40f79063078e33a49d5887699d31acc28d851d24160f1252ec1fd14ba125424b81ef163b038c072802f1d8929760e78471163a162c6748a5c9e9b35e47624f118d620ef2674ce2724be07bc89b8095241a12fc04b8f4f060e0a0c14d8ffd0a7604dc1b587890f161d044228203049e41a258ec1ef0b1611c44498a5da42e30ca449c3a1270a12fc24c80e501a6038c05a801b1d89220e82993bb06d118fe09b92e683fb073c28c85770392363c0fe863f27922a4461c86d127821d0c9d286dc8ee70264908463f839e14646c785771126120c24381fd0ee63f2c04a888323f618fa441c8831b1e30e454885190a7604dc2bb81c90da23b6c3a186dd1173195c5ac48839b1e162c54841fd8ee6073c28c85771f96363c04a81fd1172121c24188830a3214ec09b920d1b1e162c58e883b14ba1b3258ec78306d62864483c28b1405220e28c863f0b16220a45cc1cf1b1e4f0a0fec6d103fa22e231fc1e10c7d22e60e78519116f14ec09b872e848b1a6478841fd8ee6073c483920d0a3214ec09b8d8f0aee224c241849b03c2072404a865719d23d345048b13116e22e458e907910762104421873d0f8e201410081fd012e03b412284bf09da141458c85af01ce1664228831123d53d360e785191b1e15dc4498483090e07847e5809511fa18fa674c657039e14646c78577120e1dcc906853b026e07247a68a190cae2d4c76d8ce920f13d360e785190aee120c24385d903c23f2c04a8f4d0c7d241e3b98907039e363c91a86d12739297635c8a8a920f073c28c85770ee60724368890714ba483436887b1107a41a683c8c3494bb20d43a085192781241e32a8c130caa073c906888d0a3215dc0e492152781223635c8c7a8ee7) (ReplayFast.packedGroup 6 0xd641a586b30a7604dc7e788c88fb3073c15385e90d66507c5aa928b1dc633042bf9422839f17a41ac81cf054e3f3c3ec8ee316ae4a9c32d922d17651f662c38b971bae2ce2153c2a70bd20d6477187d90afe4ea45d28b4a8fb33b8c15386530bd20d641a59403168e194c3688b30854f16ec32986d10bd20d641538b0516821b0c48a87d916910a9e0e786530da217a41ac835f06961acc3fd829511061ec42bf8ee3194a2e9c91882a70a7605444f1940b075221da771c9150bd1101620285e49a07174468145e99dc617a48079420a833196ca11500f8afe506c5ab4ee38bd25084329857f0da63b6c32994189db747945a14b478da6479490d8afc967b03ec3874a9b9dc617922f4d4210ff617a49b08edb201e2d1c59e85bb0d76452c54d500f8ff617a49b08edb28420a546618ca70b761aec8084ba58cb60a5480793a91bae2e92a01d3a92836500c3655423852a1ec4542d05315095086a1083c3039215fc369941f07c21fd48808cb4a843073c9b08cc4a7df194c80753a98d761af45ce51758c6a155276dc6531db517a60e79421254e17a48ba865316f517a6a078b3b2752327a0e7c1cf09631fec66641cf96b232842c3941f25161b743c581cf06b24e5c5da41cf99a63284a11941f2516161c3f1880d07c21fd46628295096217a4640841718be0f0c0e493ef0b26073aa11d421122b1acc48a542183be0f0aa0fc65b0ca62d52a0ec2532275506e32d9419852a4faaa0bc7af0e053b8e4068ee2a5bf03f418c908c90db1af4436500f8d92403c96f54158fe220e2258c6d10961504e1ac83bca82302bc10a518b869a462a9d1c2952745503e2c3857f192150360e4820ea81749ec0c0940986c20f0a806c28b06764032258c47509612e462c38b90966f161c59b52eb85224baa48ac1df122a48eaa03c417084d50168ee8830a5d74d3c97592dea8071b4c3688b469fd73fac96f54018da61b4465b53ff8332067c107519189c64ccc24c44fb89f64642598c29526052cbe5978b30a7fb100c2224d4b8da240d46a5520f8d76483a9fdc0e30a114fe60978180a7ef138424a53f58fea159a9f6c25325f54f1636986d118e14e961458ae49913440463693ed191148d69ea857aa44306e491047fba78a48d43fd528b8da2334a91ac1df1bbe0f0c359857b270a47ae2708492a0131aec83f904a9667104c825486983924a2a3fdd3c50ff621a46624b29869a417a434c86921a24e9459992348ff74f143fd8b288ed309b4372876921f92ca643490d123d64a9c73d47fba78a1fec5944b898dbe1ecc21047fb90d243443699009171220d490d93f50ff62ecc23a8ff717412e263698b88a7eb1b4c90d8b8ca0134fd48f083590a1e1b4c41a87fb07860724880900919654fd68f083590da620d43fd83c30392440463653b9869a0dda594d3f510d22ca436990d1193e11d49dc53f590d2319a9dbc25307e143462c393b68fd7143c23a87d7882613cc29584af0fae1faa5c4cb890d7a43425c4cb890cba195458150d18a1e0d34366883b0f0620c41b285b721a12e265c4865715f14fce85186e6a7e3104c213504fa09e1b32594cb290cba195459c4b2998c6195c59453ef8a1e20a205cc20f0426040405c53ed8a1e4022941c5c725054a9e36892a6a7d748743c583650d3e1a6436551eba3d6195432b8b2c991b1b4c3688c8c972b1af435c8b94a7d3173414f53e7869a1af41ba53e586760faa9e2d3c51bbe077c97693e38b4e4f8626d8483096d4f7e7f48eed0b563fb29eed3bf07794f16434859f278a073e0e79152a7b71af435c8baea78b167c9e253d982fe0e6269dc031003e172c69d53c590d2073c25e84b7012202bc34485ef0b9a172c8fe93c4a7af39fc29a53d589c2169a9e9d3a7077e08c410753cd81260f0296ac0cb01aa099496a53c5a77e4f0601981db07854efe1af836100654eb6049809104254eae3668b6f8d7a1aec5b753a7841e084c0808264a74b1b4c3688cc0a43b211490e539d8b1215fc5c1524ba49612f2434c86926c314646c781df122b15ec27092ed0b4d21a698c8869122a47868f086550cae2cd28f0cb570cba31fa434c86923c2223466286d3246b320466983e108ea1fd491a51e1a632245245bc59523c23fda434c8690da24c6448a888d1cf521a698c92a7241a22dc43450c580b64312599d3610caa195c599536196aa197463e535f82a24d6e2a7853c9be73e847c684a51be547ae5a3865d18e1477628586a52385245625b84bd0d1217bc35786b123d60f0a434c91510d21b2a48ac4b7097a1404048891523b94d5e1458364a65718ac31384e70879477625b91dd0d122c828eec4b7097a1a2405785ef0bea1abc35483c303b6477298cc24509c2284c2d292ed847e0f02972c1371191470e8e1853aa59707242b552a78da6330a3b8c7b10fc6414c3b883690602025c972528b8486083a92fc28b269d486e35e86caa26f2084878c7a707e142ce1278e5b040541a617a836a9fa7162c2c48a629f9f1af45d94fc38a7604dc39748b78d72333a397c72f0d261a7c4644781a02220ec3518d2a880b1a647f543a1809e02d2122c245074207f47e1840510d211c46648cc118fa19643698780880b3f0c1d081fd048a330c0fe824510d2125c20281cf0da631fc6658659116d3f0e12283a103fa073c7e78cd29b2b))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc946456da3420e9a259cb55015a029c059920d012217bc2fa86b10b96173418283c303b640e21eec68903320e541ee85f30d62172c2e68551015a024425991fb278112ce0568e1d096626f465c8ed10ada35c2259ce1d01220ebc1d384b3026e05240198917121d12cea2681bf00c600ca1eec199072a48342a88e1d09660f746b88ed1137a15b60e38e29031e272a259c3051c3a082425983c30d9e0d641d38d671ae226f47b28f1d05ae2b2a259c83b0f060a0c09b820907860d2c1b443dd875e0e9c0df835907060ef21cacb55039d0cce77c8f451aae3d0c225943484f7069c1d141d9865a0b2a0cccb5507ba12cc9068d4300a20a7c2e685ef1d2202a45d284b509061a2c9338051053e09dc13c828323fa38740f7856d03b2142c35585730aa20662120c3310cf50666a259399137a0ebc1d38241220a1b3c41d878328ce0db493983c7074606640cf942704560ccc13d8e4286673a8c1f48e9484f704648d2909b1cb109067a88f4b08923d5a0ecc2771c3a024413d8577040e0764073867d06661b1c1c2839506da1544120456da4ce09dc141856d04f6154436385a706da08cc11e8241284a04dc2a8944f2732224c6689105196a10ac7a84e9180a20a0c93193d29a8748342598b5507ba51bc2f985f50b9a1abc04891fd1a8602a4057803303ba15ec2bb84831d220d2407085a69d231abc0ee85770d521ac42a8906b0b4e513c070823d1df60b2c1d183a69a8747846a1849309c2135c2bb81c91d221b3c41d8551276a1b549ff4d4396a615d42bd859303921a243458e910882350a748d1e118024414a198e909a874e649b08e1d28a6350c85d833b069e2aea882d45516b10f76a3993f500a22d54a3784b3241a0a7c2e683dd0bdd3dd62a292b287bb014414f8279005a0a0c34484b724ce126407181ed07ba090c953940f220a15447ba944f0d9e20ec42287ad288951d660083c917690f7610783dd026e1adc2a892931ee951ce5aa84b3241a40329fac5f30b9a17d45aa946f0966483480680a927ea1a341a484b701ca44829fac6b10d5240348fe8091015e00cc34484b72242039407183e305961544a2793f5074e3bea806d40f254e2d4c8f08e7b201949cea3886cf16b22bc460093e524e6439aa38c83b108a1e0c3d683eb21ce2aec19d8b10a8df12cc69d546d890e12da882cc37164630e48828c34a88b43ec410865715dd509e7758fb507d23de25d2c689096d12cea1385c90b9a2e9405680b3012212cc64791fd006540e681c80330a120374a2244b38166509c2e4809728da0a0c259546d8bea50f63458306a84f17cc5a485ef01660a0c34493d38aa2244a647c52103ba2a5c8f5857a92274f4c4894a978aea15dc24981dd2071244e48990bb19411fae1538a97191d12ce3f584b2974b48342e585f3050617bc5a480b30d122e942a893d3869e4ed23f5d3d321a250f4662942119421fac66953d3a1a24f4a7bac59f1ee94f4e34c92a728421b2c1a79436974b02cc2a893a91942244ea1e8ba5284112ce8689421284e12ca488d429029a076c09a820f03424f4a44ec911241e244a12cc0bf1aba2272120ce691ae23d9478e88371da105e60eb83db04b205e4120546b8d8a511c35a546998ce195464f5467a1ce2f029cccc4918ba316c2c386d10cae4e6462f4ef987920b845d94d5d9aba351477c8ef0a01b51546408c3915e24034662546585165082a31c28b28c30cec17e545f86760b6aa2ec28b05b5516e14590e6a8b30e7ca2bc12f0d693bf606880cf07c53bee7b28f0105da3d1a6a1cefd1df611346a1545599a60b8460054538d9e210c402828b286616bc2798ad6a7ff50cc41053f5a7ea0e8c1d7812b27fd511e1ad9446a8a3019406e922ca89f2ceca25850d16852d4e5888b5916a6478436a9433273151360bb81bea8972c445ac8b5716a60d3c88554498cfa490aa18cb4b0b2a2d0a6aed4311ab9511e1ae8032a88b19ec3485443865e0b2a68ecd1d287b312462e8c5f187e161c32a93ea9dbb017476e5361a87a4d8461c44b3a176334c62f928b09655106129943f8b1250fa7b3cf1f1ae63d9c73588371da550fe27985b4a87b30e45e08c13186e1b542c4943b8caa1b2aa1cd425038d50de32a8bfe8967195427984b2a86b2f347fc8b7ca867161c2c48c668fd719543f5543185b20b4c6a4542f8d0a0c1a66cccd912a150b66ba8f6928570b5c79054299ffa00cc0a68536a84f42eca115425875e0e9c0bc81bea847317c2098ca0a8432f74640834f2175506e05984ba9eff3dfc7b283e91da1502e4f2859513bd35767878ef91ab9500e09381290d694fde06980e304c94fd61ae839aa28b096c8a253d984620f8a9dacbcd17ba2e945f1471584e21c525d2c4f317494ea61b2878b108a33029b0c6b9186948b603180db07c60e62807c6bb18d93f3e35d8ade9dc714842bb4dd7875e4f62660d2150d91329609b820c974b104c7e04b558b922d26326867d0bdd2d1e28785810fb107f69fb81fc93c7077c2bd491581a2033c1f246458b761912481c16b1cd121de19483e48ff71b4464f45e9883617a23ecd3f507c117a620b8c3c854f143c9da41cf8ff6073c66581cf0ff60a9c2bf85e926c232ea2f4c587039e1fec64b42a7854e1b440e787fb1206479465644b18b0e325a153c4b1039f17a415381cf0fb2) (ReplayFast.packedGroup 6 0x18c030834d1236232443d81371cae24f2546c8450f5a210c40282550b6623fe07e83f091fb045c28a854a90f7018c030854f244e099c43d81bf069a4b9246ac94702ca1adc355806300c2235447e834d151a23fc2a7922704ce41d44644a8d8d9a20ec3f3806300c238948f781371519395e9bd8a8d84862a3269fce6b26ca35ca0b2c947019a036c13286b701be019c032806300c24a3436289611212169c433887504a602fc72b8eb91dca34fc3d48165085a062c16b80f52222224a946c0cd01b6099406f83a91212169c43a82531da549de3ca9220a4e7072c880526382864b9a430c1512795217642e8d9f24762182914c34d1e8548861a783b6a3ff17cc4ac51fd8a9e496a8fdc35506e940d6276846a90bf40d442f51ef8b0e41328f3c54f24d147561418892a39f1b541a786e8a3531e0c36a834f23ba1ba2888c039256e4752882c35507920dd285ac06700ca018c362862b0d620e8a854c4530be5426e788864ca0d31884a2150558afe4af272cc2231cb140e605984bc8c8b194c3224a698b0e29a204fc0ef013d06560918194a01b0c948544f7f80b642d27adc21d23dd39de227803b00e920fe0c68e77089a184c41f80110006479a17dc04d20cd0be67ad86d705f20bec8784f5b90421ec43d3905320d20fc27abc5830f6101fe025807e9ea3050c8744b338b1a2cca7a5c73525293426684905521d13d1691486c89e8704f44644f3f86564aaa77fc24f0b1616c277dc091012a12f2697cd2f1b353be693391c7096d3bde1c286b49a3b1ac4354839c92231cd437c462b8d8a18aa1eed3bf122107b62c491e4833347f40f68199061a0a6c68e8e95053a0f72771c3c90f093a8e16583989d2b4eb4748c15125a924467fe8911006539562e6829b0be13476906819903da0c2c0cc89d503da06641858e55050640845aa868b0bde172c34785510882347273fd475187139e627e930e969317b45a44e558d1617d26ffc5cd0be51d9e0a4876685ff0b8417f4d0f9bfe34cc9b48d0e9c7b10ac65a428f851e439a4bec2ed07d507b60f6819916aa25f40e78e4323c238f473c8b589c7b47840e78e431c7a395459a4e7995e23204600828b0b1240ca71ece3d1cab162473d4e438daa1b445ff48b78afe22da71ed46515ad385636986d517e537f628d853a9bcf197432b8bd89bc319b4326497d897a12fc9c292b52496146473f47d784623bf4132427b81260f0a0f6c1ed04f6073c9458cd316b232845788c010cae161c970427ba36607b44be8c5f19422d64640827b0cba1f5c23894488faf13cc2c387d7095e1a748884ddba6821a426abc5a514262d4e11f83be83db48345a98b5503da06646ed85511ef637f41778f5a96a72d540e786cf10761e0c31881991bb607b46ab828321ce0d945ff8be317da1a7c5a94d578aa2355c79f8de705e23bfa6edc1cf289d355e6ab82ed05ea37826abcddb05de3bda69ec5870b6925f60cc897c997317242f94bfb89262b2e2e585ee83db48340f68199097a1b3c65c8d4324ce073c565883b0f0617d414192c121ce2fec2a8929e997307b40cc868d097d2d4e2c3865723c9244e34784ba83db0d246a18759066a06649068d571c2a244c92481ed048647841f887ad286648720f6c1cf04220854092813703da15d42c98b532732514c44949139a86073c1a48d57241a32e469e86cf10761e0c5a991e12732244c2c9945328424fac873858d17c5244e0e785750d5e15442f98283122538566a1920d039e4d82701c1dd1dc5355e9c28492869303941a44d438b921a2c2f74d3d8c624032693c0cf27f5345e11a817e8eb303843ac4cb9822246a2565d34123590d260698348921f010471e489d846a04ac0be47a1805a47fa12cc2591c2a345c0c68e028ee3199c3d187a08967045c0b8427ba846320212cc2591a4e063c72a42598312062c69e419984f606641ca80ad0122096414d93d70d6614647fe83c3017e47ec0e4889c86670e7c8e7839a84f7066412c827b0d664f5a12cce1d012217cc2fa86af0b96173429d815102aa053434583af0066019412c427b83320244028827b053615b45aa8333041214ec28e8ffd01b607b2199c27b060a0a6c05380b300a206649068091066617bc35785cb0a76053481c4333833209ec14d8051241a024419983df096614d48fe8ffc896715540a892210a7651447fe433380a20a0c048833323f60f767fe93d686670244660883b0f0647f4a338ffd1cfe243a13dc05103320a7c01685cd04ee17bc33e856d04f61934199427b9c3a081c10481ed0a7614f411b82350d56155413d81bc86670664028829f0ada4a9c90685cd0bde0a0c19983c709660f1c660883b0f060f72199c56d254e0a0c19991051802334c5ac8cc5069e195c2bf87708667014414f827700620a0c70e8441198220ec42287830f2a1eb4a339471121e15540a892210a76083c28586ab0486512c1cd90fb06662aea487c53d041605441d7868b1efd15b628c93d6896730046698b59198a15fc1a792be87bb51c4a33427b84f60e9a0ccc199072a12cc1ee85510ad91e163c283648adb0e54259868b0d12081c70e856d1f1635c47d289bd1eca00ec07b890f1e020b64566490f841638a41038ea50232022c02c80ad01220a6c1e183c11cf23d1c1b0835924ee4e9c84380dd030e3c74019807504e2)) (q (ReplayFast.packedGroup 6 0x11246c2544f8212512e0dd8084a88b035c06a91a107ca4f3297cc6bb25f1259e3688966a86b1b5436888f6a0b33ffc82c8ff8a84f1404a115425827a1cba478c8f111d211d447b49258b1215fc4925423812a024425c542181220c32a07c31d1efd30962c58c24a8073b1c0c68e62a5fb132c97e53ff8a22159a703c58b0daa093c89b4dcf9b9e381a060c58b0181468604991a0a7f7025432853f5812a024c9e98578a0ef1f1483b53d381b203542d35133909e44cc72853cb8da219542c88820a5d7194c97553c1805e147c6b0c57b1ac215d29dac58b14854e9e19483c3046e039a9ccc6db23dd4dee2c58a80a6d700cc0f183c0a6d3172401783610c9a46341e184e303c612429b2c09523194d86183830d020602da9a0c5cd053617ca987c35302720d9a972c3310c994b864048d2b9a561a8c2f350298ae240a296ec659080909ce135827306c94b16543829114054afe2f392bd8d460d928ffc65b23fd4ad637b8072a56702ac187529f844e12ca94ac0f71ced4a361228574a4ef04fc537525d82fa00b416843b9869e0b841dc525787924ce41f5522d814e0c3a913c13719f148661cd839f047651640bf4d138af6344c2ba51ff852a10128fdd257246d47be14884049e7f13a479f51d1891637925a9c23916a545e615991faa27b2c341488a94a223144496e4de18b9e3782862c125025215da85ec48708111b8626986e0a16b03ac03b5077843a03ec38c46c18d820acc882507589b2110a747cf031ed20b4c7904dd58b1e20826e6cdcd03ea07c46ea4dcd9b9a07dc7474e079b6e38440f98e06a0c30a441458afe9bef00e46fb5041807201d281ac2cf05960e248414f4b805a055a792c11d02e13ae6a0181569ce304740e84e578ab2079a727c60b0d6937de16c80729b970fec26584329af700d403a43b786aa0eda6b0c23903c9345e11e818299b302340458dca8f7313242698df68e1b1ee43864cd58216474263ec04d0bde0a92546c22f04c9271e40f804d01a242724b5d3a7045e083a4b0c12b1a2d2566025904092a3041c132494789be0ffc222493d801a004c83049399272271c1258a509273094c1278988923724e496085f29223135426485ae8cd71354335478180b601741bc44058f021a5420247818f021b223bcc0f50ef201da484c59524b923e626184f891cb162c97d48d5a58a1a543498c82880f1abc2bb857b080e47aa466c48f0ae922c614990e69133161441048758b2239ea433c5fd1f35217618a8d608eff332432c8c7c8e2708b4049810f2179152e02c8712895b420c166437d81fa0d0427c87e10efd099e01b811903e203cc0e8891100e909661be844527fa00c41c482cc82cb042c030823f2279037e26583fb0861037608c821903a103361149178817f49dc3d34063a1d21fbc712405781ea01da012c5930b61005e06f8025002e25ac4a380cd200621143d6883b0f0602fc35d806500c6015c0b28187036606e4472891b116225842a78909127a161c9c1889901ba0d649b183a319b225441e38a8d23de0fac123833911a9037605f891b01ba036c1f188f9216a439c319829112b10596012896b128e0ebc066405781be009400b896b128e03341d780cd037206cc0c3900310761e0c05f80dd01b60194031805710ce239448d88b10a9e242449e8587270622640b28cd926c60f8c47c83a321ce1ac4141829123fd0596801883b0fce38940a2813b0a1a161c421880510721fc442087610d762a348f785af0a96152412384c5109a10b47bf872505620ce4371828505b5037e1b6802512d6251c1d380cd819a2394801883b0f061aec032806300c20d34484934f11920a0c09b8e4f10ea06f412187a9066a357445840cd81ba0194031922d06b20e7a00bc01700c6018406681bf048625ac05f891b128e019c03086bb2006210c40280df19b2496c0b2893c81bf16c48f7857f127a496c4a840cd81b60334031806110ea099412c4017804a008400b813704ce12b443a815712d6251c06f80db0b4e018c35d8891200623e44218d8f100a33644a8936b1d0e15fc0c685b0895b251c09b806500c6054444c896b0d762324801834b069a211447287ad074641dc4844267928e04dc49e8e250fda210c4a3900312d500964b58025121105962c390350b6900960b28cd902ca00941278266804b0594012858b02ca099e35b86cd10761e0c2c98899119a22c2012c6b70d9a21143d683f1108620142da80fd00ae0fb418b822b098e1aac2c9883b0e7a1e5442e88070dee15dc0e48575017e037c03080250e1e126c2498d7b04ce22649088cab027a00f4256807519aa1b2a6bdc63b0d56164c91d86b70d9a21143d683ed07e20c5c11584c701fa015c41d873d0f2a2174064879d0f0635ec1e488f89af7164c18b822b07ae2334873911f24312176909885c90f71624410416582ca037c06d894710f6169c484836d0d6e1b3442287ad00ca018c0308e5707da0fac12183351ece0e147928d7b106e39c272bc6b70d9a210c4028eff11322a341b688390fe220ec3c18187116223344a88511241e152c11090a111aa1c941e58f4a919b1aa4355923b11f2439ca2d8283052223344ac943d0be123563668843100a20e43f8883b0fee15fc288920f1fee16bc2a5808b0986431243dc8e511aa1adc3668843100a3bfc05f81650d56) (q (ReplayFast.packedGroup 6 0x53961c394e4aa07134c26484cf1b6e36ec6dc950188aa40c2a75c18d1b4e016ca7580f501ee36bc6dd868d1b8153fe2a28434a9d708c46d98325046636fc26a822d1b4a022c10b80e101921c643ce87a30cd217dc167836d29d339646d6485986da36b418f808d01c20b2413b8da9003a0b3c0678db129d233d442c8dc109a6185c6db50419b8233d40798db3042e038402c94eb06da207c1678da91b5a185c30882d91b6e370c6d784d3296e1bec820844d29fb1a346dd54eb9b8233d40798db301c653ac6d482d91b5e36c43408dc329f636dc30b8258a9f7085c19284d329f615146df82391b4a4a440458f7ea9f74e3478254eb9b8233d407980e126864ae46db85f70c22370c26994eaa9f3430c6d254f7863e36b2a7ac36d059153ce30b8dc09a17368c2a28dbf058a0cb411f83e4804753646d682771b5200c4014802328e236dc2a28dbf09d240ac11f8d0b22aa52c408954f18c4251c2a77c31f1b860c4c6d794d91a1553b60c3816f1b7a086c0dc8da6a9d747a46da54e9a13a06ec6de54e7a96e36b2a32d4651b795396164802d0301538e2338dbca9830074165485b862a53820b2c32d021652746d3821b298202040b28db5003a36fc1fa82cb0a8a17dc42d8172a9c31a046d752bba97e36ba891c5f71b5a0c9c6d7832f1b86016c18891232575537e1d981d4801f089c02d837126ce433486d8757001e0b029b3c00900164d9a99ac2c10e524cd254cc30905da0b6454c54dd87d2201c3a290eb0f3e0db41c383d322d2368c1d88da5031a3dfc86e81152971536e10d821d0727368c1c98db2a9b318446e054d586260bb41a05457825a515a685c1111b76534c074810919ea04446dd810d1b4e342c6d580d129b236dca6a82caa9b304346d3810919ea04446dd80e901a6033c41f854529af169c6df54d58062034c22254d389861314a68cdb9128e36da685c08d031a086c18d82d51a1621643ad836d098e13246d98dbf1c5a370aa67c187031a53360be8da2a94b0c4c176916b21f91ee62a294a4833b08a4112821f1b4636946d3819d0f7233d2a65cdbb299311546de54c7847e169aa62cdb1214a36a2a61c45d1b79530600c8095019636e46e0808108ca36ec22f925d1b6d52fe3408dc0a97b018408480e6a9770ec4a5cc1ef03c952de046831d219952d60cf8db0a9670c6c6d654b189ba169a8e4d299098a131c6db91c91b7d406e1ff901aa95f0b546d883871b5552b601d8db4a95736c41c38da2a89f085c10d82191b4636940d2812b02fd4976a27925d1b5d513e6de8467289e36c2a54c6811b85497692e948d8b5636fa92ed25d043608646d18da51f822582a3dd48d2089497688e805f011e130c07d87110f9a36f4a468467010a36d406780d3239a340288ec3131b591ee6a4c805f1b5e03f416c803900ee1bdc84f911d1b560c54135948b0576370c1b684e909c636fc6dc92b1045208943dc8da2a23b52646d780fd05b200e403b86ff0efa1bdc3dd84c1223a17dca538dc309d2138c6df8db9011e037c2a28da31b7a068492e8961072636946d9822328f5529e6d782d901fa0c641a082ed1b59447688e8db909c6199c6e154a5830a368aa51c01d006236f422e94a1887a034c040548789a2521c6df549f81ee01daa4ecdbd036e526e1d78db0a93311246da515785da455a412c60d1b5609dc07e88250f7e1ff4269805f0cce17dc95c8dad065a4aec6d982271b460b34670c3871b61199e22684d31066447421a86671b72166c6708dbea92f0e046d85495a06236da68cc08d1a31524610b821f256b472c6df42bf857e401c84f8001256949ee085927b088e158a93dc32309a617f4a49949124f5524e16982d71b8236a467a860d218236ea306cdc1291633d46d8860d1b7952462fe84d30f7e1d5c219801302c5523e6de948d837636c2a45c0fd06460b5c22686e0a91319fc6e05487899613146dc8dbb012a05929c6c08d1b59424e000800b2125472611984e50b4d030e24d80c31b66088c5098da48187138405e80c3042e09041f1863b076213e46d691c90fb933865098da5044608846d98da3065a0e4c6704667801a0c6407e84c500be1c6438787a30cce16241fd83f519b619549c6527b904a19a285bc3f51b6941de6d88e21834e36f23dcd27b1b4901f66e08e21088e36d422f84651b6e1ee42fe83f5216e01f2710c1091f82021203ecdb502120234191805d0bfa214426983f506da01f46d38db11c42068c6d98085088e119421990771b753f060d18db09b2717f41fa84d3086d18360dd90448c0f18343034d819b2636042268fc09b2711242258d92a8ff1b44a3f54858cb6196459a5483975a30cc1e48bf8a9032c8c58383c91621437607990dc93b73f744ed499b933604f409f8a0e9337266c0a18972a8ff1b4c36a8bee9ec73d8c6b5547da53638ca720d47d1c8212946dd547d895612746dc547b862e152a3efc0f70fbe23e28dcc4c5237151e627390690c4200c42225477822e3dfaa07c08d281d51d626a8806a59303ac964547387ee127447c86430fba1f3423e48f9893a23e2a38c4e7088943de87b84f8a8df3c0c79082d51ae9519e1e18237077925c64b88253049627da4b8c98f049e25c22d2c5a527ea039aa32c1bb19a951665f68ba10792309aa2ac8a51585514e32e8300a8a31b545e64d85889a) (ReplayFast.packedGroup 6 0x68486b4435a93a369c92e8db909c2025400684351b5e042489486811b5617f46e144358bee10d4a3d8da905a636c46d581bb010a020c06894c0886b52746d3944f086a4474262816500be36b43edc08d05da423221ad47b1b510ae68488d4e801b214c00684351b76008e2278db4801b10d46dd8165001a36ac01184c71b7e08f411f82390466368c6d98da51b4e0dc415c8cf5031a430c3d1c6130dfa0bca15cc4351b76008c2618db90fb636dc6de845d2061008e42982b91b4e10d46dd8165001a36ac011808b000200246d28235046e368c6d9818d1ab6453a011cdc1001a36ac3d18dc310b61e8c6e184351b760594011800d1b56085c89682d729c11e8e21a8dbb02ca00346d5805d042e1e8c1918309a19a1bec179ce771b690ae621a8dbb02ca008c0068dab042e5274117822d046233d46d18da5252236cc045832106e244b47bf82d70f4636bca548dc082cb03dc07d8164804717dc3ed8db7004633d4a6187db1b6e038c22140238bee1f6c6db84351b7600346d5805d042e008c55892671b72023c94d870e804700346d5832105720ac46d982f30612008a558cdbd0fb636dc42cc45b1b81215e224919a8fb710d46dd87db1b4608bc6d3823d29191f6e21a8dbb098a00346d582171b7a1f6c6d380fb10ae15146df823f047236cc6d2929106420dc40458f7f030e063467a8859131b119c6e04859819e021242bc4351b761f6c6d384c501f620fc429ccf51b7a033c6e08467289636c23edc4351b7613140068dab293a08b4119823119ea36946df8db301ee1514429471789a21c5c6db4435886a33d4a328db0886b00346d5805d042e370421a8db3046208ec11b823f05e6369c6d18da5252236fc079808b0fb6215c6db87170d1a36bc6da831505ae00ec853471789aa13346e187171b71215e21a8db3046e3694045823f1b7e08ec6d182f31b8200346d5821709a2151476e94fe8fb7111c22b8db51b6e00ec6ad882c886b370421a94fe8e2f0ffc67f4435886a368c1178da701e608d46d2808b047a36fc6e0800d1b560b5c0068dab0642017410b867f10ae370ca3a8774886b370421a87a30cfe370a21ac00d1b56370421a82d729fd10d60068dab1b82085c3ad80f529fd0c2684a807a85e708c411d8da7031a368a13ecdbf09a236dc2668db9299240c20b9c0f901ea05966d3949d19e9008e118823b046e369ca7c8da2801b008c0068cf519c210d2006c02301c200340c394e51b610036a568023045e369c0798059047a36fc11d8db3001a085c07080730dfe1bec3be8165059209dc6d68da90fb652dc6d784d5098e370c3438dba82cb3384011c023019e3704a69816482e3525c6d94165886a05c46e18da3019e03840b98db702ca17dc165801d29c602020b9c0e12946036e30b82ca804705c46e18da319ea1e8c01180da82e35364067801d02e605c46d18023804636f20b8c2771b5a09f40068da7045a08c46d283c51b660ecca5f8dad1b5236bc18482ed1529036e6d382311b6608cc6df822d1b4a038406d82cb059253642fb836d1b86428439587fd2019036e6d382311b6608b46d2800d01c6038406d80d519b609f413b8da91b5a0f141d9898d228a27d4558858b04061d0c3a086dd0f560bcc54a91850611008e67a800d01e6063438b8dc329b209dc6d48dad007201cc37b86ff0e461df40118db30fb64aea011c217046e008c94881708e2f33d40c680f3001a085ca8188590e2e000400194ea8e2f0634006885901e6085c38b807300124b0a38bc7a300b2003410b80f310b2449c8538da5064a08dc6d94435819e038438b82c8801b033c07084351b46410400690b7059200747e0cfc1213942de21a94aaa08310d46d180cf01c2061c8208cf5213a007467082c8a08310d46d180e10f46370c6d890b7070e207a21ac0e129f60db48208cf5001a1e8c0c680711b86369c85b822d046609dc95c92911b7e41a42fb8db7019a1514268872d0f8a10d2a7dc0cf01c20b2400e827729f6061c84e8cf50f4642dc6e154fb81c20b2400e80cf02e60032820d0410bee033c6e086110c2e370c6db816529a7061ca71808482cb134c6da836d293a369ca698dbb08ca05946d994fb01f253fe3468daea9a7134c1fa80fb089253ec2198db30f8208dc11f8613252203346df54af809a0a942e38c7ca083033c07082cb0e2f00740b9c08129c63702006c21701c233d46e0800d25720b3c6d490b71b5a0db416c94af1b86023418f8daf1b4636c41c0868d208236ec6d394d301ee08b49488f7e801b370467a8059042e17dc30886171b8636dc269800d1b4608ec11a822f1b6636946d38325011603cc38b400d9b8218446e186171b6e134c67a94f7001a36fc11f823302e553de1d38db082e741046d3400d9b6e15146e185f7042e0db40b9872d0f8a53fc21b806f001a0044a75d4f71efd536607090c7a9b20b2a85bcda905b24aea3d1cdbd216e1e8c6d350b7830e03840c68da31b6242dca728daaa16f038c0c395051b8206346d194eb1b6e03cc10b8059047636cc19282351b4a022c86687bf218e155422390b7086553ae22d8554a18f17dc2fe90c71b6d1e8ea828dc100b208bc11682330462368c6d28dbf1b6653ac6d587a301ea03dca7ed4fd1b5d1e8e192808b042e038c38c88530f4615143348db70bee431aa82d5031b79)))) (q (q (ReplayFast.packedGroup 6 0x36e472885a885d3183467a866b0bee10ec0368da302e200bc01080270ef636ac1b88db305d202f4114821b02ce36fc6d384e51c7636b46d7827105ae0af484f86f719c10ba60368da308761dec6d583711b66183467a82e90cd617dc1b68171001a0f943efc3291b5e36b40b982d71a311deea79866a8c1b530c017801b29410ba621d836d00da368c1748dbb0992131c6e18dbf0c1a36ac39dc3711c5a36ca174c02f09820ba2394c06d1b460084013800d233e04446d9912906e236aa38ac03b02ca1f7c27c8db909364cc2335c02f229d18566da8e7719e910ee0368da300b605c401786150982139426f84d91b7e36e46dd8229011e059438c87e10876110422388f91b6910ee30a84e51b7e01b46d184c1045213646dd8165022a05c426f8db9011e36f47bf81870876155230ac02f225a10f2306c4c92586370a303c60700ed015e16b80570c0f001415d42e9a99210f2126c7291a9d060e193802d29e9058e1b682cc80fb1cec3cf876d0e6e1d5c138837105ca0aec19d916880db00bc0368dc300fa19ac6d88e21049a01b46e1832f1b56058c6d6801b01a20cac6d782e9211e0db4006818285d30b5c7e08cf482c709340368dc3065e36ac02e812b1b4a0cc46d98dad076609c41958daf02e61dec072808b02e2045401787550eae432439a90cd05d20754265863b0c2901f60368dc3025e04b4303406d8ef609340958da5011604bc09681710c1a36bc193871500da370403e86091b6d01f66d5805d09a61c440b2885b1b7501b638a8755049a18346d783271b5601740958da5065236cc6d683b304e204b41e2877b011605c4a258711109236dc2fe816300fa36c467a80f300da369c0cf89b490930934072802f08891c560958da5049a18346d783291b6636b41d983271b5609c43bd80e502e2045401790c90e6a0ba40ea863b0c8618562ac84991b7118363068dab005a04b40978dc11b620e1c16686151c9d183612680d100361c5416b949319ea36dc4248dc0868705cc2fe83431b52183493d8dba99c301ec223843c8e2b00bc38a84c909a636ec6db90a11b811c5602e81730ef609340958da5011604bc0968171005e43ac84880e51b5a09c40b187151b6d1dee12680e501a204ac6d2812f025a00bc0108027001a089410c82231b7e369c6d9902b293a38ec1968dc319ea36bc6d587151b6e522c6dd88531b791c566e08609088918666dc85f7128d09361268db3001a0f941c18db0849b04ac6d28115049a1864851871509d2138c8638dbe8e2b0934097812d0e2a181e3038dc08e2b1864851824d09f604ac6d2822319c236ac08a802f0ef637e489f8db90e2a40bc6d6855929bd44fe017824d1bf251c46db84fb025636940458171044633846d5805d0ef61c643e983fb0cf6003431d91cd08fd37e612684fb025636946708dab005e04bc3bd8619214604546df8df9218f36e472883b31b5937e66d287150fa315dc24c471580ba18ec38a8dac8ef7431c6df84d10cd751c46db4619849a13ec0958da5044633846d5805d011604bc0968171019219ac26284c31b6e36e430c89468cd700bc096812f049a04ac6d28223011605c46708dab00ba13ec06480270042003426080e70cd636fc3bd8dbb253244fc0858da71b5e456c67a466b898e13446db861929964d1227dc021004e0034074816501ce13746dd424d8256369411181150042009c0068dc309f603a40b280e71b76136426d84d71b6e36fc6dc85611b7a09343e888551b5909360b28dbb09b636fc26b8db90ac2428c0e881ef049a37e46d344fb9b864b8c0958da5011605c41118ce11b560174a2587190fa643ac3fe9091005e513c6df84fb0bfa36dc6e08947214236e46dd8561253513ee6708dab02e20034335863b1b5a353c1b684fb0305513ea25802f232636dc6d8944f1c42345aa27cce11b5617f402e812b1b4a022c0b8822321d642441b68d4f1b59512e26984cf29a14b8e6e18ce11b560174095800d0bee512c362818309f64b8c26084d529ad4b8e31d85f71b863694111808b02e24b8a863c00d0b4d13ee0958da5044633846d5805d02e236b413883b3218e0b941748db105d6190c0d18db919ea13ec68c82d50f4236a2a25c5f71b8604ac6d28223078e33846d5805d025e04b40b8801b005a1ad42e785c71b5a0f1413883b3218e0b9417482eb0c8636e427d8d19054636a41468bf889f700bc0108027001a130426484d3092636ec6db84fb2305431e0458171022a1dac86490a30e22075426984cf0ab236dc8218db899c3338486346238c3a188c35a5335805a0b2a961c02f29e1431e01682c882e34aec188802d05924aec8638dc3064a05c2863d2bb062200b486345a98b5236fa95dd4b31b554a6e6808db4a4bb08a4112821f1b4636946d3812b001a52d40bf51858062453e220912d9b82449e22d8dbca16f190c6d650a188ae460a84ac3230a8a17f499a50418992134c2678dbb1b6e36e404a88468c43089c37d805b02ca539a179c22700b605940c680070dee1bec391816f001240346e194791b6e1314a73400782ca0bca000c22700b605940008007000600e40b78da90e5a1c9c96087c50bee20cc6db86211b86403626483252199015e16b8056886b52746d38dc108ce10d4a464d938662356e00683e49563364c6da485b884a197c346862890a7) (ReplayFast.packedGroup 6 0x4cc6d5817105d236dc2fe8027255652642708e3f1b721f0c3fe90b70cc901c61748db7026636ac2fe80cd1b7e003c0c1806b00da368c0b88021004e524c0b1821b1b4e52748fb8cf5291636ea007c06b026636ac1748db700da368c0b8817500e2370c2fe800f1b660ca46d78dad292634343ae87c5156105d6072806b026636ac0668dbf05d236dc0368da3022a02f40b281731b7636bc394832b02ea370c6d6872b0bfa0ae2038c06b026636ac0368da302e204541988db31b5a089c1b8913480d704cc6d580cd1b7e0ba46db800d00d605940b981831b7636bc0728729065616846e18dad0bfa353c72484fa80d70ba46db806d1b4604cc6d580cd1b7e01f46d281150042009c035821b02da369ca4e843b19ea07546e18db90bfa0fec03891f71b76522c4198daf0f824aac30993f729da36c2038c0e522a901ae0998dab05d236dc0358db300e20ca41988daf1b5a370c04682710bfa524c9aa407180e20db40358d5b1b6501c60358db305d236dc6de80cd1b7e0084013800d0552370c9c694b1087640ac0388dbb297e10d4089406b85d236dc0368da31b7a04cc6d5805b02e204541b8938d219a1c447bf86fb0eae061c038842b085a37040358d230c0e1c646d4406b830e04cc6d5806d1b46016c08a801b055e1b8c035860d19e901c60368da302e204547bf818700b643343ab87bf026636ac1748db7200e0b04009826b1b8210cc6d480710e33411467a42a9855204cc6d580cd1b7e01f46d282e91b6e01b46d1805b02e2045401085fd0e3243347bf90070f7e1d5c0c39493058236bc009826b229a10cc6d48dbb089a411c67a4719819a36fc03e8da50042009c006808f1b7213842b8903f01cd0aa60668dbf00fa369400680e50552023c9c58db885530aa46d780d1026636ac0368da300b605c408a801b219a3dfc3ab81871b5a423c16b909d19e90aa60998dab05d236dc0368da300b605c41958dc31b5a17f404682a91a9d04ce0668dbf026636b41978dc3011a05c41938daf02e601b46d1805b065a36cc11387190fa613ec072800d0b4113ee03e8da505d236dc2ac857110aa36e2099c07d1b4a04cc017801b0042009c01682c9059651ac3058dc0887713a48aa41d589c240a20c1c021004e0034074816501ce136c6dd40cd819a36ac016818303aa05cc6d783270876095e2fb82ca849b252486d4183819a36ac0c18daf02e60db40368da3045200b41669123059103360368da3019a0dc41268db2819b095c6d782e91b6e13ec6e185fd019a01b46d182290a8a05c408a843b26ce436a126c2571b5e0ba46db84fb1b8617f4066800d19f903361748db700da368c08a83291b5a36cc1b8824d019913ee9c682571b5e0cac27d806d1b4608a41748db70a8a05c408a90db06da0dc46c98db28cd736f4306c98d010516a62fe949302c5095e0b981d5a71a01b46d18171045236c41748db70a8a045485c8e8521b5058e903893d086d01f603e82571b86058c6d5806d1b46088404582e91b6e05c408a8021004e003419584fb03aa039ca5e810d022233d46d38dbb031a13147ba8f7f1b7e0db439d41d584ae370c0368da30442022c1748db700b605c426084e309d2137438c8db91b7e36ec3e283fb0a8a5264218407d80da368c0b18dab03aa0dc46d9836d1b5e01f46ad41d59b5e01f40b18dab05d236dc0368da30042009c00681d51b6616a426084c5290e039c94c8cf5106e369a2d4cdaf02e6095c6e1806d1b46088404582e91b6e05c408a800d21b615146df834389d2169a0eac07d02e6058c6d5866b05d236dc0368da30042009c00684c1098a039c6dd810b253233d47bb8da680fb05cc12b8dc302c636ac0368da304420ba46db8171022a003407283311b6636b41b883b300fa18340ea84d10ab216a212bc1631b5601b46d1822101160ba46db81710bfa134c12b87551b5e05cc1a1875f19ea0dc43ef8db28eab095c07282e91b6e058c6d5806d1b46088408a800d065236b46d9827107660dc484a88511b7e1d5439a91cd03a9095e1748db702c636ac2fe806d1b4604540108027001a095c42480e902ca10ec0738dbb06e2136c26b8db31b7e36e48b59132909301b46d181631b561d7c1b88db304ae356a3afc2e91b6e134c0368da3044205c4045805b0e321f14875909102c636ac2fe81151efe401c1609493002609ac6d784331b52111c038902119e9095e1748db709a6058c6d585fd00da07246d182210116016c0b8811519b60db41ae81350a1610ec87587191efe436c80390910f8a151ca4982c1002609ac12b84330ebe01c416e443b85d236dc0368da3022a0084013800d01d205940738dbb09b6135c6df8e671b71058e016843b02c605cc4538dae82c7072421d8849005a216c19683271b5a36cc6d781630c19216e21d933490930ba46db806d0042009c016800d0982134c2688dc31b7e0cbc16880e706ba04d4290903e887700b421d832d0ef7525c164443b9b8210ec0b2817329f910ee6d98dc10c16184421d82e91b6e370c269806d1b460884045805b02e243ac3cf94e88cd736b4306c06d1b46022c110811502e23dfc0c3805b0e221cd48d283b303de3d6c1308da688770ba46db8dc309a601b46d182210116016c0b88115005e00b4006836d030636bc0b982c90e2203946d68735076607542ac864d0932)) (q (ReplayFast.packedGroup 6 0x5ba005c36d00ee368c6d98227002603a40b28cf5031a369c94c810d1b5e0b5c6da803b018a113c2a586f70016427c15d401380ca36dc009802109ca49746df402180ca36dc0b28cf5055200846d582d71b5a0c540b980670dee1bfc84f877d1a1a0d048ab85f705d636a4425844480cf019c6dd816519ea0aa40108dab05ae036e0628db48027019c6dd801300ca36dc15480211b560c540b28cf505ae05cc6da803b089e152c849808f0c31031601d844f293d019ea4480c500ca36dc06d806682c7086c6d3406780ce36e46e18dad0c8600846d5801305520c540b28cf505ae4ca468640db8bee41d2062c06501b5019e0328db7128e00840338ebd1b79019e0329494802736f40328db700ce0034a818dc3002636fc26384cd1b7636e422a90bf0cea499a03bc00f001a058a032c00f001a0194062807702c741dc0bf40c386da003c006818702ce5332032c0651b76030c6de800f001a52446d380cd1b4608a46df813389b64552066c1a102fd030e0108dab00ca36ec06182a9062a059467a82d702e6003c0068077030a05fc1b68187057d030e2fe80c280ef01946dd8077018752246e1406d89a201b203bc2a9004236ac6d180651b760c540b9800d09a616a42a292b480db004c6df4065804236ac0b28cf505523704a45867d1b850086154817302ca33d40328311065e370c6d680c31b7613240368db7089a01dc6d48825004217dc334402182ca33d4154817300ca36b41968db3018636ec0368db7089a01dc6d4800d1ace00846d38db1270e36f2036c06d018636ec0328dad065e370c154817302ca33d406686171b6a499c1358db8819b019419782a901864e4a036cdc1224e36dc6da816519ea0aa46d8817300ca0cbc6e18dad065a36cc22380771b52030c6dd84c901ca016421283f508d601b46b38021070e369c6d180cd0f7e10c42a291551b7d01b60b28cf500b2003c00685f7106601b43df80cd1b45030e0618dc108c236f206dd4c91b6d01de01c82d900ee1bfc3be94d481873704061912f1b6d030e0b28cf51b6a112c0618dad05520cd406d8d67153236a206dc16519ea01946d6832d1b6600846d38db11c3e36f2061c065065e370c6d6808d065a36cc18882a91b6a0fd42fb84d302e6059467a8059001e00346d88db5089610cc6de87bf00da43341138da280cb0194154817302ca33d402c800d01b636ec85f8db9011e04cc6db80c309960fec16c94891b5236c46e192b9214a207c1c383190bee36cc6d18227219a1efc219844b1b6904ce06d8dbb00ca003426c80e70056370430b8457238d030e06d8dbb00ca003423880c31b7e136c0738dad2912370c32194890c9e22aa061c0db1b760aa4007800d291236f46e180c30266087c1148da71b4606840be40c386320fec265808f02e6059467a8059001e003486687bf0186213c0c1843681870c640b9816519ea016490186f7001e00342fb92b91b5237dc0c390d71b4e030ca6740db9b820aa40b28cf501b636dc26281630bee18446e1831905720abc16c8da9104a19a2157c16519ea52b415742b982ca33d437b87bb0ccd058e06d8db705520cd40b28cf5001a4ae46d4803905b20abc37f877d294e0b2c0b1931e81b7185c06d42a9855236ba03ec07d1b4d0abe226949e85531a2c6e0427da99e369a135c4cf089e51ca0d3c2d504d600e4a4f82990ea21bfa0ced0830595060ea5587b882eb117c30b927d088505c6262844922e10596a47949a82c70cd46e184e91b7e017c0b284c104ee36a46d683130fb60394006819d026708a4115839281b7461406d40cd82ca0cb41978db31b5a370c113808d201901c66de8859231d00866d880cd1b5e0c9c18e808d0186536c079836d00ca00341c380711b4636ec0108f05281e4a44049914d108e4b5a010c111064e00342609041225200846e140cd863a023406194db01e60db402c800d1b6237041c394dd1b460334a568075026636d2066c3e90dee03343cc83b107a504ce223844b0e2e36dc6df8617231d0336007800d0dee1bf43cc874b22d24374a5c8da481870634a55407d9b6201c61b683870702368c1798db280db069c0bf406b864e1dea02bc21f2561009e009827c8043003c0148019005602546dc8dc1099636dc3078457268d004e00684c10b4d003e1748db700fa369400784d1099636fc5098db8801f01f46d2806d1b4605c408a8021004e00340668dbf00d6003c0388dc3271a13a407380131b764a648a6810b1b4e36bc67a818d1a81004e00981631b4d004e0ba800f00e2370c9c680cd1b7e060c03581331b560ba46db806d1b46016c0b88021004e527479f949919ea36bc8bd80130f861f14848870100ae059c03d401385d236dc0998dab2932009c01080711b8603346df8f3f1b5e05d4a4e8cf510ba17dc0368da302e2016c035800f03064e348bd84e900fa369401780df086236e40098571018612420bac0711b8604cc6d580cd1b7e008401381631b4e527479f8cf505ae36ba0b1c00f271a03346df818300d60ba46db806d1b4605c408a801b043620fc85c8cf5030e19aa038c0cd1b7e003c0c1806b00fa36941748db700da368c0b8811500360084013800d00e236bc8a68dbb02c6369c10d883f19ea52f408484e1213a36e40c3808f2171058e00780cd1b7e008403e8da500e236bc8a68dbb00d6) (q (ReplayFast.packedGroup 6 0x216e0758d7a90b300d485a432986524f6206ec1f101b9060e105818290ab022466c42fb80c20bea428c4e11aad213e3298fea90931b4c5bd483f89924b7a419c6591a95209635d93009047163c978481f8036323a3fec65b1b211f8e1ad923c8fbf100429d47db80a6419a3e9c2211e491f0e16682cb06da0c447bf47b98ae240ba3d1c6ab1abd01b66c0806d1f751e669be8f948efb1aa435881728ef705540a68d02859f0cb416747658eca092c1298a4c8ecb26144e1475f8b12106c8fd475d9f7e41f23adc7b10d96202c34a9316871b0e34187475782a24d6c0cc47558d5e49423a8c3c90e111d2e56585ef0d5e173429d923124f11d162dc85c317111cee1f090d9076d1cae98493be8e53116c67f4719a1da400a34dc6cb0d921a6c98e4717846643e238ac51910c11c3616282808e130d5482e46ff8b0a072c3ec466b8a1e4b6c2b38669826e5032333c58d104519961e483b703e23cba311c4dd000d01b60368fd08bcb20243f385e50db649b2168c2d10779188683c883b235220e230cd4031ad1185e76b8e6f031a35da30acc1f02862942306c0990b22402c18146078b9249440cc45f7811a438a2d4c4c91a7115be2c58a0a8a970e741cf832d033913ee7598e5d031a3522168c32d05a113e60e583b689a70a4420144c38daa0d544184457898a13e221dc041083e1c3404e44038fc61b74406878b080510d632d829510121e0c201d2bd0bc90f4e01386af24890e9602d805903210e4e2c386ca871b0c2c1504387a2be19421b8c58919cd0d06262883e84cf063c133432f827a04fc521432b8a32122c689853a8613172401342f383ca07ac11c857485d3371473a42d5880610f2164c6370be10b061e48c06857f135c24842bd899a4a5a15dc211009e083a15cc05300a2084a157c08f25f90aa602c82d7062a429a13ec27122060b92135c7b10d36178a120c2410779095e32c86551995061609281e6830704040bec04f016d05ce201844082e3175c0134167808203b40f9870903a1020e026808282cb1b5436541638522044e1a790d481b719c48cc40c78d364042062c501097d030e1488ae480fb3e0c7a483b31d4d01ee017801f02ad01de04a84e1255101ce35586b3073901c6a21864c80db36042278d8880d7111c0cc40678a1a106c2c6852a80cb48ec4f18b5327a9012e1c283e4804f122c32840239ffa14ea009c4b7097a003e08280b4801b02bc25e400b8da62d1a004c4c70456201a003c3312559001602591c0800712148f8400180020db4a7b4001800600140058dab000601dc6d18013000236cc6d694ef1b5209dc0354001802604446dd800b1b56001c03b8da302ca33d40048da7031a000c06380e900021884039400ba966000a003c0032576000c063800b1b660c5c0038dae8017000c063800a8013000c009810d000b44746d740038026000c8e4800302ca0014009802702250016001806d1b6e004c06980d1001a04448208dbb0986370c6dc83ff23023702001c009000a36ac001800ba92e01dc6d1801301d203440b28cf505920b3c8438da905b236bc6e08111021a185c6dd8da71b6e342c41f4003800a36ac0048003030e36c41c083a4800701dc6d1800302c6000c00586ff0efa1bdc3dd8009000a36ac9c680671b5e003c1c680231b6e01946d48dad002603a4a6a406580264a6406882771b6a095c0b8402380ee368c1148dbf04423694038856f0c45003e009800300161bdc3b28009000a36ac9c680671b5e03440068dad298a09b4a524003800a36ac9c680771b46004c074816519ea0164853800300723dfc6d4836d00c9001600780771b46004c0b28cf5000a06346d3929900461bdc06d402382ca33d4002800f002603a402c909f271a201c061807a800b01f46d7800f001201dc6d1801302ca33d49c680050452086c6df8da72532002c37b8701213e1f840118db72916370c716836d00f7423c6d64023802601dc6d1821b1b4e4a641148dbf04423694007816519ea008c38a8db48047004c03b8da30436369c94c8165004633d2005c01300ee368c10d8da700164a62002c07d1b5e003c03b8da3002603a4069816519ea016440390cd214e3b7437b8757000a01ec15e8447085617dc2218db680fb003c9c6806780ee368c009810d1b4e086c074816519ea0164a5690a6801f01dc6d1801301d2059467a805905ae36bc088810d1b76369c0c6821b271a201c37b8013001703a40b28614801300246d78db3000f059467a801300ee368c0868da7031a04446dd822701d201646d694b70df6001a004c00902ca33d400582d905ae003c6d482771b55002e00980e902ca33d402c80771b4636cc113938d100e1bdc004800b1b69019613b801300430344164400b82ca33d401d800a801f004c068816519ea0b5c1648daa8017004c074816519ea003c00680c500e64a6413e40099b6600246d5938d06da01dc6d18227002603a4068816519ea016440390cd0dee1d143df87270042002c6d78db5018a0b646e08da926864ae46db85f702e1008603b8da3044e004c074816519ea0164007800d1b764a640888da71b5e430c1f48f5b1b4a52ec86e400b8026059467a810d00f900261b680771b4636cc113801301d2059467a805900161d6c16b8daf022236ec1848013022236ec03b8da301d2059467a80090f46) (ReplayFast.packedGroup 6 0x1e94384496b9c920e7a3e1d27114b61f0a030c89d12d5005e00b8060938f005c4e34521802e1482111c01704451f6e00b87da9417005c5054d81802e36026c8c0171b21368e00b8da28ef7005c3bd4623802e188a3a5c0170e951cae00b872a870f005c1c34077802e01da681c0171a05036e00b80da9cef005c85f4007802e001a011c017004539d600b93a69cdf005ca354e67802e4daa730c017245d169600b85a49cb3005c9444e51802e4f72389c0170e25393e00b8f3e9c9b005c8a243dd802e0f72725c0172851392600b94469c7f005c9df4e3b802e44aa716c0172401388600b902a81cf005c0734033802e00ca61ec0171ff9272661e8ffb1391387e12483f09c2730ec3264df98b2a1c626fbc14300c507a60f485789bb3005c0599271271240e438982129b8f4b1c34b86ca9b8b11c48ce4dc18bc242ea6c9c0b32072084c23892ca99e7130c2ed842698af199c839491d802e1b4c3689451123a314c62e8cf30b92371428c8dc1231a123c9df83bd28a21b4c6298d9303be296460383c718ae317a6c9c01728a233cc3688c5d0da6314c48e8dc50b9214646e0857b091e364a6e2cc4919e61b64626819918be3db40a18a5899e71b4c6298cf30a32317c36c86d71f8533ce3688c5d0da6314c679848b1b8a1abc3284dc58da231743698c5319e62474a288017248a078424590510a0a036c32744bb802e49140f1924109160e1c327902b0a0a029425d4dc39e221942679c55119e53706993853a817702ec6dfc04f0a75278e35989e299e731646248c3f083633ca62bc6d90dae418c3d6921c8bd3311c2f48c56919b005c29088cd006536f661d86b49b77164c6d34c3b802e457a385c41b18090bc661d814314a50b963699014807f00fc178826d01361c2c1724dab8a8a36aa6cbc0b306193636a2b817e9b0b0fd420f4d4b8cb21f2a694c4f5213131f636986ca92fb112c77048a78ab212422d9c2530b65217e1e4897d1ff11f2e3698f568f8702cc18740bd817a01d23afc6590ebd1e6e32c85b910bd19ae2c0866a8e8b17043a246f587860f043588359047e449432646338a32400230ec4771b2e1f2c7ea447788ee36146c6452f8a5e0d9c34f86a51c95186e1e491790dea41e212cc34f0f06439c41882830b6e17c20baca83271e324a040c08103ea07cc7094081800207c46ec406181263c22010c04d04ee018404080d1257200840ba94ae836b3f247ec84491fd10086026827700c2020406892b90c360134030808101a24ae413b80211a520134030808101a24ae413b911880c318740b08277009a18cc6b382cb03b2034484e806123ae06ec6a5406184ee18cca218d67009a0b2c068909d054a4c440c380e501c2035c1b681d9114e18740b080610f36352c0da8c7d0b9648bc12c81151b763df47db8f5d1fb63bbc113808d01f21f0c26885a71fdd36ee23482cb0622039407085011f26169c6de8f7b1fda3bb47ec854509aa03e47824b218d76499230ec2770c3a1e6c59094af04ee01340308d67059605dc15280d7245e31f26a5cd1d18f918ce3cd863296431e6c13b8b2108c652bc13b8dbe96431e6c13b94af0c3a1e6c6dd84ff0a0209dc4538d6705960764a2180e10b4e035c0268061053e0a9463e93111a960c2c59086af0b96347468f8493035e380c09a81c91d1639846e086431d0537066598cd3241e330a6ddc79b04ee11a48348691295e4b023cdc6371b75088e505853883a7088c72c83b30f361cd40e949c78d6a1486290851f006518ce13b94ae85d337141748dc11b8d1876026909d01a24ae413b861d0c37184430d8c7c8c3b18cc0ba861c8c67271c026909d01a24ae413b86329b8312ac74046338c660a9230ec04d213a034495c82770c3a31f26dfc8a728861a42694c2771a520a926dec08d011e3d526ddc04d228d36e632884e30c9936de02882a49b6b0cd499e4db38daa3002173c27106360b9a6d8c0d3019e169a6d7c5d70c9918ce3198d289b5b148409a4dab90ae47e48ec4d0b9a1628f26d4c5951899369e122922a804300840404da59f62219c7904da387be364e9df83c29b23511c77b4d898d5e192a6c0c6371a9532ae655858b247d3326a0f8b4f0cae33226bdc28321cd35de16c83f09ad314d435785f28fdf1fbc4504d5f87e21ea43d38d5b8d324c826abc1070ac51d6e32c875a93870c4c07c85f68de71bcc4e140bf817e0fb20aec15d037d352e6a585ee93b73f744ed813d14e10576017801f02b9353e691836a9a9748bc6a0c29d0be934e6039832d0f4534b650d814316bd348e51e814317c5342e6858a5093b3276409e927693b327640a189869a33162c51a4d0d87920eda685c3c91461152e358854a99ff0d3c148884e99fb093c4724cf58b0e4ed241bce9d1d1a3a6472688371a59339e3298c7e99c3299c9c78c6699b74e3c5b64cd99476050c5f04c8f8bc2224a5c4c32116f70c747864b478fde0da2558cc97271e2a1a54ccfe11fce37ec6cc84a1259104c609881ea8a931aec28885950d9250542a446c38d862ed2505c14b02a600ca333c6590ccd188e087862284cf086413349c38b0e4eba4dac48727810bfe32b82fe931b160c88849858466099240fc02d103d25662c79224927b162c90848ab89964e0242bc4c510ad00160d8800490a708bc42940cd845e03320cbc19712b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ec3c1934f0506423a4cec99d185b0a0c73e4ac382aa0534730499d8ea206424c8c283269d240e31b85548ea3423c0cc4517833218dc8478d811caa0a74742431585ae0c52197c193242e03dc3874191875a0cbc48181910d7a1b2441d8783269e145c4f892e9133a497c4c8451785d61af4364883b0f064b9c9a78043108a1eb413089831daa3b441f88f2f0aaa0f3c22384670ef234ca0c8c32f12062b0c35e86c910761e0c9a788450f5a210c39888390f1a1e540e7903d0a2e05ac3a88253032235dc55a4ac38d7a1b2441d8783108a1eb44e0ca5b0da2380473d865518f11de616c8778931f162c73d4903a0fa1af4364883b10120484148852715b90cbe35e86c910761e0c481832f216a2702197c6bd0d9220ec3c189031012048483e829125ce0cbc4c74abd8f060d34a0249038d7a1b2441d88090f06240c55e8ac324be2c6a55ec8a50241240e35e86c910721e341d68abd158627041a68c230d7a05ac1bc80610566240c6164abd8d7a194c84f907d25d62af2481c16b120645d47364b03960620845bc91ff2081348609f8cf8936745dc1bb476da0de2a0a373ccb718ae31c22aec9391dd9149e3298fff10721b4435e834d0a4e1b2a00ad3970029156e60c9397162d145e4ce8d211365005602392590b761b4435e834d25ce0a24436878107f2046c00a86e70eda145c2ad855d0c8a45f4686831f21f942d69748a48a14f19742c684130d3942965c991ff15f50dbe28686bd06dd428e32b865515f1427e9f790958506365a1b7c5bf221610ac302836f1a8d40f659f8d2117cd198632b903c885f16fc330842f0c01424e9a98c3ca12319545064b0f9bce2c3a52fc57f14bd420e8418a1c88cb2a0c97489e680431194010461b8d72186a361c6bb0d85031e34980c6868303cc1a0508f8c6e17d24c2c10f1309207e017881ea10f161c8ac46ff8daa1bfa73ac059214d0fbe2c583ee855f017c15742a981ea0aa22d4c3190b51399e0488e74818f1b5c06346e1a79a399a191c3230dc1217616b885ca0671b5481948338b1a20ca3b9c58b0ee539469e68e508bc747fc2dd8afd15e61aec8d44061a1de01822dec40d0b7a178a715c3c9161d1d963b286531307260c1278e2a930729241298982a107094c4ba507d8d9e20ec3c186d10b761e9283bcf8f1f3611247d3506f94c61d7c5364055815e0152293c5bb253a149c37450698b1629b2833c57f26f529ee2bf858b14f5411e2c38b92a083162c502503f8aa63eaa81ad363048616c42c98dde972f2e5c57d83b916bd17462c58a828873174421c851f217940ae2c3921aa0530c1493a50238a1a21b280ac137249940468088a6d0b1a298a808c58f0b22318a805c6bb0d7a2e7a18ac3150ef1401e11b91249ffb30f47f5815700453fae2a78534841b014c1064629a1ce4d3c5b1402188b200843144b4783c22d1a7eec65918c53eee3688fbb0ff6498c5474fdb83c23f6c2bc86b316a53f6e0f0857a9917519c71d4c6188aa10223f2c7e518c2160c6454fd5a4164fa49284a2d944219545164ddb80a2376a7e0c5890b0e2dfa5d5c58b1f81288e2c3858b144527e62c4858b13f12c0e5d58aff0ca62c0a5d5c6570cb62eaa7e8c65719953f062c48a209f771b445d94b798b1628a255fc50122a649a455f4af796f2195c57b4f7b9ef60c1a6e3c58f028614c2278cfff108a1eb442188050d7a418c127858b079e0f443d485b509ee13c4846469d9b8e1a742954ea785c241626d6ce4d04292b060bb81491b592afe8218468957b2b1455e8abf1d4e2b027dbc6d115dd0c9e1658327060d3e7e77b94129047208c5284ddb816a433c6ed4f95928e12da7c4c24f287d3e1e8f582449efb349c8374f7ba6e20c2a0e1cd711c52063c76841c18386355c0e045ff959617fc2f78f778b9a282a7bac32720693d7628284fd01cd3d6e06980e304c53a9e36892f89a273a9c456487b8cb221ea5a3c5210af90e7632d87b0854700c400f82a287371b545a342c78a32344a0bdc6c507360e74163817b22713d5e2c589f0838f146435a41bf837e0e0c0e345398d5e14e27aac77b0a753cfe1e190fe9e7b013c1864f25987a39ba746ce8d0a79141e27f850701cd3c4605884b89e13095c63c4f05837206841cf4ef787b20f6c0734eef8162492a770c5351dbb146c505853c9d87167c2d382390af536de1838db706150b5626c82d49d7b08fc0734ea7a4464d8a6fcc57f1bf13a7618b908c8c1b19743064e998b1e3b0a746c1551c9536b60ee8dac9d1705340194e85829a008a679c5890b0e31825bec6d119952d1e3688bf68a5b14340a18b470a590b061608c5e876f143c67942c1876e0b045be8a591e7a301a1dbc2c116fa3a145e68c071ffe481441d824304a61e544e583b702a25032742cb7d05821af448e8bcd18b231246038fff240a161c41d82430d961e549d98659076e2c9c61f81c9042302cc1084e838b26072468d4bb78b122f0a5b4c143119119e633b867901cd0b067418b691d060b045db4e83979a0f245be4e81a1a60e8a6fac59511c9224609e88908c4316e435c86209bdf0f1c9924a538b1616245294ded81a2408a6d5cf9b1bea3eb47d38e6d1b563e3a6f4cdef1bda128424e8de89bdb3e1c2558dec9bdf37bc7cf84a51f11296e9a792e7050604dc3e147a5a3ba21b2384c3c904a6) (ReplayFast.packedGroup 6 0x1cf41a68e7d25ce1e0414180432346423c2a883a725ce17642f985271f161abc2db86a910da12b408d83f91e3a108c13987b30dbe155e90988888a83145419c936f0d7a1b44365865519c10a7e0cc92510a02423c2e6920b27120a7a293c5f31f1616dc294886c8a2b00548208e7c86731af473e8283002a1b2441d8783133a4b9a023c6bd0d9220ec3c1901525cd00560238339053206440c38ab10d7a1b2441d80150b1625d2023c04706721af414c86c9108a1eb4421880510761fdc3c188391cfa0a0c29385150caa1b6c9738137069a1b4435e8a5b24ae32745ea8c690a1a40d43748c6f0c823fda293c299008e0ce435e86c9108a1eb441d87830da21b2c6798a5b0a2b073c2a0404783de0a640c88187002b1af49f7929d008e1b2441d881924b216ec32988390f1a1e543c186d1069a4b9c14486cb10da149c3c080150a261454390437782a209ec4c58a0a82db0f440b6837686730ce435e82990d92210c402883b0aae17142a08e7d13e20dbc77f8b3f0b2616546d38b448b8b1b4435e865327de3d5c90d4557839e41f42a0c6bd0d9220e43c6883b0f0639f42a08ea70792155c54e4541a27a497c55a433985320644333907d0d7a1b2441d878325ce04dc9ad8cad18b21af4364883b0f064b9c73e804310721e341a6878105d621143d68843100a1cf43688a87261e404c33090631dfe484c19c833d05a60a141e8859906f242642a085c50dd1199e35e86c9108a1eb441d878320fa2702330d21309e1156e4a3846a86df1b4433042998cce156c481899519ea176435e86c910721fc4420881510761e0c36892e7269e208414180430cae468c1b792630272301460a8901183616fc215829910390dbe51f8a4514860dbc525499592061d3635e86c910761e0c9738e85269d0a66302851305664adc139874d0531240e35e86c91076240c4ca489589ee4262333c6bd1aee156c35e8667112a1b2441d899599ea26544bac6d114d522560c8854f0a6a2afc2858635069a442c61a46678ab606444ba889514821af4333899598324e3c52446678d9220ec368865323ca199a44ac54f24b6290436886bd0d9220ec3fb88950ca61b2a4c5c35f030b0f0ca33818492eb04dc13a455b92ea06642ad471ba3121c6a4bace6d0ab725d42ad898a92ab02cc843455b8d7a1b2441d87830da2156c60c8393269e42544aa455b8d7a1b2441d87830da2194c84f83930ab5262e4ba86d10d7a262c60c8c0f0caa0e4a4c5c6c910761b443298667072607b460446679816199c60a49758322240c0a88c2d2151240e83e8c32912b303c61192f7185121ae3688b210d9511963599093055646f41de419183222ecc0c889ed10d6064435e86c910761e0c974934f25ce27fc1418291026e275c854846490d7225443586bd0d9221143d688390f1a20ec3ca87830322240c482d34f120a155c92f8e2a920b2a7c42f8ab6920722540e748df9fba324a44ac86b0d7a1b2442287ad1086201441d87830322296c9a7918b05062254a10908f0a2e3114a208c62912b064444a48d79926064c56c48958d7a1b2441d878315de064c665486b8d7a1b2441d878303222b14435925f163d21ae0c889050d7a1b2441d878310d630bc28b918b183921ae0c88765958a0cbe35e86c9107607ee3c1819385224d3a0c8c6d10322064c4d3898b0d9e20ec422876f0f5a0cbc4ca8657067643ec73d876512ea07ec14583028ecb06440c9898b065e2654367883b0f06073ca2d89a4865f06440c989a7075a0cbc4ba886b135a0984127876490d740bc4c5432f8322064c4c5886b0da240bc4d6851720de39ec32a903d1351064e46f8191065e225448186cf108a1eb4421873110761e0c46b8a050492387c09e819306d5240e3688a930cae27ca46fc895065e064450e8aa715ea04f41458892912b0cbc0c8889491af1b3c42287ad10821d84552489591ae073c44a88df0d9e21143d688410ec2240c552c33b21f60a2c16e818f1125240e57d8d2115e5237e5528d211555225644a81cf11ae2abc36788450f5a21043b0883b0f06240c44990e715e60cec46f90fa92071b3c41c883b05060a2c8d18b0115e61ae42df91a891af2a9c57a86cf10761e0ca2d81cf16b5225644a86cf1076210442288090f061d843d688d720c2048457f833b21f60dac46fc18f05b9235e55691ff15252256553902f16e50cbe197819111ae22541d682610eca0924841419385b2064a3b2ced112063b52197c19111ae225436788450f5a210c402873116f21b6c32986550eca2ab446f88e1145216c499183f1027a16d41158317098e0cba5bcc6d11cf62de481789f3931e27ca46bc8950322287466d8aa7205e2dcc50e813d075a0984449824b1daa0a0c31b8eec912b356c46b86cf108620140c892d50a2e41bc44a865504a616d427693891ff62dfa44ac1911ab64b5428b889520df3f0481ed10f0331356e0c88d5b205e2eb26adc6cf10761b4455686530b762a6c14188211b2e162455448d78322235c81e8b730a2e2db4367813f1076356c949904185061d4281ecaa7205f16ec329829115353a16141899d826e42a22abc6bd269e1bc416993e6832326740c88e850aad24e681782448aaf30b413083ad1ad2155c49c8ed09ddb468c854934126361a2c1668d5c9ad315546b44e85832239b635e8d778d92)) (q (ReplayFast.packedGroup 6 0x210c4228b6b11b6236439e88050f5a093c77f906307e216d42c984c7155208ac18b833d019200243ce870304d6050484b893d0392346c5c181cb07ad09ae367883b0e7a224c04f820284af1b4473d86570caa237428b8af8808f00540c880471f822eac0a8924d2739011e00a804710d505b659086c8808f194c32a8b84802b011c00a816d0d7a1b2441d8783108a1eb441c878d0f2a241458f925f1589011e00a816d0d7a1b2441d8783269e0a0c1a688c9026e095c0e780470db61b64854902b20d1011e00a816d04ae1af4364834d119204dc41d8783269e0a0c0e7826b008e0b0492f82f7202627fa023c01502da095c35e86c9069a232409b883b0f064d3c14181cf0582497c023837d002a05b412b86bd0d9220ec3c1934f05060d3446481370582497c4ff437da4c62b62023c6bd002a1b2441d878302da095c1a688c9026e4d3c14181cf24360b0492f86d3008e2b82160ca15271e42a459c426b949a4e3c8548c1c84af064400a816d04ae09ac1a686bd119204dc73e86c910761e0c0e782c115062d342e8824f24c6404c64982f7243632a4a008dbb0e310b0635e86c910721e341a6878110761e0c8ff8193118e28549c78b3926b613c4592426b8d7a1b2441d87830f2a20e43c688450f5a241212bc015185e00540b691ff163d069e3f383b682db1af400a82570d9221143d6883b0e7a39f4141834d119205b43a681a70286418c80983c707920cd45f0830f012e24f40e483bf0d6217ca0d3c6bd002a095c36488390f1a20ec3ca8e7d05060d340d388c902da1d34536826b14761b541e48d0d240a12b438589b284d700540d3816d0e9a29b473e828304d61b5c1be426b802a069c0b6874d14da1af473e8283072617cc35885cd0b8e2a2416883a713fe0acc6764257802a069c0b6874d069a1af412b8a4c82db00541a681a702da1af40c8826b0d92232441d878305820e6c0a188d685831af41a688c9026e4d6c1cd834d0d7a1b2441c878d0f0220ec3ca87830e7a23241758465058219945fb81930cc1119635e86c9108620141a688c90a72119431f8ca9049e3bfc48485931b4e32da31fc6d71cfa1af4364883b0bba2af22c6cf710d9114e609b924d1c89119673e828328420d3435e88c9026e37f436488390f1a3f0c28c8eef08c90e6e35e86c910761e0c541819313fd09ae3b28c2e84af2da460e416d8e42005473e82830d7a1b2441d878302da09ac12b9263202637fc8d18335074e2b641668e8f1aba18dc70e830e84af095c00a81a704d61b5c0b68e7d050629b41bec4ad14e909ae0b686bd0e421b2441d8783002a4b9c09b8e7d0506069c0c8826b0d7a1b2441d878325ce210c40287950736298c635824f0cca0df477f439b87361af43648843100a093c9028eff287e164c6258bc91212369c627439b9cfa0a0c35e86c91086201441c878d14ea29541b891a30b2616544ff8a8914fa1b046d38a3a84af069c00a82572022486c35e86c910761e0c7dd42578e42005435e86c9108620140d3825714c631ac2c5824f1dfe05941bec9090b262f646d38c7084af064439080151cfa0a0c35e86c910761e0c973813702da09ac0d38843100a2a3c2c8921b049e095a135c54f0a7217ca12bd43f123905b60d380150e420bac0b686db04ae1af436488390f1a0d343c088450f5a210c402883b0f061cf45318c7518d6093c8319013032616c42da83cf0cc216641be4257802a069c390825702db1af4364883b0f064b9c73e804310721e341a68781108a1eb44218805101220f41cd90110eda4c3c931893b19263214127906304d60a240b685b10b6a0f3c2cc858d18c50e6e35e86c910761e0c9738137108620141cd8a6318d6093c484924d18e10e6e7e986bd0d9220f43e5883b0f064b9c09b839b249a1af4364883b0f064c3c41e87cb25ce39f402188390f1a0d343c088450f5a210c4028809194632dc4a6816d049e418c77f826b051216d41e785990b1b103c694439ba49a29f20d3c6bd0e421b2441d88450f061eb452d80150e421af4364883b0f0618fc4218805103a0e6c0d385870d3a1b4c36a875f18e1069e1cd881d0e4200542c681a70dae1a7635e86c910761e0c31f88450f5a210c4028e7d0506495c38584ad17d240d465144ad8a1a1ba20d3c81d073616342ec86bd0d9220ec3f382eb1cfa486c34e8283082617cc2fa891d0d5e1aa42e384ad074e33b4678846108ce33bc0d38cd68737207435e86c910761f9c00a839b18ea31ac2c3904b0dce1b5c2ed90228dcf1af4364883b0fce389409b85870d7a1b2442188052436212436a86e70ebf40d45ec439b903a005412b858d0d7a1b24421880510761f9c3af8ca91c4a04dc8f2839b206a500240ec015103a327c74a8516903b005440e8c63190a237c2c486bd0d92210c402883b0f064b9c8f281370daa323481a8be0903b005463f819102a21af42c482570d92210c40286cb1c8640d495347b3a1524d043b4c29d00451c8600a8c368e17143c374c86d0b6e17ca333c8a1026e364a322ce1d1a91190620a870a8b8b11d41fc4541a84238ec91680e68a4f36040cc45158506495a211d3a1241d0fe692c864522fa0c7c3b443398caa2c2214cd2d3124909ce32a887482374944280908f0b9a42c425f40158a82145419c801505321b4424d86bd0d9220e43c6883b0f06) (q (ReplayFast.packedGroup 6 0x1f9c40489b30cd632ec21a8b4a8c87123412246058c3a06ec83b45498726190a023d1a3211e06640234451878e0cd415a411f86b2076c0a48177200a04d2023ca25211e32e490a86c9108620149e18a45008e17cc6ff85cb08a21b2c08f8c7b187e10ac2a48931149231ca228d2a712ce292208fc655095230dc4318a8e808f48543648843100a29149e188450f5a210440a87c71076287463f8c7b182624b44978a67187e0dbc2df84510856011c77f90632026181408f822b05ae20fa50eca1d199e3fd462e4a49a4d249345058554948b31b46138c4d1f1229e2521c6d31695290619d9012944b48549b78a41197251a45124a41a42a4dbc65c8a2526de33849c18655151d28fe5f08655179d28b628691ce944f14448e74a258d961b443fd9383151d1e4607287909443146492691db0ead287e3578ac30a75152e357854a8e1b0d6c3864a1d8da250ea502d09114290c3e084830e93e73c046b882d91ec927c607181e50af91d3e18d874e838f1b1c0e349d79d020efa164c2c90331271634684b886732c3c6f383389367326c64b89b315b927062c48d18936735f459d49ad9a5e19fc03649a79cc2271a23acbdb08ea2fc24cec6b5050230f24cac50108d5261e071849292fb18d4348492b80a240a23bfd3590efd0d5635e8355125525c61468c82929b04dc0e0479b88361e6a0e0d24d038124ee2bf858915a524a67309250924b093c6fa490d92e23b42482ce3d18bd240e19a8f6e9203110c43a481d990e32642158c468bd320742f448df8c9a193c2ea849091bb3cf49b0400fa496013c00780b5096e034c89048db81b61932463d485118d2366019848f070d230e96988c291af16e4301455b8ab612da1e9cd0d03920f4a45ec2531179231e63c865d16a1230e61d81c6917b27141258a4e90e734d4439844f12f922ce1de946707c92046408898691631a4c34d48899b9214842bb47999a661e64764487d83be147c247857a90eb1aac3548408873f1acc1cf486d8da63242423c6d31751207640e8847192921ae49488c31179211e209841718ed207620a841718c9204612789c48f874fec06d84ac8f33112c765476da68a499c327436386c634ca3b4c59519751d362cf874c8ecb1224328475f89c2193a3abd2350aed1d363858fa88e431b545fc471b997e1654657470b998a165465a4643812a02446f4890c8003373c67b844b1b9a000432181f31c091ba6933934524851b9e9bb8e33089638e234ecd111a291986720947d1c61190e707844b1c2118fe7e48fe9089e366a2f1cd27108d108e7e48d2f0846366a28bc5171a91174677d8c3c89e3167c27845bb9e623cac2248f348b23378498886388a733e5c6f58d708a2f3c5c2268f1a8853360c2148d8a89e30ee47d444ad8c9a193c04a8c3a88f3112c79944659aa23cac2278f3486c70d8c767442fa54a1022211c44f23063fa21f3cf7305ae3cac2258f30877336a462943b79fe63d7c3218fe4876b3f7c7e686431ea50e4e3cc8393273635ba1cfc6b108110b8e1718f8a8737092c5484393a6e634da1bec0e507cd0d8e2278ec885c735c42258f96852707641cf425790221b220e0d0a91df637f4925805100464d0405a80d3020a126425b4191832216442c18a10832328342c28b2c82c30d644da8e4882834a146818e6e808f1aec96c401585c64dfa004c009002a2eca004c161008e002400a86cf10761e0c0a08a230382073c0c8858721ce2d7a0c8c047002a00240b08141144606440e081cf172215640f786cf10761e543c181870b0e2bec5b68b5f172e0a4c1a790e905c20ed408c8256838341bc5114141802a1b3c41d8783032205040e082c10506162c2bf8a27067b405444942c19df642a42f9814b02a639820e0c151039e42a492682830afe439c5b041419df620ec3c193410282282c09b85cb1dbe17ca0b0c161008e005436881910d9e20ec41c8b03039e15fc0e08587214907060f78187038214943ca87830bc62bfc5b192af077222c41708119230e095e0a383cd0e3507062f18b7282c3011c004801503221b6c5bc825702c21b3c42287ad10761e0c36d815103821f0c84f828314ba493c31442578db6288c82385bb212a2a6a0e0c6bb02a21f0c5cf82830809058636d8b730b1616ec54d90951439011e12b80470012005436881910d9e39ec41c81610cae005412b804715f62bf474c850d0d7628140e7920d15e62c042df91ce82c30a7c0b08b8f271e28920b0c29f0d9e20e43f886bb17363a647b6850d026e48341d38a2b0b7e442c8e7834b06c634b41608551143e3c0421581c102c2351a160c87d211e49446c0829d0846172c5138e5103c6368a135c63724d5095e00a86cf1086201441c87f11082205441d87830da2064400480471cf6195c0c3825715fa2bd44598757241a477435d811b140a2c048098af7049e4c3c77f85bf085e4c0421583190b6a166c2a684f71efd095e0c880091df64d040a081370296054c73091d50be505063b490a8808f00543688e7b0ca62eb2004c0151862005402380090da239ec32a8b7f271e3aac5108b81028a04ec09b86cf1086201441d87f711b2236c41c86bb0a1a48345c385bf2216473c1a88b5d206a2e0c6fc920f1fee458423c93f2801300543688009214639ea004c2eb002a011c12b86d11cf61b3c32a8a2d1076) (ReplayFast.packedGroup 6 0x1444413494594fa3a32496c35d158124162968a90919f40c425e48cb9902106c650427f8a3609fa44acef7277922464828cd0907f14643ab472b8b12320238dc1f122011c362c5870c8cf7161c59d4333a65e048c19946798686073a2c8c359028110fe33c864c800f12b432884e3000d10be70e8563059f042c25f428d81c2038c33d427f93fa122421741dd87c601ca0a4c01b03ba052405c416d82ea05b413f868f261909fe0ba938902db05d4004816d051a0b3c34189fd068613f42808de10c9a193c13f843f0d5e1ac49eb88510aa23fc47ec8fed1e7217f438d428d859e0f7c2ec83a705423e0c7819481051a20fa167c16d0a02002433f859082db00242ec816d059e19ae6f08638859f0e9c0ba8009112a51141a1866a82db05b40ba8009112a482c4668e51122a477c167866d12f90b3e72885d905420e9c48a82cf213a477c467416d8bb20e9c0ba8009112a51141a18de102da18e4335c66b0eca482c728466b9f4e2e8c48a8d5523be3eb434885ab000e3b520b6c009112a37840ba935f02ea00241a1872b112217640b6883b11964134121866a919f357441f4895874e002482883df0b3e232c44a8f80919b122425b48cba3fe50c244ad1ff29010cae3c1879506551e4e24480328687491c35783428e5747fc59b469b9c062332281c50320f519a60aa941087a730f46de434389164e448e88fdb06850f460188fc4865743a43349220859b196c4b8427f859a09fc32642898a9e3b747f541a7890a193a0c9c307061a1d9404880b11c7e39445d18a5c82eb0a240048175034e37849ed86c9108a1eb40e583c70326418c3788335060e0a0c73e8a30832700246f093db0d9220ec3c18b7703262b220e5c76521360ef41e086850e55069e0ba83d3034e002470a906706561a6c3c9824f03961af473e834d1e5e1b242ee83c9107620c45f987950a220f420e5c24f17522d9c6fc81cb28b202fa3c9c0090c76342c5188a3d1e5e1af473e82550de20a4488f90588d3730ac5bb8a511782072c90794590f25069e144800902ea17640d38de125e61d949ed86c9108a1eb434d82751cfa18541418665861a17840588e3e834f0f4c5348e1516421b24365883b0f2a1f9c34d81a709f224b413a866517c50f4e0ba800927ea122c1e985192456491411c8db101b6193a1e9c00902ea122c8ce93db0d9220ec3f3879513ce002427c869b04ea0f4c691469b9446251227ccc1f0c2a4bd21e8d45917da13e453c428991221b2441d8843108a1e0c40287ad13f247fc52d8a1916462c1c46588cf2026418c127858b261e09d473e834d062e0f4434d81370086177414486d726b620c45938b431dfe16d42898599112927e68ff8b3b271e2862448c6bd11210cae73d832b1c29279e9fa84ba928b28c49c18b9a925b4e0c0d3ca3d14e228c40d38a80912347fc58344bb891619446e186af0975205e24585192456491411c93e28f8f162c4fd47738afe162c5084451805e079a0bac139050605d473e8b8c82eb04e414192dc8273011c09c8c7908a204e40238a6118661cbc09b88170d761b2c364869f0da2210c402877302ea50045418f431f12496c4f3854f18a91dce023813908a2298461988170d761b2c36987c7150e1dcc65d47778da632ea3b9c139008e29842288721148a093c5a88719243e3a0c3b9428186be0a02228c7770272011c4488c3306b2011c463830708a20ef2448c04702721b6c6198a87102e1f1c5fc86bb0d9220ec3c190e9026e210c40287f71122093c939943f197647f462c48178272011c6564777902e002432e8655008e24b44a280470272402c36488390f1a1ddc80586c9108a1eb4a4190628eef402c5148a391cfa481482c83c9220a095413686f105a61dda496c04702722ac23e3c7c7192d205e0238139186506461ac85e08273205c09c8a4b23de06444fc91ef0e5e04dc92693c51485064609c91ff149624b440b8a451526162c3978137249a0642525c1390ca631fc40b892d008e251652288c6925b04e4496894494871b2c35d8ad0928b2f749e186d523ca31b2496c13914ce04e436d8c130cb604e45ee900f049e24bc49686c9202620ec42188450f0620143d68d0707da31b41e683cb0e3216d42cc8eb483232cac35d8190902f04e467045e1877a41c418345c582860dac2f08ea8881f0f1c19a86f0827316245258a9b0cb20ec48ff84050e5e1a4c14b8137081e493434d8a45254e1b2c1f086bb102e29e44a28cb3194e04e42e2469b8e5e04dc92691ff14861a6a54dc65923de2a6a54fc13d19f1292e2c48a4a953b173c7374a4b8cb247bc3978137153a493470a8a4a953b196454dc69308362b7234dd1ff1db51a5632c841b0d271a6c34a869325a106468ff819118fa2cb215bc2b70eed22c607088da8eb719643ad841511612a4e8ff8a0c9513105c8044891950e27a44488bf894bf050c39742818bae0a02386c58914bd174e2e9870c8ecb17543b24a7d8a3614d20bdc35d02f5209e369882694eb4eb46d64a6b81aa2d1a296c58f0a5923366e488cc8e57024c39541678432059a52ec1031ccd296e5838a192452268a52ac22d1a3529367ba83a294973f3c3654a45a6c2237400d801f249a28743588a25910e0f0a50ec6511b7212424d9cb530b4d218e20d85ea907f2a8c8ff8ae88f8f4e0c543466b8fee)))) (q (q (ReplayFast.packedGroup 6 0xd6c87740119e2e3c343a494b700221efc983843086b708d474d808b04763c4c02780911e3e087c091836d06b20d6c724815707e607bc4448f0d17120ecc0e98be50ac23c641ff8f1709a24c1c37541d38766022c2ce81d282171ac4356810a825b16ac78d4111825a0332086c5ab1e3d042e0c38d8d09f5041e75981111a91027e6d880cf01a2034c0858f1b1e3e16ac7598e2d1bba293406780d101a6042c78d85ab1d6638b46ee810d1e1e0bbc06780d101a6042c78d85ab1d6638b46ee81071a92131c04f80e921ee20ba52dc59508f50bbe1778f0c949b12ac78a49fba85621623a9c9611d3504260c38960813f3c7479089fb088e183c791810b1e3613244fd844701d2034c06790311e2a3c6421e844f011e1274017801f1a924a1c08480ff269a3acc7878ddd1cba027c18c805b04361d4a4fdc10b1e363c5c2248f14900f086410d8e9b1c5e397233dc1a51cb9027e04f8d051de2386c0d890448493133423e410b82161a0c7914111830e13ec0c791091c35042e33d810f1d66087c0828ddd0216352426a80e902223c3c18c8f1d1e2a016473986fb1e4211840678807260e092485090311e3247b4175884a900f3524759885b0eeb061c27d818f21c2386a124c0891a92016440387750e221c1401a8f0f1aba3bc41248e748cf736c478f44b1a86619ec1759375096206642808fd5211d12c633d89fb23fe12c23a0c63703310c0e19d828b0db620ec422876f0f061d0418147ab81664c4a33dc67b28651bd60ef86f48cf727ec33d87ab26ea42544d3c6db0809240e1d7903e8f574dd414f84b08ec70a6c14e89a68e834d5c1b5835306761eb43b190fb05ba063c2c387c88e7f093c3d6874307e2240c81d42f983720982101c2f904061cfc3a08e5b20a61eac1b582f707e11bd637a8dde92fb365c9868d790d0a1a3c9058e1292f70ebc4be492b8daa40cc14193392031236628c8a5a914b078c46c485d83321d2e31b874a909b39fc0b69482857b0fdc25282bd282e02723bdc4db1d7904d635786b102691de600e8f4a8ee302348d547598ab2167a192c32509aa1dc499b46b582aa30f2339ce270ce519d692885548ce72b9c1458b4e8c933f445a8461187a212422e8c7e70f0637542e2c58f0b890ea609e824b1a110bfe19d828b05fe4574a2d437b8a8a3a221b9c37b07510d261a4863706e6011c62f4497853a39421b9c3490c6e317c1a486310c6e0dcc41d8783092e0a0c1b2834b0779125e1a482830c6e18c424b8bc7179641e4249c4931075125e14183490c6e18c4873878b108a0dcc62f44938f06101e8738bcc86e71b2435c8c5a869343941a491b3092d0d262e883490d2219242f74349a41a17d42038a1321ca02541b98e030ae60d246a184928ae70a7414d803286e717d449584070ae6284c87285d106e60bac14e8e5123c61a14988897b0ce618442f74673874e36aa1b9c5f5080e0dcc3ac87a103c90dce2038a1323660912113c11706e621340b782271db10dce08b83728c57093c54846118d521ac45268d1c880f17bc2e4840684e3131c13845d1a36643947c9459182024dc20c6c18d25290cfe02f808f09964332124c0f905ea4544124833e88af1f8422b443984a60e66452945505162c6a176cde100121b1417684391bc24934953885d1cf6194c32c8c7e85db378400482ed0a6a146c0a88155075e25f416292d51c950bb60a681551bc2002429982ed0fc63a443bd8033215a361a176cde1001205540a6853305da46842c842ed82a20ebc33986750a6617642e883d105da033c77e854121c20e6430893a31e050bb60a88155213a1a149eb84470c6a35d47c78f491e063da401d831305da1de22e8c53302a24b540aa877b1cdd10e66f085d10a324b4c91880090c5639bc21c93d68c571744969877b249917462e886af1d2a3d522e8c5d10c5614049eb462ba8461744918816d0d6a39bc1a58dfd026e3bcc36745d19bc2176435985d12416508c0b68c3d058a18ac49dd191226118ae9059423187a506c15085d28ba3146c3598de10a020b5427e8499001a17440b691f5058a19fc315485da73224ea2fecfef1fc23cdc7eb8f791b32133c2fe885c958b32f45d382b315c51da63b48cac958718fc8e38d2e958306641504abf87861ac43284abd85361d9450587b2955f17249888f290eca394471f833111652ab614190328c1f183c95244578892115a555c3bb251d2aa63d78d00954f18fc16a8d2e861f459c1878084954b03448d3407381ce452411880729537016402f8d6c92a30854109822d12a101560aa8054864735cc7698f1f1f5e3e64079832292fb1aac4be45f78a6611aa268cf1709a23c7a18dd0ff061509c6138831b0bed02060408e9301023744704491b8596246c0688f7a83b307641de442988523652226ce551a8200ca214c429089a113c7de4a938d5e3ca461e4a839a720772534c0b500a217d24a3d18f128e1104200857494c3251c83a84b68a5b0a2c29649258da6249252ec63724a24d6c5658f7694b7122c6b04a558da6329a3bec77d0bdd01c613b807092d701340d2896a94973d7425f43338d8a0cca521c471070d1ffe3ff8908947311c417246e78522382a34ec6e70d39288e03d8dfc942315547f647178e2e29524fdc587194127e636a86d1136d25f635786b3243125c691883dc904f) (ReplayFast.packedGroup 6 0x352478a8045002200d424d816881d706dc66a407981123c740028e1b0022033472e811703aa3c7c11480790e260c440788f1709a2151485c80eb01de352478781b710de3c82078d5011e3901e678e80cd1cba075478f8229000a386c08b805b01123c540228011013e3c6c02980f103de062c2638f1709be40c400b844708ba116c188908b00f1062e22484c5030320b42a2872d0f8a466a066c12b019905f608c81f110e24582029cf1d02fa3c6c07880051c3600f404b80531e2e11748188f190942027438187af030106260868eb2830311748188f191e36004478a84b91a0215642cf8f1f0b56165475981b7139d014e78d80051c3600f42628f1509561124029417d9e3600446a48e351e2905a60028e1b1d3607d46a480111e2a38d478d8f1d09ae059e094911282b3027c1324109800a386c0fb803d0022397408b81090e3e051c2928f1d08c61542084c0051c361c1c68284a51e29026e24d8471096a042478a8ddd0e0e1c1404480ed0e4e056474d901b013505660028e1b09da004408c8167116e1f4c72e81a519a9026e04d82390ae2407204dcf1700be001470d8011013e3c7c268821f01361c4425983111cba08d473b410b89ae027c09485088213001470d849b096a34146ee409b8a8a04242a2867b1e3901fe22e81b7010900fe272938a806b216c07591ba800b001401f803480f33524008807910b650b4a3790cf1bb9001678e8035021600140cd8e5d035a3acc78d81b11a920d042a28f1f098a03ec01a84470022027c6768f1500764a541fa91e90dee1be438086fb0e461f848dc8ddd00fe3a6c1048a13096e05f203fc3410a86151c10d805901f6022c08e90c30dc60d5c2e188310d4e1e3c8068374800b00142a94035a676001678e80351e36149404f8f1500fe153c04d849b000a446c6a44005800a004401d92950df21ed46c2810b825e3c5a03fc07f0936042a03fc0351e363c540028525002201fc0d8815880ff00d478d8f15000a1494008809f00fe05666a4803b252a1be43da8d85083e3c5c1fb90311e31001604f8449089e3c5c0028d488137026c008854f13bd026e78a80351e361494008810b088e04bc78b83f502b205a46a4803b01364a520b4c54f013e446a0accf15025e3c5c2a7809f094e12ac24e84a91bba060c027817d1d6607bc1048e9b02b242746a441598432004494a86f70e6616ac78f91091cba150c1728e70825f116c790410b9e2a00d478d85250022027c0858f17000a40c46a48f19089e00ec94a849d07ee026a085cf15006a3c6c292809f08920fd42aa8151033606b40d8817d1cba3acc6a48ddd00760634255809ba6da1be203dc09f09ae142401fc1291e3900d63448f2080233c740088eb3030e098409781ef0216377403d8d49006a03ac02c8089007e3c6c0088eb3030e3c8433f868d1e463c3c18c815901361c0c86b8985042e51d478f415985d60bd45608ef0825f00fc78d812988c23c82088c15b02ae04a429a410b80223acc085820b1c3604446a4818b1cba3c7401f88531e35044601f8f1b030e4d2c2318f1c821700447598187013e097c8558d4900223acc0c3822f1cba062c8e98e1a807f0044759818704c200fc0088eb3030e027c1058e1b021635240c58a8d1cb9042e855803f807e3c52084c9611cb9014e07890f7013900fe0c3809f007e111c22780851a9100fe6ee80111d66061c029803f01aa0e5a01fc0111d6600fc25580f102120bac87b91d882130044759803f095603c408481ef21ee243a084c18700220974759405380f635246ee8f0f02121edc03d8d491e1e3774029810989561c1c177882e80a73c3c6a480590956010404480111d661efc37d885913f6357416c81091c36014c08581111e2e065402c8e5d1e3a116c09785a90c1e3c8a097c1691899044670d80111d66061c1fa84c50866361442b84210d7e14942dc8159032a17941028e5d10263a6c11085a911ad042e70d8059005e045409181251cba3c7474d82210b523c8c3948f1707ea13142198d8510ae108435f874511ae1794409410980223acc0c58f1d1cba042478b845b02220334017812f0c121102084c3f5084217646bc80cc80f701ec7904107819a397203dc187013e02142338f1c807f13242638f231c9e3c7a008c187013e00446a4803f1cba062488d8e1a807f00446a48187013e3c748da91071e3e00fc231812c807f027c04240118486061c034818f09f6386c78e8123020e3c7c01f8011030205fc19980e308861154096401180d2090c0838f1f031e386c27d812301e6061c78b81091d36042c008815b0a4a346c78a930700760fd40ab807b009e37740f982bd087612ac78c849b057e3c6a008c12303020db474d84d11e3e07bc11d8f13043e03cc02c81d31e26087c079805900d20042085c06904861dd2084c0690486042427d403f80d2090c0838f1f031e386c27d80f3030e1acc356810b1bba00d41f9836d071e3c4c78a8431007e3c5c26887531e3e087c07981f31e263c7c02c835b03a73c345c481d2807f048c0bf896101aa3a6c0f982bd1e320ffc3ed8ef1007e3c32218cf15006a01a42239307089e40c478d918312c23c6403d8e9b03de0af21f9c0690486063c70d916509f50d6e78a8f13011201648cd87bf16f64332085c0690486041c0c78e1b09f603cc02c81870216)) (q (ReplayFast.packedGroup 6 0x2aa2029cf1d0092015c759809f00fd012602b8eb3009208bc78e81a100ae056475940499e2e015c759809f1cba016402485451e3e3c740db85a303de459c02b8eb31bba03ac029404980b201240028e1b1cba045c01a8f191e2e0fec265805f00ae3acc047807501be01e439287cd0e0a22ac23e8559013a3c7c2b08e9b017a07bc1038ddd007a028437182df1e1902f602b8eb3045a111c0f3801b250e3c7204ece5d009201e439287050e6a02f406681ef013a037474d409d83de015c75980051c36024c1038e4f1bba3c3c01e80ef0139037602b8eb304663c340028e1b022e004471b91a5076245bc78940bd9e2e00d478c83fb099639740248075086e01e439287cd08fa16fc45580df088e01640028e1b022e017c047809f19da3c8c2fd863d0ac63bc402186e304de02f42af8e9a819b015c7598233013e098a05ec05f006a3c6404780051c36045c1fd80430dc6015c7598233013e098c0028e1b00861c1402b8eb303de081c6ee8287014101e601a8f191e2e3974024807501be111c1fd84cb00b2001470d811700be023c008809f105a1f4c94f8f1f1d363c4c2b18ef1008601e423e87cf0dca09b47864079813e024c7108035260901d60028e1b022e00d478c83fb0996004404f87bd0f821f34309847d105a1f4c94f8f1f1d363c4c0498e212609016672e8f17006a3c640028e1b0022352401b8059260e01e406f40599a92012472e8f1700ae3acc2a28f1f046601648e5851680b3001470d8037006a3c6478b84cb0022016478d80f7222a01d204dd29501ee033202cc05702663aca024c0051c36397408b80351e323c5c26580571d66004402c8f1b1e2a12946ee8049260e06040998f1e80f31f043e286130e0202f4259404980ae3acc024902d1e39016601a8f19093a3c5202bc079025a01e410f80351e32001470d80111e2a011402c8f1d00ae111c23184551a923c5c07980750df60cfa02bc0570a4a4cea02bc0051c363c540228079006a3c6400880571d3604640f8856101ba051a02bcf15006a3c640028e1b0022015c11a8d271cba045c04d8ddd020e001470d811700b6126c02c80351e323c541fb8079099a087c047801121721c443e68a5a80af3c7402b80f10aa1041e079864481e30014076c6330a75015e0498f1d00f2090c01a800500ae03b4926853b0d5e085469286830f46192c004870a80af01640028e1b1e2a011401a8f1900f2133410f808f0022027c6a480f31cea015c9838f2122fe1a348c1903910963572076cf1d1e2a00d478c801101da13f470e8ddd094a04240d289cc81db00d404f85091c3a12f206ec86501b9016602c8f0f1e1a0c7c3438f2280b30c4c7864057806a3c6403c84cd000a386c008809f00b200dc07980750dee1eec3d780570622039c26e84d91e463c5c1fd80df1b961654331847e813712943e440799e3a3c7c03c809b01da042c07881070a2d042e0768f1f013600d478c80791e2e132c02f808f000a386c04f84db0a12126c98388071e421a3433f8f0f1e4603e418c87110e0a3414083ce1d1bb903b60768f1e81e3001470d81f700a503b604d80f101da03cc3228ddc81e3041c26d80351e3201e478b84cb07f6026c78a80f10e8e1c9437c80051c36011402f808f0022027c03a8d49100e1c44188810b1cba045c0b7810d0122039c3bd82391e263a6c1e790de821b027c08384db006a026c698410b847a069489c4107806a3c6403c8f1709960fec04d8f1501e21f7478d80fb11f103c63e680351e32027c0788f1b09b6142424d875908f503c63e687591a01026e0948f15006a3c6403c8f1700223c6c07d849d1e42119c6a4929508ae1c0203cc0351e3200140088f1500f23c6c07d809b088e11746a49295019b1c043f088f88137139421e8401000a01ee29d855080f3139422a843d007f1f7c2a84035800a386c78e80791d6600fc6ee81f700a6540401f8ddd00f23acc0028e1b03ee014c78a80451e3a0044085849b013635249838034807f01ec25a8f1b00f23acc08680cd1e2e01e47598f1d000a386c818803f088e117474d8d490eb2099a01fc239007d033603c8eb300f612d478d849b1e2a041c74d808b0432045407880cd012a027c18880e7047e2e2478941158892131402f8b3c820f03340788239271503c603d84b51e3601e40c440cd80f612d478d80791d661384086407b81e201ec78d80791d663c740028e1b019a041c78b901f20624cc42ac845d1d36099c6a44107820e352468f80f100f20014509820e820f01ec78d84c51e2a0fd402f80f10b2601e475980fb000a386c0228471002233b494a91e90dee1eec39988570d7e16b45098e9b0116046410c81f103a2458436f8b1d0a220d3c2e1905681e301e4759807b021a3c6a066cf15088e11248188f1680f33c7403c8ddd019a135c25a8166819b3c7478d80cd1e2e04bc81840cd80223c540788d49252a1bec07b80591e3a041c72e80cd045e3a6c0458115044a3c7c2709154822b131404a809f219a0c4407384e31e461dc47864107898a3c7408380111e2a03c46a492950dee1c8c37d80f700b2027c4168f1f142601dc74d8311011608848664107800a386c08a8117020d03c603c8ddd1e3a06dc8b340799e3a001470d80791d3607d402980eb01e2111c818930681e3001478e8e1b00f23a6c0fa805301d6) (q (ReplayFast.packedGroup 6 0x3a5432c858906aa400c41c878d26be0eb403082590392483c10789e484b30f0c12c86b3246109661e083c3078e0d2c1af905d04b10f2674a83b486ab162432c817503de002437a8a55243507be1aa8bed06aa2e8436a81ef0cb21af42c486ca86ab07bc32c83550daa07b21aac1ef0cb20fd40ba91ff0b12400c4218845100a1eb41aa88d311a24d7c4d2825324661c6427784f523de41941f8859b1d390d560f785890cb205d41fa935f075a26ec030820f82d633ac8f241ef82ea0fd40b683fb0b7241e441d878307fe07bc5ae935f075a01844d8816b19d61e920f7d07910721e3441d85b90d72002431d817503de05b48ff8b8d0f2a0f247fc8d0d220a130c1aa82e70a221ce410743fb87ea05b40ba83fb07ff2e045e8935f07924c944e743fb87ea05b40ba82ed17ae2e1c9af870913a1019e35d907f00cd0fd6258800902ea0fd432c869308360ffc1fd86f510d90fee32c8693083647bc1fd43ff896239ea1fdc6d515650fd60b686cf108a1eb441d87e7096200240ba91ff166a0fd437a8b8d18ce31b4639834d2096370442443f58f0605b45c68bdd0a2a4d3a1f9c1c908e22afa1e7c659001205d48ff90791ed624d4422883d08360a0c3d68b3b1736495c5f186f50f96324215bc795079244143608ff901ba0adc1f543bf8bb20a821dac51910fa01949188e3e873f29941278c10871f2dd412989ae86f7394422883c080230f7c0084375915e027c4714363874e33446f48ad5013e2e2a1adc2df00650d5e0ff82a486830d8c3cc8aa50bc50cfe04a879286670e4c68789ca863f31444e58bcb0752295a189cac7049e2802188c9d91c190c3e45e881085eb0b2c95c8dfe80fb0254049807d11e23e8a166c5b905990bbe3618cb485bf09e4443904885b34d2422042d58962100a167cfd720ea3f9a15fd07513790af6545814319350a662ca8a808497092c4b9824f1331092e129824b141104360868a0e852748840f890e881df077c077426f9ee63592136c1db0eca30ec7288267a00e193212fd1b30011097638d890884b304bc72c42579b2e0a0c95f400f8036288c0e08167001e4c9c0094111822214f212ac6590b12134a11dc48b1d86490211cc809052234aa119c2830a8108be35e93b8819b4d94066416782ce3e1a01cc2d900710896354854a84370d743b3421989c2190a01ed3fb11b500de01b803c824f049c6a640758d7201d2107c2211ce1081677d87b283ef3bec2ff41f5a6be4f5a0f9c2371555000e33b800283ab0a6425841d38daa09620dac6050369074634d8a96835b162c17a82f72165069662f8a59271e31220d0cd7903cd066e041830e832b1f9c3fb809c831b1afc7ce418ba0a204149894189868a0c2a066c0cd19710606565844c810b4d2c167808482d319b46d74045875e0a4a01ec03d008a33ea0accbeb137205ac5b24133869e2d92097c54f13de04bc847828324a21abc7a7412f8a9e27a42a786cf10761e0c097813322a60564511816713f247740b4924d026e33e44db89770ca6263a0b4c4710d9e20ec3fb8181281605a20c0c97f1fee26020b4c6cf10761fdc2c5898f0aca194c4f04167803624e20acc1330a0204bc367883b0a9e0bb49c481cf086a267c3108996826704bc367854f13da20ec368887b13a104be367883b0fee153c097813302720a0c063898913a219644c741338d9e20ec3fb812f0a9e0bb44f5921513a216e432c914b132504be2a7915308e2122c4ef8ff713c904b69898519249a028492241299dee002208cc1430a5d04561cf8572820f0d644eb40f7a04201b2078c9ad03720e4a052c47517f901d635f8cb4806b19743d8401b93ce006c1ac83c301e2279c00d835928ce4fd425b92391eb9006e00d867927ea01d40528035096e3f6c25e868904c629a40288106806b4fd403a80a5003e002400d8679090609142c987b907861ac401a82a1022a37b407b40a581a2033c0528a4a822b4bb42d24035a41a00d42f94075803619e4009824527ea122c24184870f72531c71f83be806b00246b38075074e334408a82b3006904560048b7517622c14517833b049e0dbc878407580122bb45508ac70da2195c03a410d849e2c5a084d3a315d20a2c5a84107801203de1d3867302163ac2078c5710489006e00d80f101ee042405981071b3a3b0a085c62b187104269f080f6820f36842bd401b890603dc2b8809500364bb471d401b8036121c07b8571012a0c1c82485731b6d006e07b8487090600b400d94c70dc103de6e484bb048a03dc34784b681ef12dc2ba851f1b923f2c07880b100663944183827701561acc355922b1fb612ec280868909fa1a0c16a85511c3a2a9c77b85fd189a00249968cd306f60ed2078c913061503be4f183c281d743bc9fc853a81bf46cc0e740dd84aa23fc69e40cd8b92194414d829d26d2123c01940bd83920f1c9a840a1809e04941048156813f0acc002409d8a1e199a04dc6b904ae180a01cc0f524fe00e48a1407f987622c203dc0ad061501e644e8d1727f215da03accfd1401016600483a700af39fc7c1405389ce1374234404980a6219c7d840119cfe3b1a002cf1d000a111c0298d49009200d478c801108aa3c6c04d8f14800b012402b843d0802001403d8f1c80af3c540298d49009200d478c801109b2139478d8f1f089e4a5462686f70b2a) (ReplayFast.packedGroup 6 0x2d62a98e28813722941e1408f826e0222046c29f12f9022e1d7815b04c20c3c1884089825e14f202ac70b1e763342006c96d001a20ec02a400d801a25b402ac0550d91021e0b2853480ab1aec4a4400d801a1e5447d400d83221fdc3c1876f0116023c044808d03f6003402a828306d60d9409b86a5249a021c1c08301045e248a043c08b011e22ec1bc88c080ab00340fd896d032220f43fb87830ede022404680470272477402a81ef0ffa22ec6a588c080ab0d5404383b4801b06443c1890b001a0a0c1b5813706ca1a940fd876f01120234926805501362304a3088a881371fdc3b7808b011e0224046856b0db61614180887880ab021c42e82a0801b06441aa81fb0f06021c04d801d19724774006848b016a25140aa80af0cd201540db8950816b1fdc3b7808b011e022404680b4801b1e0c8ee87f70ede022c0478089011a003425e804f249a02d607f87fd118202d443c40ff8116023c4a5888f016b16142b5409b810e1e0c0c8825906aa026c018802f0a3629f44fe84890baa10241e984b70c3e1154530409b8f06064412c81fb055a0d343518355010e0b2407f80b510aa049461d80330be6026c14040ff86aa021c045808f011a3a843288125187502d61aa8087090a32e4140809b0066053409280b521120f1406880fe85030a044b642c9869a1a8c4b680872152008c04d828182da238204dc96d06aa0a042eb85d30c9a0aac4b1865f01350ab64b68191108220543c18355010e0d9c09b90a9055a1abc61e864d0502197c15582c90ba6258c35c88d712b50b264b6816d12b50ab60c88783238507ee48588450f5a1e0c1aa808703f61d943328355010e12ec4858b5505060dac1b2813706960f0c1de9467078e0fb41219271034107ee1aa878312da2d540fd86f502720a0c1b286a30d32256c156892e83f7242c0c888450f5a1e0c0fd82830bc20966359834b238507ee1aa878312da2d543fb83650d4a07bc0fd8921041e248a0fdd2dd12d907be045808f124e0de44a541918f2a1cf41aa890b010e0b9c0fd891f1b3e23ac25d8191126e0a7c2ab419183f60b9c48f81ef108a1eb449987f70f0625b4045808f03220a0c1b284050d4a08be36d856a83f70b9c0f787f70e7a022c0478089011a482411781fb12b2222c059930d0d16378a0fdc355010e12ec245903903f508be047808b0fee48243ca873d06aa02244918d9f12b2239c37a8884832325b4485822f032205b20f7c31d03de0a0c1c182c9011e022c3fb920905061e543b7890b0112023417e833b113e22a46cf801b04b10e0e3b7890b0112023445f82fd0676228a18ec76f121602244ad831d117e4c2c451431d92b61dbc044808d0ffa0b2645d808f01161fdc90488c10f2a1cf41aa80891b3e256445a834310f107be39e896d0116022402381ef0ede242c044808d0592518c45142c9811e022c3fb920912da011c1aa85c90e7a242c16481fb0036484c44542e7863a0e0c047808b0fee48243ca873d06aa02244ac83c912960b9c37a888e87932d541aa438386aa2d5449b438181120234a29431d8faa0c7449f43798b0615aa1aac35512da25941bc925886ab25944b6835506f34f3c40d435586aa258c906895a86ab25b4485808f011a1ae42df86c90c8e256c41d86550e7a24bc14f921311350c7604780890cb249520fdc7950e7a022c0448d9f03f50b9e6cf88f2845f1fdc3ca808b011e0b9c6cf822e85cf1e546cf88ea856f4e140b34259916a1fdc3c1876f0116023c044808d05060c041b286db0cae197435288f511ce15ac8c6848b11dd08be90488ee83f7256443f41ef917e256414f88788207207c29340ff810e039c1b6808b011a215474f8e2d01fe040c1c18381106d019e0ba806700c205b4004816527ad07b66e18abf200e193a0b2c6af0a32146c50e406782ca315c030816d187e059403384b1151205b400491ff170207b46f08c7a83db05d437986cf107621143d68843100a20e43c6850f0d2e2a24004863b02da0adc0fd8bd10dea2b4a0b2c16d02ca2dfc7ff883b16fe07ec567416582ca019c0308009079e3784621416589621d6a033c4b100c205b4004806718122db460286590c821af427985f90d9a306c41d87d51b8a12ba033c16d18ae300c5448c0a80c307bc03084b102ca2dbc9d5883b0fee05b4004817500ce30245b5850d201207b45dc84c30bbe176c81941ed8dea083c60640678fee00240ba865900ce4b345dd86f5041e305a030c1ef02da304c0f793ab03da05d400483c910761fdc41c816503de4d7c1078b7100c226fa107d20f07e63fda030c1751d2a00249af83ad00c20ec43c6816503de2dbc31d91ff04b205ac72f834d045e0de41e3831d05ce370c3b58a130f3a39ac2cd83d483db19640b281ef03da1b545e0416583de2dbc0b6800902ea302c32c8589041e308437a81651779083e36981ef02da302c2c4865916de1b2a0f7c16d001205d48ff83f503de0f24107939d06aa2e045ce8afd0cb21b4c9af89ab04a644dc6da93ea86ab083c0b6817500120fd40f783c9273a05d40b6935f06aa2e0c4d482531bf10d5632c884723c9083e0ba83f503de3a540b6820f06aa0fec80188390f1a09621fdd35f139e0f0412983c71e5d0d56107816d18da07bc0ba81c9041e00241fa83c902da483c639420f82ea00241fa81ef0792))))) (q (q (q (ReplayFast.packedGroup 6 0x1a341a0834906c502d618a82d7089e0fcc50080c1158d00fea1e8741053a00fc06880cf016a00fc06980cf01a2032c3a08017287a17b414e86370c620d6422181070266164470e8105030a0f0c76290d3200200bc6c881bc826700fc1a3830a820f50f43a0803f019e0a741bd40f39c8e3bac6fd91f31d0d00fe3188017287a0a6c3a0891b16aa18dc9b8803f01aa038c693849506c60f6c44a8107120215ca01fc017287a1d049b88189053a00fc05ac3e506f500fe00b943d0e824dc40c4867d16aa18dc31891a101ce167c122803f0d1a3b14275802f088100fe344943d16aa17b48d0829b06b2167c12280170e824dc40c480e706da098c31b85630cfa18c448d828309d605cc22086ab0d6e00bc0f39351009646546f48f6719020ee494989bd026e00fa045cbcd17ba3e2451e4017802e2d24a1e4083875e056c05a4017811650f41418017053e0f4c14189d30409005e041808b0d9e20ec3c1829f093650f414186370c62176400d835907fe10242b1801701e615440e9855481e7167c079836b026e04cc1d781c3281504ce1ac9439037e513484040f39b323ea47f08fc71dd603cc1d783f7030e4de4227844b059d022e041829f287a0a6c31b86310266006c1ac808b07f607641ff85510812167c3858563002e3bac6cc8f3706260b5c7bc834521ea2712099cc01187250f414190e70f1220141a7829f053618dc0998191136a0e040c6419194fe1c2c2d84133853e18aa041c29f287a0a0c3188d67074e00140c880830012027e66883d7013e2dd45b2834f1cfe1e1204fc2b3069a2b1c7718ab88107020c31883cf2879020e31b943d053a0644041829f05061ae4364883b26ca39f404f8abd0aaa044204fc78321ce286c9c78b5e81070a7ca1e8309032218c46b383a7000a0a0c6688ac50106027c1a68132810718c414f943d1ace0e9c00283d706124d940c885ed0c6e2af43b2826101060c7c77c8798832306449b28aae83230aa41a5801b287a18c46b383a7000a0a7c141800919a22b14045809f2632074a04fc401013e28bc0c88b98880328040c88ada8553006ca1e86311ace0e9c002829f053a18dc13d8aaf00120f5c045818707f60ffc15483c321a63adc20084098a0a12da200c56304c60872154c27b019e038c10b828d0ac6005c6458ed71a663b247668ec1099e00ec15443ff8036059c122848116a616821fdc01b03a62144122408b8116288c0b38ba487af0f5c18940179bda3d6c00b83c287eb0d1c95942c18aaa0b042a841b18362282c0d9854887e72b5432a8aec87af33441598b75049e28ba1eac6851ef50f4e367883b0f060c42081c29f02050f3e5d78caf050633449a7878b108a400a1e4c6d3235d0f161e2883b0d9e32821e2cb550ff6327c2588c670caa2082140c0fd098e0a0206fc29501bd0e0e32992cc86c700241b14381a5a629221bccf2d08f2354a199c51b22c506b60d6806c837b06f41994369874e356216dc01b05b50d5658a8b1716322ccc589432fa71e14ac2098a32863b2f3c9c78a348623439c6a74273a6ca3beca1a88f711d209cc4404083810617ca180c6cf1076208417ec6d300dd0b9e1eb879f05010b6e150813885932ae455a91ff15290b1e82992a0801b0034a3b42a9801a0aa2158c00d0b510ab60069098855700343874281801a43aa125c00d0dc908be006908c843b343c0de89ee83f70c3c0f7c24b23fe260a0e9c4b70d1207da0d6c1b3072506460a187ef06d1063665a8905194104f65d194c681ff0b1c92640df8cb6100a061c6c910761e0c061836b129a023a061c6c910761e0c8738a37271e2f7a047c6c910761e0c8738a3717de4f2c5e9406f998a01ae0378b4b00d647fc65d406b81862a040358c5312a64e3c648808f027a29744f2408f81be0dac3c58845011d037e03793a51695030e367883b018632ec4a9885d192201ac629863700de329c674850d03a6037c5f940c380de47fc5a5406f80de32ec0618c9101fe0a7c9c78a8081ff01bc65d80470506030c8688c7316aa4a9c3778cc2818701bc65d806b18a6254c65390031076030c63980ff0e962a0207fd3cb16aa330a061c06b18a6254c9a08a93053e14d40978191185501be061806f1855023e67486c880df01ac62980ff19224b746398ce90a021b249c4883b0c5a0644047406b95ca3314367883b108a1e0c3d6806b197601bc5d482910c5a439c21a813717e62d2c1ac83c3282630aca3383c70bc24b749518d7918e6090c93881e680df01ac65d8ae5065e3312035ccc50d9e20ec3c1806b132201ac66286cf10761e0c023829f15024e3c9748c9105822792035ccc5088e01bc023806b15024e3c64880c9858235a2037cae5198a1b3c14181ad197e1ae44218805088e30ac949806f026e0cec5a5819915024e3c7c48c91040a31ca037c00d15ca331436788410ec20b6c15882dd00de20ec3c190e70d7220e43f88815129e42ec3d486f10d461a9410e83d70f3a329c064818d09aa41b20d6cba90c62171c3628ae5198a1b3c4208761088e254c2f88283185642ec1a59283035a324428e851b265615cc155945f169506b66628447271e0664540419184a62a04833813d1abe1b3c4498845050606b439f8b4a81ff2b941488525198a03fc8f7865b0cb22d2c63980b321761a9484340ff99222a040a189171989) (ReplayFast.packedGroup 6 0x504c1ac8ef7078636e40ed8c3a808b045462c819918be027408a8c59008a12c40898a5303823bec9a081371526224c09585348227027408a8c59008a12c462f86cf107620f43c1814714a615bc0e0813702260daa0a3c4b10db6073c0ad83c9028d056e0238d7b176d051e77d8a1f0be60a0c873833d1789011662f809d008a2474367883b1042317432b8b2682570a0c160404598be045462c809d123a0014367883b0f06208402286550256011c6bd8bc28257000414f81a5023349ac0fb8554808b00140008bc9008a439a08ac09d18be2474367883d022a1ec43298c5c822b317c9cc8acc813b027452c858b16aa317c48e809d14b231643678c07108a1eb44218805107a1ec432c8c4d0d76246412790631dfe404c2da822b0b320c5c07e82aa813b317c5aa811518b204640958b27013a1eac0a3409d8962317c367883b0fee1f9c04e8c48828f1b3c41d87831012310448b89550a52095a095cb27016639e40998131025504ce1a2930c825702cc70b85552836122c095413182a229d2095c3af09e1046662f8b5518b21b3c41d891d10f630fa08ad1ff18b1044e1458acc820f163c08c403b800246cc01d41058452151412640d98d9e20ec25888210dae4faa065c35f0785030e882885f0e9e416205acfe31fda158475740a58da6226204fc6bd0d722e549c78a2a811f3efc2d8408b9476195c503408199ba0be466f4059853229e202bc6bf1459015600286cf008e20ec141805500ae27049f540578f06439a02ac053008e0a0c002920d242a044ca1b8bdc80a702049e48005000230048198045850617d2020c4b11c861b3c023883b05061e0c41090e706d6336432a831c807700141d3800900020f7c02b40378002395401b80e1047e08f401d8045001248341658040808b483401b80e301aa01142219193005e3602022c001006e0a346688e5501c20b2c11f823d007636941d3804187461aa42f74037807600140008e5520d6167c9e985a72396039427284e9210a040c16580370d5e1aa43ab91e30746016201fc30f002100ee3588036800b0004002859f003600ec06c80050b3e006c0009249007608642bd81e3007e1ac435487630be900fe0f180010be22b2c2b9403ba4922fec7614005800200142f74037800217ba002c6b1077a001407180d30d6209ec01b84dd007606641318001007e01042a881f707a9010600093de807f15542ae403b974600042fa84e709ba034c07285c70b961aa495c846d00a645cc0dd896a806f1abc1228575000a2e8c07183c70d6209ec2e386a90002395401b877d09b212dc6c08691066a423c1418f3f0256076c092804526b60f1401d82b5104500ee38692a71872020480c403781a613ac34784ff09fa06647bd40058d6209ec2e386a90d5e09140008e5504824ff42ba80371c761a440028ef7020a0c2a002c009000900de120827b019e0f6c094800585a20152000cb55287a0a0c3188741007600046b383a70012027c002400180761d045aa8017287a0a0c31b8631007e00dc00093c91c8601043c586dd0103320432a8cd28083439c6004001a4ce11c47218283198220ec3c187e70fee0d941b590e70d4a1a6409b89c10d96010404784950ad6034c7ad8407147a07249b885630001010619e8a3f065e0c7201fc96f27520d3c139403780821d04a1e803b16aa005c14e82830c6e18c417586b306960d74724811520ea463c221803f01ca034c0718f5b0f22020417a93710ac6375c85d818702620db462f8c811be60dfc065810705d214940d980370cc101063a0943d00762d5400b82830c6e18c405a870d0b3e01040408f8d1f42022c0528c81094640ca052d2150225022e72180a51cf6128c5ee40818e16485406182c70226200c04585951779010605a8741287a00ec00b82830c6e18c417583af030e01042208443071605cc0698f5b07124dc42b180cb026606cc6fe4037806e089c08b87250c261c7437e814719ee020494a8dcc8267110401781eb08861e4483a859f05b204dc07b8a99020f11947da8e871eb209f475640f791261c2a065c55102b9010601d943d050618dc34480cb0aa2010403680f71c3a0c2a065c689287a0ebc00b829b053a18dc5498333044606c401140b580761d0400b943d0bda0a6c14e82830c6e18c429089c7007e21d41c08551008202d469391cb03d102d605a856300d901066268c5f0926400a01fc441231e110c01789f080772d54a1e85ed05360a7431b8631007e00ec8d08359138e041c02083851ca2251c43a4041a87a2d5401f803b06b217b48d0829d0536041c31886370a4201044e38741002e032c099918f136621d47ad84db092e0e041c9919509620f142a881c5139104cea1e829d053614845aa80170c6e18c46d3857d0aa23adc0f18e290ae60bc415f887481971a240654107843226cc12240cb816a4dc46f440b59b6215d2020c5631b624a3201dc631002e50f414d874112362d5431b83a7001200141eb803b218238742b18d5706c63b3c48a8ec924ce0d242248eca807750f45aa80090c62005c14d874112360e9c00283d7251600fc14e82eb0076062402083e5047e0914535403b85d60c142c88ec11a663b2401d80b480830e9c31b863100823df41b1926707260d22020c0090c6233441d3800506ea0f5c31b8dd31a663b2402080b51d82)) (q (ReplayFast.packedGroup 6 0x4d7c05794110426075c132403180e63bec008814d02aa00c44a286b50066031405981cf0912233461d8c608063055477d8017006201e4925826d019501e610480ca80e700442cf80171df601cc385807926b6262c1444079875a0c3c1308ed280d701ac53d876914522e7c5b9824f0e3101ce00b80611df60044037915308e200240529253051201ac4c19055173d013e3fb904f09da12dc2388565163a1a945398f4313b900fe801905b041d004640b91e7002e004400d803f0e2e2882008d10f24d219e4097924d102e005c8f38079018a082c00483ad1cfe0f7c0088e63071e05640b58f4119620b845a0403f80120eb401f40178a02005a01cca7707522faa00bc0391df612fc07d938922ce013c2ad81bf08da04bc05884b7002e01cc0118ffd026e028409183af04c23d8c0448483003620fc0de80e11d4502260a5859f1a7e1c2c3b48059191e5092039c0fb007212fc8b3804f0ab606fc236812f096e4e243bc924d0ef200b451180b122ce0ebc1308d0f02fe038c24c833f0cfa36ba027c04f007212fc05884b71df64e2407d8a23038601cc2e781691e4901ce08891672086126423680e309c606b4039853b0c5e008a039c533075e4cbc3058e6e809f00e425f80ab01623bec25b938901f6493428c946d09061f8c0198895075e06f40bd403980e6423c01c92d328da4934062804f1c92454c24190af01f6459c00d9269025e414428c849b088e02843e88593221220fc0d88217211205340a083af037e0a3454d86170c3202243398c011d2e0ecc77a40898d9e210c42288050f5a0cf41cc93b7056216ca01cc0fb088e00e404480a7023603148a99043093226542368f2701a604bc150811d009e14cc1d0814d01ed047607d803922a6046c24c80e3035a14ec0d983af1505046e6fe80c514fa04bc28d801f005e00ac0538089007203ec22391531252410c151846d01ef0ebc82190af026e055c0e7868b0b3e03dc1c88d5d06460b2467c870a81ef167c69f8769274603da044c67d0111029e07d80a6811303ec04480a7a2ce0312044c03908da410c8a94039896e122407d84bf22ce3bec01c85350a76013c54e81bf08da19f4256864d02460ebc112407382360a8201cc4b7091203ec25f91670d5e193401c8533014d00e607d84bf1df600e4028802304ee25ea01cc4bf0d5e193477d84b70912070c242863b0be601cc07d84470c7612fc8b3826103f60ebc342803880e71abc2f980890d5603ec25f91671df6111c281920b004646b44ce83af058601cc01c84391c32063c6a240399d763ac469980391d81029e2fb80a708dd03ee08e8de101f5052e3e38a7f273229ea08ec54f26be14d43598a7d26b6479c1bb811d0a0212dc2ad8499035e065c07280e303b904762a791e71df63b8429a86b30d5e1aac162893b22a503ee9af935b0296479c2a78a7d0a6a1acc1bb81eb02a6061c1b6849b038a06bc0cb81a91f563a947c58e691da2409422f8221023a05bc7d28f970e5a03ec22b41c58a02156a0e1c6b31b7e39220dfc4551f2906f628c906b0362346c86281e48367059c8a941ada1c205fc28e853a832b4684a098f9f1c421d7a04fc045096e40c40d640438012010c0d98631197206540cc8283013e1b2441d8783037a4d3c9c78a30837b4d3c5cd41b3a366010a0cac043032a06cc31880090b9217cc42581bd037e20ac13c81c7143906fe42585c9249a28720dec043001206cc31881950b9217cc42586e927b606640228309085e06f436381bf0a76142c364883b0fee03c62cf806f231a4c44238867f01e210a434e887300b207c40fc856a837f1e8442593650fb614cc4d69310837b01141d5855505c506ce12f8042832b00ec021418d800246ca061c06f290a1f2c21a8b348087019c619819503662eb45a8895d0d7a01ac004863b278e39f413a883b1072211441e804305161e0c3ca878d0f5a030c5fc83b500de0f2417b8259031a0faa0ddc06b175906ce5d68b21036639f46da86f0836706541e39483077a1acc9dd8274832b01140ca806b14524e3c5c94195986600240ca81b3278e20ec41c878d175a1fdc3f383b10c761af41a682751cfa1e040218c9716a204ec853828718f20d0c03787770a1e109c2c0840b1042092c17b87370f9e1ea48b092090492159a0d9d483001218ec9e3883b107221143c187950f1a1eb431492af00862eb41f586bd27ce0b4c0618bf8832b0654a4193c7107621143c187ad0c5236d41f54195a78e20ec64b87e700121bd4037858127e2065463c40cda6ca12ec06641b1a98e08dc2bb41a5813a0c2a0cdc09d061906461ff9038831b0f1c1de4175816603140998e790262155405981331cf204c406292f3008a25146d7830b0c72066c343863e82e72d54002415d8cb62cc2009c4170089003e00282b7001e07040a9801282b7489c85441479f661b3a095c637211e140492892ff0b92376c25f411598261634533406b86da05d40358c32814b175c016835f0196009c443406b80d630b409c406b8d7a48dc1b6817500d62a1c00486bd0f061e549a782830326520c5fc82931e8901ae1b68175150e2d4408a806b1ffe20ec4228783014a1eb49a782f726b904561b68175022a006c5fc861b15d104561b680091bc20db40ba8cc6822703f412885b4814f139c8c040658a32019204ec0a7015a) (q (ReplayFast.packedGroup 6 0x4e40cd8c7e8063439c5eb40278d9e20ec3f38027008a0164018805b00be006c03794070106194c64f4083a62a1fec410405f805a00c402c816d00be00b4986802d006205b48d080590d9e20ec04182830c5a04dc6fe924d0a76492c28e80b106b5020e183802c80bf4ec41ac91a113aa02c405583c328ce017c31984b70a7603ac0c2405b896205b436d802d080a0a0c6cb803106b2468402c805b00bf0d6491c94671eb9016e01684b7097e02c405580eb030a0f0ca3380ec8063009c02286cf10721fc441d88190f06202401682eb0062020c36d85bd080a0a0c14b80851b2e038c072924d01fe477409b847106ce1a641a983f900b6017c2a688ec81cb12c404140e38d9e20ec04180310f0643a409b924d0961021604186db080a1b3c41d93990db201643c1802d010a03f4367883b0f06038c8748137249a00c2071c02d0d9e20ec3c1805901061b6c20280850b1628ea042c01101c9020e04180591c85020e02c86cf1076020c410865317fd020e367883b07061b3c41d878321ce0a4402c8aee80630164367883b0f0620e4037947f0106439c04280e3006217748f240e381061b3c41d878321ce0a4456f40858afe01ba041c0e30522020c01686cf10760164042947f01f64f4455b40fb80de16144fa40e38d9e20ec02c880902422ffa042c0b3010a37f49254085816604dc31682830619020e367883b0fce009c022806f280e2f8a02cc02d02da17640418d790d9e20ec141862d026e021407183d1004e011407d88d9085e01642a8842281f701bc0138045005a176404186cf10760a0c31692e10f06439c4d383d1082e1064206863b108620143fb849b1bc219ac3b683650d4a0d4c1a880fb01c2033c95c856306f211dc561805d028e16bc2aa824b0b2e061c3e7847d02fa15aa07dcde107a21db496780fb1b6e0c2c6d780ab01b503ee0229021068a3d7430e40e386b2006c51240239df6008a042c1331bb1020e01680fb010a365c041408581f60ebc01380e314460214088811b023a1a342aa8faa823b01142aa853882371104818919c8223155413089f3121903ee01683070d1e378401380450bb218e453081b481ef46846f08f9f032a1d943b680c5890a19bc27e84ea80b3009c2ec866a804f016401680c501ee001c0b68027015602441e98f9f090a46da013c059005a0314058809101ee001c0b686cf108a1eb441d87e70f060a0c14887651bc2392456e806b01f627dc03785e102e2009a02cc11101ee001c367883b0f06202409090e70c5a336400d800701ee1b3c421880510761f9c02c84f91dfe2a3a02cc0f7000e1b3c41d87e70f0601640358c9e822303dc00386cf107620f41488fb701fa194c25887b081fb2b642e889fe81f71b4c36780f7107617642e892c481ef443c01640eba8da394424181288107276c04140e585222ada013c1610a42491492080270476478c83586a901ca06741d140e3805a1764176817481a7036c0d340c38aea01ba053cd1b00dd00c635d8a26805b47fc0168b1120e647fc3c18d07154500b601691ff0062029c25885890afe162c03792d3076a04b450640a7805a019c8ff80a7018601bc32c801b1669030e36788450f5a210c402873106da0ec459189a324664c949db825301fa0c5c04783a50456165c17340a78062019c367883b0bb247fc016882111aa1b4c141806f014e22b44d18def1645029e369806f03de098409c931303160e84926899b19c900c603386cf108a1eb4421880510760db42ec91ff005a00c44ba81cf03de0ec450a89a1163e23141f683f10eba48cc18b822b221a0a02018c1cf23fe00c43b9402d805a0efc09c801b23fe1b3c4218805014350c450c8eff164500c62ec82da805b00b401891ff167500b60a893ad00ce073c92683590b3e05e40508dfd077a0f647ae920b07ba00b42eb83870f8612140548a7481431b3c41e80c3107500c6050803080d717142c78a5e806314948ff8c57014e01ac01840a7a71e2832050d44500ce47fc0e786cf108a1eb405080a700de077c0a4887d019600cc0a78d131645029e29284b10ab2521418040a180ce1b3c41d87f70fce51141a1806f280e0114280920b119a39441ed80a1019600cc10d811f0d5e096c46d40a18392076c5219208810f19644314073825e001c043406d80de1b3c41e87cb06021f942c09399159d01ae367883b0fce47fc50c8b3b02862282030c08119c5013e3ff9272807300b40114031803601ba00bc06d08d60112008d09521cd001e00b807300d603ac003801125fe09ac363812f075a098400485c92366119c68793271d71004600b800700c2402c039801114f601ac03780310d9a013c41d400780d627bc0398007002201bc8a9847100720e6c82a406b80d64d6c2a78073002e031437690af21120da2035c50100d502261a78c0080d7005c0088efb05124d040188073000e02246d780a100c201aa050c3df0b3e39fc33e8fb8811312dc00b80111df60a249a080310b3e4d6c2a7853514fa001c24c904306fa17dc0d780091cfe3e02039c0731df61d2a03cc57f105221a42d840738022001c00b935f0b3e00c41ef8072806300c43854073875a21347c0403180c21da2003c01100e600c42818efb002e14ec6fe86af0a3a01e401180070166073c72882670195001e77d82152496001c72840798a06) (ReplayFast.packedGroup 6 0x634018c0350062016201ac031006a009c5a8403580620a8409c80070d9e20ec3c180290c72009c00480430516516c1b5803500361da42cf8f0a806b04dc6fe8007008a1db45fa8f0708562f9a018c04700860a2c01886cf10761e0c020836b21ce0c44421880510761fdc02f8a3d17da097403740318082010c023828b001200a492980450d9e4c4441d883d0cbe1e0c873836513821a8c34f8035006220945e840418086011c14586cf1076210441e87830ec20d9434f8055008212c401a813910960024014804318260cec16e806900ae494c0224057888e1ba42a891b304de1a3400b4041808e010c14586cf10761e0c1b58137249a015409c884b0082002202ac009008e010c14586cf10761e0c1b5813706ca1a943fb85c90052006c095806f008a01542f991b30a7a37f42178ef901e219d202ac04305161b3c41d878306ca1a641b580550286290460f40558962010c14586cf10761e0c1b2835106a61a64351836b108a1eb44218805108220543b087e70052294415e889714e20cec9f290fb028a109c06e945d05ba0c84123840b055a112c4888600808f011c00480291982210c40283090141011e09c8055008e12c202ac139050639f40148cc1107621043c187e70ec20d941b586a50d320d44023805524a6002202ac3550aa2002409c884b236600a43748045133604dc2e4807105064e7c31d8043262219fc34089ad0b760f9c6ab856300ba0b740748db100aa068c07980571e8a3afc774822b04e1015e1f4810d2196045202acf471be2394c76840478506002419e884b0083172450e402b804e06ea014cde1001100662e793fb01a2038421f4011800e003e0008118801300440358019001e00a4021802b0002020c00c800f001228f49c78be280130044021806b0032003c014802b0002395400486cf108a1eb441d878321ce43a414191a30be21ac435480411ea2307c52383c713b625040c08177064e0e8a020c011008601ac00c800f005200ac00086cf10761e0c87382830be216dc8d190e910720af4538805714f100ae367883b0f0604ac015804128b6286441d87831ea22cea020c08b271e2c2c32b8be080571b3c41d8783038204dc1b58283019100a6367883b0f06015419c805b0081003e00c806b002200140078029122e050c50286570cba298a014c0050d9e20ec3f3801b00de22840a18a190cae2a3a007c011000a006403586cf108a1eb40218029001e307c015824f21f62cea015ca0f0cae29b2014c011000a478403540198022006400281ce8033004403586cf10761e0c00c829f010e011c6bd8a3e803300443a0819900d61b3c41d8783003200a401580471af60ce2015d08f0bde140456587a10b9a482c0194029802201ac00c85250e82066400486cf10761fdc14f81031b0201bc3aa89030a4a086c0e49101191232ca00cc74103321b3c41d87e7012600a400c802b0122025406a80d7284e46c44358755006e074496a806f00fa228405a81b9194901ae008804300d60664042806c810f3a5442e406d8d9e20ec3c183011042259c081806c810b12c442e800703a901ae008806b008e0a0c06c93eb067a1c32035c6cf107601ac18088210036390a035c6cf107a12c41e4806b00dd020e003811880db1a7c368935716ad01ae008805f800e146429a853b002b0b042aa842f03ee1a2404f4011804e0044543858b002a1b3c41e802716fa19243d840158022010c0138a8700b200541278c32802b009c6568b7d131e3c24003804519961b3c421880510761e543c1873d0caa162c4ab82eb011e16d42c987690b32166c27b8da71a362fe40e48c33051e0d3c49e8015212d01660138ab08023002402c801100da009c1ac805f0d9e01ac41d406d80120d640c8405f8962019445c401180be01640138bf90d9e20ec3c1801080bf017c367883b004e01ae5be8f091041017e0138e0080b3073c367883b004e010c02f849b00b201ac5fb8657161901ae367883b0f06009c033d45b16a1016641d802716fa010c410805900ce30ca02cc02700b22c32033c02719960bfc5a8405f804e2df45978e011041016641d8783004e0c0ca2d8bbe8087019c02c8043039e2bbc5518a0306de41ca021c06b008a017c2e4863b00b20ec40cc804314060db436785f31082210c4228ac90506483456f8815100a1eb485d906315d6485477f86a308560c94300406ba4a6017a033c06700b2017c066806f007e2b7a033c059000a017e0138ae880b3009c57480590d9e20ec3c18abb00b7439c141815a80b30164501938f15b9016614f804705061b3c41d878321ce2aea013c0270d9e20f402c805b0a32352c037405b80b214ec09b80270cb21624397402da49a01ba013c0271826016c0138bdd004e01640168c6d00ce0d6435d86c910761fdc41e884500be01bc03283ef14cd017e013820f19ce0f2202dc02718da1aec0b18ad680b3019c367883b10120164141802700b6021c609802700b20a0c367883b1012016c04381210fce1e0c016893118fe01ac873836514ce2f7434c809d2826103c185405b8d9e20ec02c8283018e009c43d8c6680b312c4013805923de2b7434a8ad680b3016401381390d9e20ec3c186530cb231fc56b8d070dea2f7202cc02d004e5084367883b0f0620f42ec806f00da352c02c8ad71a0e2f7202cc653005a)))) (q (q (ReplayFast.packedGroup 6 0x864077407f814200ac0208017060e167c0fe86850d160eda03dc0ab09620d6402c80e50a4500862798044802f00ac1e38017031a0a0c01b80090042014e32c805e806f1a7c17e80670f0a1bd407040219bc2037400485b9050612c4066916c802f0f1c01582830082001404280c70042005c0ef904905720a9200bc01703e600da01cd01900e1005e1e3802b050601040028085018e008400b83c3007202b41064021801212c40108833005100e6002835f054900de03780050056031c04284b107860724050808b0fb100ae00d8017005605cc108930d25e607cc3478052805700ac2808039006e0014979801b1af20f4416f81671e2200ca01bc039008200140048653003601bc36984b1078e0c1c19a803680ab12c41e3835907861b7480c81c90e86015430a8200807300ac92992f300720fd40c983db01a63e7a01cc02b24a64bcc3b2801700721acc35686b106b20d84093864d1b72245417d8331237e01361d380ea8073494c00d946703420f0a015c02b02e60022015c045003601bc1e380390082378406e85b9009a00ac01882830bce203c3f6940680630fd407b81928057307c015824f07da1e9c11c8030809b105c02b4039878e18ec00d806f20ce0104368800501fa002432987b10fd20024a038029983e3094015402181c644ec03840178462008443b823100420d141a380292342039c1cb8335078e4cfc01c83592342036c6f08daf078636e40cd864f03b2076c3548c3b009a135c26f8f05002d00e60b98009008202140328653096200de80c806680530ca4010c231016a00e405a8021046200248b78091261a0c1c1418db71b5e031c03282d4804305cc000802104620344087826504c606ac0cf829f25de188c0cc83e307be1e4418d8d81065a4c441c28207005e207c09a80370c4e11140508f3b01b900861188021016a03440008231016a00a401ccded07c500a606b8029046202d4977831b07c63bf4032807b030600e403f40d7816a08c41f1930d1bd900a605a802900f708c41f1807b1bd900a62588009046202d41ef87d707c63bf43c880d71bda0c1c1418e0b008201fc496802881a345bc34840b5846202d407a8262816b02d411880d104ca03d6080830a81a34bbc7268ba3034a05cc020806509620024373806a80a702341ff941a804308c4087826504c64bbc0108053036e02d43bd8e771bca034205ac1730169014e118810f04c600840b98053016b0624183807b040e4712029c231021e098c010817325de188c2838f5d0ef639dc07383e509820db4029864f00c9014e087917f008a02d47b08f851f223e341718d6b0632214c81380f51cca388c08b81048043008411883e3065a1a24024d42d00d50086118810f04c64bbc31183e30f220cb4986830722264304010845900920372008c01100821b44004865300ca03f4088805302160112088c5931b4e0282029c04100220024329806501fa1b449e1810d24d2014a086d3ed025d014e050805b00de014c020410ba78620d440292fb06e2038a07ec0110082002432980650036419c050859f048a12dc27680410da2445a032c06501fa040e00d859f048a40e207ec0650022010407e800881ff010407ec05d01f7001c3298d97050640cc079c57f0ada01ba032c04100220024329806501e6019c047805d019224aa079c05f01f615b4079805a81f7019c00880090082194c02d858900821b440798d8f0e2a164c9f680e881e7010403780a12281019602080110012194c03286d10112032498180f1852201aa032c04100b60d64032806f0142014e288901700bd0046008808700a503b6127820280130024666408980120222029c00900a503ae004821c81d300244f740e580120bba071c009073d0386004810a81bb002466840d98012224206ac00910390346004874c819b002446540c980121caa063c0090efd02d600485e8815700243f540a180121c2a04fc009199102460048db2811f002473f408b80120a9a042c0092515020e004894280fb00244b74079801225a2039c00917d501c60048c1080db002450b406b80122bc2034c00916b1019e0048c3880bf0024640405d8012300202dc009196901660048bb480af002465040558012293a023c0091521010e0048b4080830024669403f80122b1a01ac00914ed00c60048ada8057002453740278a3201ba004c009006a009a014c67111bd009e015803f004e02cc9c4868f0719009e0208027006200a46638bf918f21ae483c834f1076210c46487f7100a04dc3b4806f0b060dc40228027186601bc0048043192e01cc65682530e31010e015850f00f1010601380310e4200ac01f80290012010c663895717f231e47008c330d7241e41a786cb1076210441c884511921e0c3f887ad026e0a3c8738283050a32b402385930e32413c121824709de0cac1e58040808f0c1c19a868507e236bc121869b015a0852020c58911fa413c24f84a909ea0ab428985c1085a0ff201fc02b0012181c367883b0f06010c0138067004e2fe4018c009006200d6303802a806300ac00480270dea01bc01f8cac805700d40138ab10d9e20ec3c1802b0052009c6638a8717f230cc65690e921ce2a7c09b828313d204e40038dfd008a18e4220842b1f363f640dc824f1dcd00ae01586cf108a009c0188359150e0fbc61940358012) (q (ReplayFast.packedGroup 6 0x11602b8001000e01bc022805500d2002432d81090bd5015602b880b00aa007c004839d00d101be03780558002001c369808500aa0362037c0570002001c00f800901be010c03d80dd00de027c084840280df010c8ce8471116e012a02bc001000e0024031806701b2011c0358d0719fe1e2402088050092022c77f405181e60572024c003006d00ee2a78edc806f009c0258ec30067012c01380c2802300cc01b80108053009c01d4013826e1b54014886922750006024800100ae12c400986d5106a1fb4825805a80930124006805c809300040098057020e011a000c06700ae0124006801300a212c4037805f0836002400085f5155a0172037c29f221e0272028c04900260034048858700a20224981405185061d4408440498026007c028805700d20124037895f01da241a037c69f00b601ac296804680a3015c0028091003e004c3d887e900a2348c712807280a3004c00f804921e5004e02880130cba01a2009c01300bd0146009805f0cb21954004818d008100f60008d62802701bc0418051007a002432980410db60d3c02b80131b8e14c40238137027e02cc09980e91cf229d2041c03d0012196c031806880df00f4004865b00d1014601e80090cb601a4002805100b9018e002805c80a3016c02b8df7221e011a01ec29f007a016c02b80470286018c02e403d807a010432b800500d100f692985510c0e063469d811b00a2013490680dd01aa01ec01e4051a366012ca24404d81161d647eb403d8db61b5c0218035184e050c076403b807a004201cd35f01d1008e0e48593014d004602891eb00dd001600280670022008c0508173001200140208653010a007c01c402380ce02840238173001200140208653010a008a01cc0490105001600293cd02e60284a098dc321360ef41e0866f0d661ab41b08039285e025411682350076025c3b282fb0099025684d866f279a036c71d8095061500e60b980091bc203742dc800528260ef41b080a11b864f3401c819311b900e6356834b0d6611c400f87db014a00e204ac3bd06c20f046e180cf0146395c01c8e3e8047012401140839652016203bc04b00a10156025919c8093026c02b403d824a0bcc4c3815e805f042481b402b8a16009c2ca857f05c900762c4905f026e445c29b810d004100360508395001702840e78de101ba002c017800d0012012436982cd00d5002e024808b003a015c28784b10142073c00680090cb6002c51c919c8017037400e8057096201243698009001a0b34005803e803b001c02480a1039e1d6402a8a61018a01240458759000e0284a2281cf005600742eb80cb0c9a075c1369239007a19f40548131142100ae00380a1039e01540159445128a25c41ee85550d5e1acc05783bd25ca04c202ac0a11bc2073a017c02f096100c604a8050805f02840e7857f03aa009c9188031005e032c74580b8801b0284034400b80921604006800b078e504c02c400d852a196c93086d30091002e14a865b00921b4c2c0926100b2196c02486d30b021b743c583e10fea4ecc3f9829524c2143c1ac913b203240dc4af836501f20cdc20e8411027604fc34c8351078607240059209043e1334157800d055a153404140498062511405081cf015601dc024805500a213a46c440ab87860f0435892e480ef02840e7802f00ee0aec71f83c280ef01dc8aa805480ef01dc067919680ef039c03b823112f201ba017c02f00720142052c08b00b6039441340a1814200c400283c0814305cc00486d30afe029402080a100be196400283bd21360f041a5866f0ce2075c1199302814b0294050805e814b18ec03280570a1e022c80b405580620152050c0050396040a04ec0130011026e0a18046812f0f44453408d804e14da045c59500b50116224804480ff13dc022407b88560112037c57700dd01562bc806e80a315ec037404b891601ba024c48d00dd00ee0f0806e8073123c037403783c601ba018c1df00dd00be28f806e8057175413f40298daa1cea011ccab017a309200fc58b008d006e20a8044800b001400d801100cd006e00280230036378406e801f23420f6c1ac83c316aa072400485b900520c2c18683471c760a0c06d864f08e21234037888d014215a46bf87f880530014011801b003e0d641e183d907b6468404e8a451a3e0c14028802903c6026c46184ad04ee012c33e804880530014011801b003e468404e8a4516aa0f641ed8f4c803f0014011801b1746245409e802900561bd40f6801f092100ae9b88a44803f378409e86c7122a00bc00f851b091e4ccc05b84ad03ea028433e83731f5900a60028ba30046006c0c4830d11661ac41dd86511a3600ec308401b9bc2037400d800700560bf401880f7050607b404a803b001216e404690671905008e0028029000e1d94018802b01ee07b404a803b011a0294011818911661acc1ab4023814a0254058803300460494a04402b868e4a02014cb55002f014c00440058056005c0028cb90012014c00b8005197200241e3802901e200da014c0051bc2037400b8cb9060e0cd401584b1078e00e401486f500a900a600484b10f3600a202ac0051bc2037400b8cb9001216e418383452842066c03d88b2800b010436880050056031c00b8307061a025c1a28347066a508403f8055116604f435983bb048a15f202acef700aa) (ReplayFast.packedGroup 5 0x2e034865d00bd002600486d3011600340058cfd0069002e004800d124a011a004c0030002017403e805b0116217428886ff008d000e0058047003e0024009805f0cb2000402d800300ce005c0348005012201741f087f524e6009c0168535026e04340118caa802f0bac005801300a9002e033800b00ba024400080090026017c32c805b00f2162443d86dd0f4e20043c58017079a0f2c00c83f1003648cc089890909de009c6839419045d006e00080390005006603380010006094c01c401780160244033800900ba004c02f86590b120f843fa86dd0f2e000402d807d00f2000c00b80e9025e0544430808d005600ec044808b131a4ffc2398269203244ec8c3815d039a270a00bd41d00cd000e00d8019011615fc36980030012005c1f092d10fe21a8402d40178026005a00dc0130012006c02f40198026002400080270032001400588c7003e017c00d802f003e000434f80e10212220c01088030b6900660488013001201ac12a805e8027019c00e8013003200d4019806c8033007400c808b0da6002401280690067004c00c808b0da6007c00180090cb61ec482993b30fe60a549ca8364804b010c32d8cfc803b004c02d8047000a0064009805d01c2013a00cc013000200640028027003e0024034810901c2506454280851006009401940198122000401380130012019c023805d01c2006461280bf0ca6072403b80408033000402d80070026038402e804700f2019c00c82eb0122007c00483cd0796007402086532066239470380c10522166403f822e803b004c0708001000e000c025919d006e29847ad86391dcd0066048801300120004013801f283201a2009c00b01220004003800900ba0224009804101f6014403440138002001c005808900ba02440018013016604cc4678e79006e04c42aa804c8027000400480690212196c0ae90e70afe1e1c024880d00ae0022001c0450016018c00980b30002001c00480ff01b2000c00c804902621d640458555075e3ea2009c05f0b120114005801d011e01bc004805f0cb243cc033801300b100760228063000210940328165003a1b142e7866d0c4a18d49eb401d80020114031806500b60074022800b012200240388255007d007600480530002037403a80090b7201140b2806f069e002c048805f019214fc00e406f808a002c02e4063808a002c02e806900120a540318001000e196c064903280c70d3c0048069052a018c427804080c7378406c4057a4de0372022c045003e015c004805f0cb203c4819405780c6011402ac04700d2017c04c810900ce038402a860d067601aa02ac0010da6009c05d80810a69))) (q (ReplayFast.packedGroup 2 0x9c00a80bb0022017c005806901c2011c010809900c20302008c001004e004c001925124a6423c2e685cb08a607fc0088028802b00240008027002621740014013812600c2006c00900060004013853b0a6a001c00a40098012002c00180011df6001c906885d0eb2022c0708a6101b23b947cc82f90099) (q (ReplayFast.packedGroup 1 0x4bc1d480108017000c00480010016003c02f400b803e00240018021000a011c070805d0b6a20043c193cb21ce0104141803c8013019c0008009001a) (ReplayFast.packedGroup 0 0x18001010e002400180010016001c9a0800500fa011c549805d0a6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35073 : (runProg 6 (evenMask 217) (s35073,get4 s35073 0) p35073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h48 h52 h63 h64 h84 h85 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z677 u30 30),(R (R Z4919 u84 84) u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1700 65),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z7046,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z4068,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z859 u85 85),(R (R Z5035 u63 63) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1898,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1898,Z1898⟩,⟨(R u120 Z2911 120),Z7278,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4431 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1101 u30 30),Z5217,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2068 120),(R Z6729 u52 52),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3359,(R (R Z7527 u28 28) u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z543 u107 107),Z4743,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1372,(R Z5455 u107 107),Z1372,Z1372⟩,⟨(R u62 Z2354 62),(R (R Z6859 u44 44) u98 98),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3563,(R Z7738 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z716 7),Z4955,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R (R Z5617 u96 96) u107 107),Z1735,Z1735⟩,⟨Z2658,Z7121,Z2658,Z2658⟩⟩,⟨⟨Z272,(R Z4150 u84 84),Z272,Z272⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5071 u84 84) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z7337 u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4519 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),(R (R Z5245 u96 96) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,(R (R Z7595 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨Z579,Z4780,Z579,Z579⟩,⟨Z1392,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1392,Z1392⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6883 u52 52),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3612,(R Z7756 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z754,(R Z4980 u96 96),Z754,Z754⟩,⟨(R Z1815 u107 107),Z5664,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2725,Z7158,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z310 7),Z4223,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z943,(R (R (R Z5118 u84 84) u96 96) u107 107),Z943,Z943⟩,⟨Z1977,(R Z5833 u124 124),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7434 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4588 u63 63) u127 127),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1205 u56 56),(R (R Z5283 u107 107) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2202,(R Z6791 u52 52),Z2202,Z2202⟩,⟨Z3456,(R (R Z7643 u28 28) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z595,(R Z4832 u96 96),Z595,Z595⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z5520 u63 63) u96 96) u127 127),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R u57 Z2521 57),(R Z6899 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,(R (R Z7808 u44 44) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z807 u96 96) u112 112),Z5006,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1861,Z5711,Z1861,Z1861⟩,⟨Z2837,(R (R Z7236 u52 52) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z330 71),Z4347,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,(R Z5168 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6075,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,Z7469,Z3318,Z3318⟩⟩,⟨⟨Z493,(R (R Z4706 u63 63) u127 127),Z493,Z493⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6833,Z2310,Z2310⟩,⟨Z3512,(R (R Z7689 u28 28) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z641,Z4879,Z641,Z641⟩,⟨(R (R Z1602 u96 96) u127 127),Z5547,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2579,(R (R Z6978 u44 44) u85 85),Z2579,Z2579⟩,⟨Z3696,(R Z7837 u44 44),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z683,(R Z4924 u96 96),Z683,Z683⟩,⟨(R Z1706 u98 98),(R Z5598 u96 96),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2642,Z7063,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4083,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u26 Z873 26),Z5047,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1903,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1903,Z1903⟩,⟨(R u128 (R u120 Z2921 120) 128),(R (R Z7288 u44 44) u52 52),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4466 u63 63) u96 96) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1125 u85 85) u118 118),Z5224,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R Z2078 u112 112),Z6733,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3376,(R Z7557 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z547,(R (R Z4750 u63 63) u127 127),Z547,Z547⟩,⟨Z1376,Z5460,Z1376,Z1376⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6865 u44 44),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3569,(R (R Z7743 u28 28) u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z723 7),Z4960,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,(R Z5626 u96 96),Z1771,Z1771⟩,⟨Z2662,(R (R Z7133 u28 28) u44 44),Z2662,Z2662⟩⟩,⟨⟨Z288,(R Z4159 u84 84),Z288,Z288⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5091 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1936,(R Z5803 u107 107),Z1936,Z1936⟩,⟨(R u121 Z2955 121),(R Z7370 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4532,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z5258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,(R Z6762 u52 52),Z2145,Z2145⟩,⟨Z3427,(R Z7607 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z583,Z4802,Z583,Z583⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5487 u63 63) u127 127),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6887,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3616,(R (R Z7763 u28 28) u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z770,(R Z4985 u96 96),Z770,Z770⟩,⟨Z1819,(R (R Z5671 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2757,(R Z7170 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z317 7),Z4240,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5858 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7445 u28 28) u98 98),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z467,(R (R (R Z4619 u63 63) u107 107) u127 127),Z467,Z467⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5290 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2210 u44 44),(R Z6808 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3471,(R (R (R Z7650 u28 28) u52 52) u85 85),Z3471,Z3471⟩⟩,⟨⟨Z599,Z4838,Z599,Z599⟩,⟨Z1554,Z5528,Z1554,Z1554⟩,⟨(R u121 Z2538 121),Z6912,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3658,(R (R (R Z7813 u44 44) u52 52) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,⟨Z811,Z5013,Z811,Z811⟩,⟨(R Z1865 u98 98),(R Z5719 u107 107),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7253 u28 28) u44 44),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z334,Z4380,Z334,Z334⟩,⟨Z1049,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2023 71),Z6159,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z7479 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z500,(R (R (R Z4729 u63 63) u124 124) u127 127),Z500,Z500⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5431 u96 96),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2319,(R Z6839 u28 28),Z2319,Z2319⟩,⟨Z3521,(R (R Z7695 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨Z649,(R (R Z4893 u63 63) u127 127),Z649,Z649⟩,⟨Z1614,(R Z5555 u107 107),Z1614,Z1614⟩,⟨(R Z2585 u58 58),(R (R Z6993 u28 28) u98 98),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3710,(R (R Z7844 u44 44) u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z4929,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1720,(R (R Z5606 u96 96) u124 124),Z1720,Z1720⟩,⟨Z2646,Z7075,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4102,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u26 Z879 26),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1919,(R (R Z5767 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7300,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4478 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R (R Z5234 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6740 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R Z7584 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4762 u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1381,Z5465,Z1381,Z1381⟩,⟨(R u62 Z2368 62),(R Z6872 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3579,(R (R Z7747 u28 28) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z739 71),(R (R Z4965 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R (R Z5641 u96 96) u124 124),Z1787,Z1787⟩,⟨(R u120 Z2693 120),(R Z7146 u98 98),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z292,(R (R (R Z4186 u63 63) u84 84) u127 127),Z292,Z292⟩,⟨Z924,(R (R Z5102 u84 84) u96 96),Z924,Z924⟩,⟨Z1949,(R (R Z5812 u107 107) u124 124),Z1949,Z1949⟩,⟨(R u121 Z2962 121),(R Z7401 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4552 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5264,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6775 u44 44),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3437,(R Z7614 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z587,Z4815,Z587,Z587⟩,⟨Z1447,(R Z5504 u124 124),Z1447,Z1447⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z6891 u28 28),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3627,(R (R Z7768 u28 28) u52 52),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 Z776 48),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5685 u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),Z7195,(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4313,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z969,(R (R Z5139 u84 84) u107 107),Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7449 u28 28) u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z479,(R (R Z4646 u63 63) u127 127),Z479,Z479⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5302 u63 63) u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z6814 u44 44),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3495,(R (R Z7669 u44 44) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z621,(R (R Z4858 u63 63) u127 127),Z621,Z621⟩,⟨Z1559,(R Z5533 u107 107),Z1559,Z1559⟩,⟨(R u121 Z2547 121),Z6927,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,(R Z7823 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,⟨(R u1 Z823 1),(R (R Z5020 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u120 Z2855 120),Z7262,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4392,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),Z1082,Z1082⟩,⟨(R u48 Z2035 48),(R (R Z6555 u28 28) u44 44),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3333,(R Z7491 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z515,(R Z4733 u84 84),Z515,Z515⟩,⟨Z1358,(R Z5435 u96 96),Z1358,Z1358⟩,⟨Z2336,(R (R Z6844 u28 28) u44 44),Z2336,Z2336⟩,⟨Z3531,Z7713,Z3531,Z3531⟩⟩,⟨⟨Z653,(R Z4904 u84 84),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5564 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6997 u28 28) u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3716,(R (R Z7851 u44 44) u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z707 7),(R (R Z4936 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1728,(R Z5611 u96 96),Z1728,Z1728⟩,⟨Z2651,(R Z7085 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z267,(R (R Z4118 u63 63) u127 127),Z267,Z267⟩,⟨Z887,(R Z5061 u84 84),Z887,Z887⟩,⟨Z1923,(R Z5781 u124 124),Z1923,Z1923⟩,⟨(R u57 Z2941 57),(R Z7320 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4509 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R (R Z5238 u96 96) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6745,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z575,(R Z4771 u96 96),Z575,Z575⟩,⟨Z1388,(R Z5471 u124 124),Z1388,Z1388⟩,⟨(R u48 Z2406 48),(R Z6878 u44 44),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3606,(R Z7751 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z746 71),Z4973,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),Z1794,Z1794⟩,⟨(R (R Z2716 u84 84) u124 124),Z7153,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨Z296,(R Z4202 u96 96),Z296,Z296⟩,⟨Z935,(R (R Z5113 u84 84) u124 124),Z935,Z935⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5826 u124 124),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 Z3020 57),Z7420,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4570,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1187,Z5273,Z1187,Z1187⟩,⟨(R (R Z2186 u98 98) u122 122),Z6787,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3446,(R (R Z7628 u44 44) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z591,(R Z4824 u124 124),Z591,Z591⟩,⟨(R Z1472 u30 30),(R Z5510 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,(R Z7794 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z785,(R (R Z5001 u63 63) u127 127),Z785,Z785⟩,⟨Z1851,(R (R Z5697 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u62 Z2789 62),(R Z7200 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4325,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z982,(R Z5153 u84 84),Z982,Z982⟩,⟨(R u71 Z2010 71),Z6011,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3182 62),Z7458,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z488,(R (R Z4690 u63 63) u127 127),Z488,Z488⟩,⟨(R u121 Z1274 121),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z6823 u85 85),Z2295,Z2295⟩,⟨Z3503,(R (R Z7682 u44 44) u85 85),Z3503,Z3503⟩⟩,⟨⟨Z629,(R Z4866 u124 124),Z629,Z629⟩,⟨Z1590,Z5538,Z1590,Z1590⟩,⟨Z2560,Z6941,Z2560,Z2560⟩,⟨Z3677,(R (R Z7828 u44 44) u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z165,Z4055,Z165,Z165⟩,⟨(R u65 Z845 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R (R Z5742 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2864,(R (R Z7268 u44 44) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4418 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1092,Z5211,Z1092,Z1092⟩,⟨(R Z2053 u56 56),Z6716,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z525,(R Z4738 u96 96),Z525,Z525⟩,⟨(R Z1365 u28 28),Z5450,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6852 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3547,(R Z7727 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z665,(R Z4910 u84 84),Z665,Z665⟩,⟨(R u1 Z1668 1),(R (R Z5576 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,(R Z7020 u52 52),Z2629,Z2629⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z678 u30 30),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1701 65),(R Z5587 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z7049 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z191 u84 84),Z4074,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z864,Z5043,Z864,Z864⟩,⟨Z1899,(R Z5755 u107 107),Z1899,Z1899⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z7281 u52 52),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4446 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1102 u30 30),Z5218,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2069,Z6730,Z2069,Z2069⟩,⟨Z3372,(R (R Z7529 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z544 u107 107),Z4745,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1373,Z5456,Z1373,Z1373⟩,⟨(R u62 Z2356 62),(R Z6860 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3564,(R (R Z7739 u28 28) u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1737,(R (R Z5619 u96 96) u107 107),Z1737,Z1737⟩,⟨Z2659,(R (R Z7129 u28 28) u98 98),Z2659,Z2659⟩⟩,⟨⟨Z285,(R Z4151 u84 84),Z285,Z285⟩,⟨(R Z913 u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1930,(R Z5792 u107 107),Z1930,Z1930⟩,⟨(R u57 Z2946 57),(R Z7349 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4523,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),(R Z6756 u98 98),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3422,(R Z7596 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z580,(R (R Z4783 u63 63) u127 127),Z580,Z580⟩,⟨Z1393,Z5482,Z1393,Z1393⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6884,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3613,(R (R Z7757 u28 28) u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z758,(R Z4981 u96 96),Z758,Z758⟩,⟨(R Z1816 u107 107),Z5667,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,(R Z7163 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4232,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z954,(R (R Z5121 u84 84) u96 96),Z954,Z954⟩,⟨(R u7 Z1981 7),(R (R Z5834 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7436 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4613 u107 107) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1207 u56 56),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2204,Z6795,Z2204,Z2204⟩,⟨Z3458,(R (R (R Z7644 u28 28) u85 85) u98 98),Z3458,Z3458⟩⟩,⟨⟨Z596,(R Z4834 u96 96),Z596,Z596⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z5521,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R u57 Z2522 57),Z6900,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3649,(R Z7809 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z808 u96 96) u112 112),Z5008,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1862,Z5713,Z1862,Z1862⟩,⟨Z2838,(R Z7248 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z331 71),(R Z4364 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1038,(R (R Z5170 u84 84) u124 124),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z6087 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z7470 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z496,(R (R Z4707 u63 63) u127 127),Z496,Z496⟩,⟨(R u26 Z1296 26),Z5425,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2313,Z6834,Z2313,Z2313⟩,⟨Z3515,(R Z7690 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z644,(R Z4881 u124 124),Z644,Z644⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5550 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z6980 u52 52) u85 85),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3703,(R (R Z7838 u44 44) u52 52),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z689,Z4925,Z689,Z689⟩,⟨Z1714,(R (R Z5599 u96 96) u107 107),Z1714,Z1714⟩,⟨Z2643,(R Z7070 u85 85),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4091,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u26 Z875 26),(R (R Z5050 u63 63) u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1905,Z5762,Z1905,Z1905⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7289 u44 44),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4467 u63 63) u96 96) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),Z5225,(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,⟨Z3378,(R Z7564 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z548,(R Z4753 u84 84),Z548,Z548⟩,⟨Z1377,(R Z5462 u124 124),Z1377,Z1377⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6866,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3570,(R (R (R Z7744 u28 28) u44 44) u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z725 7),Z4961,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1773,Z1773⟩,⟨Z2663,(R Z7134 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z289,(R Z4176 u84 84),Z289,Z289⟩,⟨Z917,(R Z5092 u84 84),Z917,Z917⟩,⟨Z1937,(R (R Z5805 u107 107) u124 124),Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z7378,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4540,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5259 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6764,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3428,(R (R Z7608 u44 44) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z584,(R Z4804 u107 107),Z584,Z584⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5495,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u48 Z2463 48),Z6888,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3618,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 Z771 48),(R Z4986 u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1822,(R Z5676 u107 107),Z1822,Z1822⟩,⟨(R (R Z2766 u118 118) u125 125),Z7171,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4249 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z966 u84 84),(R (R Z5136 u84 84) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5859 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7446 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z470,Z4627,Z470,Z470⟩,⟨Z1235,(R (R Z5291 u63 63) u127 127),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z6810 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3472,(R (R (R Z7663 u44 44) u85 85) u98 98),Z3472,Z3472⟩⟩,⟨⟨Z609,(R (R Z4848 u63 63) u127 127),Z609,Z609⟩,⟨Z1555,(R Z5530 u124 124),Z1555,Z1555⟩,⟨(R u121 Z2541 121),(R Z6920 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R (R Z7814 u44 44) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z155,Z3992,Z155,Z155⟩,⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u98 98),(R Z5721 u107 107),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2851 u63 63),(R Z7254 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4383,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨Z2024,(R Z6195 u28 28),Z2024,Z2024⟩,⟨Z3326,(R Z7483 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z503,(R (R (R Z4730 u63 63) u124 124) u127 127),Z503,Z503⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5432 u96 96),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2320,(R (R Z6840 u28 28) u98 98),Z2320,Z2320⟩,⟨Z3522,(R Z7707 u98 98),Z3522,Z3522⟩⟩,⟨⟨Z650,(R (R Z4897 u63 63) u127 127),Z650,Z650⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5557 u107 107) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6994 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3712,(R Z7845 u44 44),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4931,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1723,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1723,Z1723⟩,⟨Z2647,Z7077,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4107,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u26 Z881 26),(R Z5058 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1920,Z5775,Z1920,Z1920⟩,⟨(R u57 Z2938 57),Z7302,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z386,Z4482,Z386,Z386⟩,⟨(R u7 Z1132 7),(R Z5235 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),Z6741,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,(R Z7588 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4767 u63 63) u84 84) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1384,Z5467,Z1384,Z1384⟩,⟨Z2401,(R Z6874 u44 44),Z2401,Z2401⟩,⟨Z3589,(R Z7748 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z740 71),Z4967,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1788,Z1788⟩,⟨Z2695,(R Z7147 u98 98),Z2695,Z2695⟩⟩,⟨⟨Z293,Z4195,Z293,Z293⟩,⟨Z926,(R Z5105 u84 84),Z926,Z926⟩,⟨Z1950,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1950,Z1950⟩,⟨(R u121 Z2963 121),(R Z7413 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4559,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1177 u85 85),(R Z5266 u124 124),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2166,(R Z6783 u28 28),Z2166,Z2166⟩,⟨Z3441,(R Z7616 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z588,Z4820,Z588,Z588⟩,⟨Z1461,(R (R Z5505 u63 63) u127 127),Z1461,Z1461⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6892,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3632,(R Z7787 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u48 Z777 48),Z4991,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5686 u63 63) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u62 Z2777 62),Z7197,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4315,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z971,(R Z5140 u84 84),Z971,Z971⟩,⟨(R u7 Z1996 7),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7450 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z481,(R (R Z4648 u63 63) u127 127),Z481,Z481⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5306 u63 63) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6816 u52 52),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3498,(R (R Z7671 u52 52) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z623,(R Z4859 u107 107),Z623,Z623⟩,⟨Z1574,Z5534,Z1574,Z1574⟩,⟨(R u121 Z2548 121),(R Z6936 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7824,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R Z4042 u124 124),Z162,Z162⟩,⟨(R u1 Z825 1),(R Z5023 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1873,(R (R Z5731 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u120 Z2857 120),(R Z7265 u98 98),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4399,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1083,Z5208,Z1083,Z1083⟩,⟨(R u48 Z2041 48),(R (R Z6615 u44 44) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3337,(R Z7497 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨Z1361,(R Z5437 u96 96),Z1361,Z1361⟩,⟨Z2339,(R Z6845 u28 28),Z2339,Z2339⟩,⟨Z3534,(R Z7714 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z654,(R Z4906 u84 84),Z654,Z654⟩,⟨Z1659,(R (R Z5565 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6998 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3718,(R Z7852 u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z710 7),Z4952,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5612 u96 96),Z1729,Z1729⟩,⟨Z2652,(R Z7097 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z268,(R (R Z4119 u63 63) u127 127),Z268,Z268⟩,⟨Z897,(R Z5065 u84 84),Z897,Z897⟩,⟨Z1924,(R (R Z5782 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2942 57),(R Z7322 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4510 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1141 7),(R Z5241 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z6746 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,(R Z7592 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z576,Z4774,Z576,Z576⟩,⟨Z1389,(R (R Z5472 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u48 Z2408 48),(R (R Z6879 u44 44) u52 52),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3608,(R (R Z7752 u28 28) u52 52),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z748 71),Z4975,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,Z5653,Z1797,Z1797⟩,⟨Z2719,(R Z7154 u44 44),Z2719,Z2719⟩⟩,⟨⟨Z298,Z4211,Z298,Z298⟩,⟨Z938,(R (R (R Z5114 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5827 u63 63) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z7424 u28 28) u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4575,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1193,(R (R Z5276 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6788,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3447,(R Z7630 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z592,(R (R Z4825 u63 63) u127 127),Z592,Z592⟩,⟨Z1485,(R Z5511 u96 96),Z1485,Z1485⟩,⟨(R u57 Z2512 57),Z6896,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R (R Z7799 u44 44) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z795,Z5002,Z795,Z795⟩,⟨Z1852,(R (R Z5701 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u62 Z2790 62),(R Z7205 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4327,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5155 u84 84) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),Z6031,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3191 62),(R Z7461 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4691 u63 63) u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5418 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2300,(R Z6824 u85 85),Z2300,Z2300⟩,⟨Z3505,(R (R (R Z7683 u44 44) u52 52) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z631,(R (R Z4867 u63 63) u127 127),Z631,Z631⟩,⟨Z1591,(R Z5540 u124 124),Z1591,Z1591⟩,⟨Z2566,(R Z6955 u44 44),Z2566,Z2566⟩,⟨Z3689,(R Z7829 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z166,Z4062,Z166,Z166⟩,⟨(R u65 Z847 65),Z5030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5746 u63 63) u127 127),Z1893,Z1893⟩,⟨(R Z2877 u127 127),(R (R Z7270 u52 52) u98 98),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4419 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1095,Z5212,Z1095,Z1095⟩,⟨Z2057,(R Z6723 u98 98),Z2057,Z2057⟩,⟨Z3353,Z7515,Z3353,Z3353⟩⟩,⟨⟨Z531,Z4739,Z531,Z531⟩,⟨Z1368,(R Z5452 u124 124),Z1368,Z1368⟩,⟨(R (R Z2346 u110 110) u125 125),Z6853,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3548,(R (R Z7728 u44 44) u52 52),Z3548,Z3548⟩⟩,⟨⟨Z667,(R Z4913 u84 84),Z667,Z667⟩,⟨(R u1 Z1672 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R Z7031 u44 44),Z2630,Z2630⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z679,Z4922,Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z5588 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),(R Z7060 u98 98),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z192 u84 84),Z4079,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u26 Z866 26),(R Z5045 u124 124),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1900,(R Z5757 u107 107),Z1900,Z1900⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z7283 u44 44),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4456 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,(R Z5220 u124 124),Z1114,Z1114⟩,⟨(R u120 Z2072 120),Z6731,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),Z4747,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1374,Z5458,Z1374,Z1374⟩,⟨(R u62 Z2358 62),(R (R Z6861 u52 52) u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3566,(R (R Z7741 u28 28) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z720 7),(R Z4957 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1765,Z1765⟩,⟨Z2660,(R Z7130 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z286,(R (R Z4154 u84 84) u107 107),Z286,Z286⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5088 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5794 u107 107) u124 124),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R (R Z7358 u28 28) u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4524,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5254,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6759,Z2136,Z2136⟩,⟨Z3424,Z7602,Z3424,Z3424⟩⟩,⟨⟨Z581,Z4799,Z581,Z581⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5484,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6885,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3614,(R (R Z7759 u28 28) u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u48 Z762 48),(R (R Z4982 u96 96) u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R Z1817 u107 107),Z5668,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,Z7166,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z315 7),Z4237,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z958,(R (R Z5123 u84 84) u96 96),Z958,Z958⟩,⟨(R u7 Z1984 7),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z7437,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u120 Z1212 120),Z5286,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,(R Z6796 u28 28),Z2207,Z2207⟩,⟨Z3469,(R (R Z7645 u28 28) u85 85),Z3469,Z3469⟩⟩,⟨⟨Z597,(R (R Z4836 u96 96) u124 124),Z597,Z597⟩,⟨(R (R Z1499 u85 85) u125 125),Z5524,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u57 Z2524 57),(R Z6909 u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,(R (R Z7810 u52 52) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5010 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1863,(R Z5715 u124 124),Z1863,Z1863⟩,⟨(R Z2848 u56 56),(R (R Z7249 u28 28) u98 98),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4366 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z6111,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,Z7471,Z3321,Z3321⟩⟩,⟨⟨Z497,(R (R Z4719 u63 63) u127 127),Z497,Z497⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5429 u124 124),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2316,(R Z6835 u44 44),Z2316,Z2316⟩,⟨Z3517,(R (R Z7693 u28 28) u44 44),Z3517,Z3517⟩⟩,⟨⟨Z646,(R (R Z4882 u63 63) u127 127),Z646,Z646⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5551 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6985,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3707,(R Z7840 u52 52),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z700 u110 110),Z4926,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1715,(R Z5600 u96 96),Z1715,Z1715⟩,⟨Z2644,(R Z7072 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z877,(R Z5052 u124 124),Z877,Z877⟩,⟨Z1911,Z5764,Z1911,Z1911⟩,⟨(R u120 Z2923 120),(R Z7295 u85 85),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4472,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),Z5229,(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z6737,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,(R (R Z7568 u28 28) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z551,(R Z4754 u84 84),Z551,Z551⟩,⟨Z1378,(R (R Z5463 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u62 Z2365 62),(R Z6867 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3572,(R (R Z7745 u28 28) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z733 71),Z4962,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,(R Z5638 u96 96),Z1779,Z1779⟩,⟨Z2664,(R (R Z7135 u28 28) u52 52),Z2664,Z2664⟩⟩,⟨⟨Z290,(R (R Z4182 u84 84) u124 124),Z290,Z290⟩,⟨Z919,(R Z5096 u84 84),Z919,Z919⟩,⟨Z1940,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1940,Z1940⟩,⟨(R u121 Z2957 121),(R Z7392 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4549 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5260,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6767 u85 85),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3430,(R (R Z7610 u52 52) u98 98),Z3430,Z3430⟩⟩,⟨⟨Z585,Z4807,Z585,Z585⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5498 u63 63) u127 127),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u48 Z2469 48),(R Z6889 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3619,(R (R Z7766 u28 28) u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u48 Z773 48),(R Z4987 u96 96),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1825,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7176 u85 85),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4250 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7447 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z473,Z4635,Z473,Z473⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5299,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2213 u44 44),Z6812,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3488,(R Z7667 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z615,Z4849,Z615,Z615⟩,⟨Z1556,(R (R Z5531 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2542 121),(R Z6924 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7821 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,⟨(R u1 Z817 1),Z5017,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1867 u98 98),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2852 120),(R (R Z7255 u28 28) u52 52),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4385 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R (R Z5188 u84 84) u124 124),Z1077,Z1077⟩,⟨Z2030,(R Z6411 u28 28),Z2030,Z2030⟩,⟨Z3328,(R (R Z7484 u44 44) u52 52),Z3328,Z3328⟩⟩,⟨⟨Z512,(R (R (R Z4731 u63 63) u124 124) u127 127),Z512,Z512⟩,⟨Z1341,(R Z5433 u96 96),Z1341,Z1341⟩,⟨Z2332,(R Z6841 u28 28),Z2332,Z2332⟩,⟨Z3524,(R (R Z7708 u44 44) u98 98),Z3524,Z3524⟩⟩,⟨⟨Z651,(R (R Z4900 u63 63) u127 127),Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R Z6995 u28 28),Z2590,Z2590⟩,⟨Z3713,(R (R Z7849 u44 44) u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4933,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1724,(R (R Z5608 u96 96) u107 107),Z1724,Z1724⟩,⟨Z2648,(R Z7078 u44 44),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4114 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u26 Z882 26),(R Z5059 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1921,(R Z5777 u124 124),Z1921,Z1921⟩,⟨(R u57 Z2939 57),(R Z7303 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨(R u7 Z1135 7),(R Z5236 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),Z6743,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3386,(R (R Z7589 u28 28) u98 98),Z3386,Z3386⟩⟩,⟨⟨Z573,Z4769,Z573,Z573⟩,⟨Z1386,Z5468,Z1386,Z1386⟩,⟨(R u48 Z2402 48),Z6875,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3591,(R Z7749 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z742 71),Z4968,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1790,Z1790⟩,⟨(R u120 Z2698 120),(R (R Z7150 u52 52) u98 98),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z294,Z4199,Z294,Z294⟩,⟨Z928,(R Z5109 u84 84),Z928,Z928⟩,⟨Z1954,(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7415 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z436,Z4566,Z436,Z436⟩,⟨Z1182,(R (R Z5267 u63 63) u127 127),Z1182,Z1182⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6785 u98 98),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3443,(R Z7623 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z589,Z4821,Z589,Z589⟩,⟨(R Z1469 u30 30),(R (R (R Z5508 u63 63) u124 124) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z6893 u98 98),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3633,(R Z7791 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3878,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u48 Z778 48),Z4998,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1849,Z5694,Z1849,Z1849⟩,⟨(R u62 Z2780 62),(R Z7198 u44 44),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4318 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z973,(R (R Z5146 u84 84) u124 124),Z973,Z973⟩,⟨(R u7 Z1997 7),Z5971,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7451 u28 28) u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z484,(R Z4686 u124 124),Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5308 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6817,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3500,(R (R Z7674 u44 44) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z625,Z4860,Z625,Z625⟩,⟨(R Z1577 u63 63),Z5536,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2550 121),(R Z6938 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3672,(R Z7825 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4046 u63 63) u127 127),Z163,Z163⟩,⟨(R u1 Z827 1),(R Z5025 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5739,Z1879,Z1879⟩,⟨(R u120 Z2858 120),(R Z7266 u98 98),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4407,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R Z5209 u96 96),Z1088,Z1088⟩,⟨(R u48 Z2045 48),Z6713,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3339,(R (R Z7502 u28 28) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨(R Z1363 u28 28),(R (R Z5441 u96 96) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6846 u28 28) u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3545,(R Z7716 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z4907 u84 84),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5572,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z6999 u28 28) u52 52),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z713 7),(R Z4953 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z5613 u96 96),Z1732,Z1732⟩,⟨Z2655,Z7100,Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z4142 u84 84),Z269,Z269⟩,⟨Z909,(R Z5067 u84 84),Z909,Z909⟩,⟨Z1925,(R Z5784 u124 124),Z1925,Z1925⟩,⟨(R u57 Z2943 57),(R Z7332 u85 85),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4512 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z5242 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6747,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,(R (R Z7593 u28 28) u44 44),Z3413,Z3413⟩⟩,⟨⟨Z577,Z4778,Z577,Z577⟩,⟨Z1390,(R Z5473 u107 107),Z1390,Z1390⟩,⟨Z2412,(R Z6880 u44 44),Z2412,Z2412⟩,⟨Z3610,(R Z7753 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z749 71),(R (R Z4978 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R Z5661 u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2722,(R Z7156 u52 52),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z304 7),Z4212,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z940,(R (R Z5116 u84 84) u96 96),Z940,Z940⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5830 u124 124),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3022 57),(R Z7427 u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4586 u63 63) u127 127),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1199,(R Z5277 u107 107),Z1199,Z1199⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6789 u44 44),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3452,(R Z7636 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z593,(R Z4828 u96 96),Z593,Z593⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z5512 u96 96) u107 107),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z6897 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3644,(R Z7800 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z805 u96 96),(R Z5003 u107 107),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1853,(R (R Z5704 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u62 Z2792 62),(R Z7217 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4328,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z6043,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7463 u98 98),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4692 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),Z5420,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2302,(R Z6829 u28 28),Z2302,Z2302⟩,⟨Z3506,(R (R Z7684 u44 44) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z632,(R Z4870 u107 107),Z632,Z632⟩,⟨(R Z1600 u96 96),(R (R Z5541 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2567,(R Z6961 u28 28),Z2567,Z2567⟩,⟨Z3690,(R Z7830 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4064,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z851 65),Z5032,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5748 u124 124),Z1894,Z1894⟩,⟨(R u128 (R u120 Z2909 120) 128),Z7273,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4422 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1097 u30 30),(R Z5213 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2059 120),Z6726,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3355,Z7517,Z3355,Z3355⟩⟩,⟨⟨Z540,Z4741,Z540,Z540⟩,⟨Z1369,(R (R Z5453 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2347 u125 125),(R Z6857 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,(R Z7729 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R Z675 u30 30),(R Z4915 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1680,(R Z5582 u124 124),Z1680,Z1680⟩,⟨Z2632,(R (R Z7032 u44 44) u52 52),Z2632,Z2632⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z680,Z4923,Z680,Z680⟩,⟨(R u65 Z1704 65),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z7061,Z2640,Z2640⟩⟩,⟨⟨Z194,Z4082,Z194,Z194⟩,⟨(R u26 Z869 26),(R (R Z5046 u63 63) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1902,(R (R Z5759 u107 107) u124 124),Z1902,Z1902⟩,⟨(R u120 Z2914 120),(R Z7287 u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4462 u96 96) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R Z5221 u63 63) u127 127),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2075 120),Z6732,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3375,(R Z7550 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z546,(R Z4749 u124 124),Z546,Z546⟩,⟨Z1375,Z5459,Z1375,Z1375⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6864,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3568,(R (R Z7742 u28 28) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z722 7),Z4958,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z1770,Z1770⟩,⟨Z2661,(R Z7132 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z287,(R Z4158 u84 84),Z287,Z287⟩,⟨(R Z915 u90 90),(R (R Z5089 u84 84) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1935,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1935,Z1935⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7360 u28 28) u52 52),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z4531,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z5257 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2141,(R Z6760 u44 44),Z2141,Z2141⟩,⟨Z3425,(R Z7605 u98 98),Z3425,Z3425⟩⟩,⟨⟨Z582,(R Z4800 u96 96),Z582,Z582⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5486 u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6886,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3615,(R (R Z7761 u28 28) u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u48 Z768 48),(R Z4983 u96 96),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1818,(R Z5670 u124 124),Z1818,Z1818⟩,⟨Z2744,(R Z7167 u44 44),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z316 7),Z4239,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z961,(R (R (R Z5125 u84 84) u96 96) u124 124),Z961,Z961⟩,⟨(R u7 Z1986 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7444 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z462,(R (R (R Z4618 u63 63) u107 107) u127 127),Z462,Z462⟩,⟨(R u120 Z1224 120),Z5288,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2209,Z6807,Z2209,Z2209⟩,⟨Z3470,(R (R (R Z7648 u28 28) u44 44) u85 85),Z3470,Z3470⟩⟩,⟨⟨Z598,(R (R (R Z4837 u63 63) u96 96) u127 127),Z598,Z598⟩,⟨Z1553,Z5527,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6911,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R (R Z7812 u44 44) u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3971 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5011 u63 63) u127 127),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1864,(R (R Z5716 u63 63) u127 127),Z1864,Z1864⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7250 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4379,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1046,(R (R Z5181 u84 84) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z6151,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z7472 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z499,(R (R Z4720 u63 63) u127 127),Z499,Z499⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5430 u63 63) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2318,(R Z6837 u52 52),Z2318,Z2318⟩,⟨Z3519,(R Z7694 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z647,Z4890,Z647,Z647⟩,⟨(R Z1605 u127 127),(R Z5553 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6988 u44 44),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3708,(R Z7843 u44 44),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z4927,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1718,(R Z5602 u96 96),Z1718,Z1718⟩,⟨Z2645,(R Z7074 u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4099,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u26 Z878 26),(R (R Z5053 u63 63) u127 127),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1914,(R Z5766 u124 124),Z1914,Z1914⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z7299 u98 98),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4474,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5231,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z6738 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z557,(R (R Z4755 u84 84) u96 96),Z557,Z557⟩,⟨Z1379,(R Z5464 u107 107),Z1379,Z1379⟩,⟨(R u62 Z2367 62),Z6869,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3574,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z736 71),(R Z4964 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1782,(R Z5639 u96 96),Z1782,Z1782⟩,⟨Z2665,(R Z7145 u98 98),Z2665,Z2665⟩⟩,⟨⟨Z291,(R (R Z4184 u84 84) u124 124),Z291,Z291⟩,⟨Z921,(R (R (R Z5101 u63 63) u84 84) u127 127),Z921,Z921⟩,⟨Z1945,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1945,Z1945⟩,⟨(R u121 Z2961 121),(R (R Z7393 u44 44) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4551 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5262,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u58 58),Z6774,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3434,Z7613,Z3434,Z3434⟩⟩,⟨⟨Z586,(R Z4811 u124 124),Z586,Z586⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5502 u63 63) u127 127),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6890,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u48 Z774 48),(R (R Z4989 u96 96) u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1831,Z5683,Z1831,Z1831⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R Z7192 u28 28),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4251 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z968 u84 84),(R Z5138 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7448 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z477,(R (R Z4645 u63 63) u127 127),Z477,Z477⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5301 u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2283,Z6813,Z2283,Z2283⟩,⟨Z3491,(R Z7668 u85 85),Z3491,Z3491⟩⟩,⟨⟨Z620,(R Z4850 u107 107),Z620,Z620⟩,⟨Z1558,Z5532,Z1558,Z1558⟩,⟨(R u121 Z2544 121),Z6925,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3665,Z7822,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z160,(R Z4014 u107 107),Z160,Z160⟩,⟨(R u1 Z819 1),(R Z5019 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1870 u98 98),Z5726,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2854 120),(R Z7256 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4391,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u48 Z2032 48),(R Z6551 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3331,(R Z7485 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z514,(R (R (R Z4732 u63 63) u124 124) u127 127),Z514,Z514⟩,⟨Z1355,(R (R Z5434 u96 96) u107 107),Z1355,Z1355⟩,⟨Z2334,(R Z6843 u28 28),Z2334,Z2334⟩,⟨Z3528,(R (R Z7710 u52 52) u98 98),Z3528,Z3528⟩⟩,⟨⟨Z652,(R (R (R Z4903 u63 63) u124 124) u127 127),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),Z5562,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z6996 u28 28),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3715,(R Z7850 u44 44),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z705,(R Z4935 u124 124),Z705,Z705⟩,⟨Z1726,(R Z5609 u96 96),Z1726,Z1726⟩,⟨Z2649,Z7081,Z2649,Z2649⟩⟩,⟨⟨Z247,(R (R Z4117 u63 63) u127 127),Z247,Z247⟩,⟨(R u26 Z884 26),(R (R Z5060 u84 84) u96 96),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1922,(R (R Z5778 u63 63) u127 127),Z1922,Z1922⟩,⟨(R u57 Z2940 57),(R Z7310 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4506 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5237 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2105,(R Z6744 u44 44),Z2105,Z2105⟩,⟨Z3388,(R Z7590 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z574,Z4770,Z574,Z574⟩,⟨Z1387,Z5469,Z1387,Z1387⟩,⟨(R u48 Z2403 48),(R Z6876 u52 52),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3596,(R (R Z7750 u28 28) u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z745 71),Z4971,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1791,Z1791⟩,⟨(R u120 Z2704 120),Z7152,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z295,(R Z4201 u96 96),Z295,Z295⟩,⟨Z932,(R Z5111 u84 84),Z932,Z932⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5824,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z3018,Z7416,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4567,Z440,Z440⟩,⟨Z1184,Z5269,Z1184,Z1184⟩,⟨(R (R Z2185 u110 110) u122 122),Z6786,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3445,(R Z7627 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z590,Z4822,Z590,Z590⟩,⟨(R Z1470 u30 30),(R Z5509 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,⟨Z3635,(R Z7793 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z779,(R Z5000 u124 124),Z779,Z779⟩,⟨Z1850,(R Z5696 u124 124),Z1850,Z1850⟩,⟨(R u62 Z2781 62),Z7199,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4320 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z976,(R (R (R Z5147 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨(R u71 Z2007 71),(R Z5991 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3181 62),(R Z7452 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4689 u63 63) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1250 57),(R (R Z5309 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z6819 u28 28) u85 85),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3501,(R (R Z7678 u44 44) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z628,Z4864,Z628,Z628⟩,⟨(R Z1579 u63 63),Z5537,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2551 121),Z6939,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,(R Z7827 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z164,Z4053,Z164,Z164⟩,⟨(R u65 Z840 65),(R (R Z5027 u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1883,(R Z5741 u124 124),Z1883,Z1883⟩,⟨Z2863,(R Z7267 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z341 7),Z4408,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1089,Z5210,Z1089,Z1089⟩,⟨(R u48 Z2048 48),Z6715,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3351,(R (R Z7508 u44 44) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z522,Z4737,Z522,Z522⟩,⟨(R Z1364 u28 28),(R (R (R Z5442 u63 63) u96 96) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6847 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3546,(R Z7723 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z663,(R (R Z4908 u84 84) u96 96),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5573,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7017,Z2613,Z2613⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z714 7),Z4954,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1734,Z1734⟩,⟨Z2656,Z7106,Z2656,Z2656⟩⟩,⟨⟨Z270,(R Z4147 u84 84),Z270,Z270⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5069 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1927,(R (R Z5785 u63 63) u127 127),Z1927,Z1927⟩,⟨(R u57 Z2944 57),(R (R Z7333 u28 28) u85 85),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4515,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1145 7),(R Z5243 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,(R Z7594 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z578,Z4779,Z578,Z578⟩,⟨Z1391,(R Z5475 u107 107),Z1391,Z1391⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6881 u52 52),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3611,(R Z7754 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z751 71),(R Z4979 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R (R Z5662 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2723,Z7157,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z306 7),Z4215,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z942,(R (R Z5117 u84 84) u96 96),Z942,Z942⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z5831 u63 63) u127 127),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3032 57),(R (R Z7430 u44 44) u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4587 u63 63) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1203,(R Z5279 u107 107),Z1203,Z1203⟩,⟨Z2200,Z6790,Z2200,Z2200⟩,⟨Z3454,(R (R Z7639 u44 44) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z594,(R Z4830 u96 96),Z594,Z594⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5515 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6898,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R (R Z7801 u52 52) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z806 u112 112),Z5004,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1854,(R (R (R Z5707 u63 63) u124 124) u127 127),Z1854,Z1854⟩,⟨Z2825,(R (R Z7228 u28 28) u85 85),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4345,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1030,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1030,Z1030⟩,⟨(R u71 Z2016 71),(R Z6063 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,(R (R Z7466 u52 52) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z492 u90 90),(R Z4702 u124 124),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1279 121),Z5421,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,(R Z6831 u98 98),Z2304,Z2304⟩,⟨Z3508,(R (R Z7685 u52 52) u85 85),Z3508,Z3508⟩⟩,⟨⟨Z635,(R (R (R Z4875 u63 63) u107 107) u127 127),Z635,Z635⟩,⟨(R (R Z1601 u96 96) u127 127),Z5543,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2570,(R Z6975 u85 85),Z2570,Z2570⟩,⟨Z3691,(R Z7832 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z189,Z4067,Z189,Z189⟩,⟨(R u65 Z853 65),(R Z5034 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R (R Z5749 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u120 Z2910 120),(R Z7276 u52 52),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4430 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1098 u30 30),Z5216,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2062 120),(R Z6727 u44 44),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3357,(R Z7518 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R Z541 u107 107),(R Z4742 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1370,Z5454,Z1370,Z1370⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6858 u98 98),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3551,(R (R Z7737 u28 28) u44 44),Z3551,Z3551⟩⟩,⟨⟨(R Z676 u30 30),(R Z4917 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1698 65),(R (R Z5583 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,(R Z7043 u28 28),Z2633,Z2633⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35073 ok35073)
