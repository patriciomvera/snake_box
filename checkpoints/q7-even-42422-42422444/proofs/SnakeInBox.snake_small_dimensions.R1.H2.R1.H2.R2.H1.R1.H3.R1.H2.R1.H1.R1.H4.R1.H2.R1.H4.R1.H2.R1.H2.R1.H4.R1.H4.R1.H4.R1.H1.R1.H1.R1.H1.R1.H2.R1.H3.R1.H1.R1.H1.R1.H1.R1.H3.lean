import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s12234 : Store4 := (node (node (node (node (node (lf 155653) (lf 1098999269653250196) (lf 3195211) (lf 134700912541728)) (node (lf 1270064574955216914) (lf 140752589652128) (lf 2080894) (lf 882780299661443080)) (node (lf 1523891) (lf 1007699) (lf 123158187999296) (lf 107759119499332)) (node (lf 1646665) (lf 9445881521099733975230) (lf 8265096213702441074752) (lf 1646665))) (node (node (lf 1206988890464952324) (lf 51133398278171) (lf 3490145) (lf 138001997414442)) (node (lf 2885984291) (lf 1099004218327990436) (lf 126457259802696) (lf 12348375052)) (node (lf 11585104751532957843482) (lf 2007269) (lf 128656551526476) (lf 11585104751532957843482)) (node (lf 57730333745161) (lf 3514795) (lf 9150639022727563657306) (lf 57730333745161))) (node (node (lf 1220629) (lf 6510321741) (lf 3424633) (lf 138001460625470)) (node (lf 7046750217) (lf 59930565173291) (lf 136355146301546) (lf 4966367258)) (node (lf 139650863194298) (lf 206716307161192) (lf 136354475212896) (lf 139650863194298)) (node (lf 1802445) (lf 3162391) (lf 16844537868) (lf 1802445))) (node (node (lf 48930482233365) (lf 17114603743) (lf 3408255) (lf 138004682096714)) (node (lf 103915728511141) (lf 1957999) (lf 119858310889516) (lf 4966400038)) (node (lf 5570601027) (lf 2105595) (lf 8633995055385167888428) (lf 5570601027)) (node (lf 6107603027) (lf 3522869) (lf 1130525562327777302) (lf 6107603027)))) (node (node (node (lf 548899) (lf 135254024700054) (lf 3342673) (lf 134702523777060)) (node (lf 4228128799) (lf 7181492323) (lf 105565599039546) (lf 74773770616840)) (node (lf 170432221659174) (lf 2007267) (lf 139650862661696) (lf 6980042826)) (node (lf 48933703852103) (lf 17249067233) (lf 9372062987713613070400) (lf 48933703852103))) (node (node (lf 1216014783430770704) (lf 104576584825608357357961242) (lf 3457383) (lf 138003608223786)) (node (lf 6778298403) (lf 61029808136231) (lf 126457528238156) (lf 6979928076)) (node (lf 12953559227) (lf 991351) (lf 123159530176596) (lf 12953559227)) (node (lf 58829979623499) (lf 3227913) (lf 9371999957110039068772) (lf 58829979623499))) (node (node (lf 10182981044251920580612) (lf 14832853197) (lf 3539321) (lf 138001460822078)) (node (lf 10994520702001000833058) (lf 109412288176133265261609002) (lf 123155503644696) (lf 12348882970)) (node (lf 175926223028272) (lf 1153058410315284664) (lf 139653278580836) (lf 175926223028272)) (node (lf 6376005711) (lf 3195163) (lf 138001460477964) (lf 6376005711))) (node (node (lf 88520954929289) (lf 53332690018385) (lf 1409068) (lf 138004682096720)) (node (lf 12617883812) (lf 13503516619794991923246) (lf 128654404042796) (lf 12348751914)) (node (lf 117111747322053) (lf 2105533) (lf 9150566939844758159404) (lf 117111747322053)) (node (lf 1745107) (lf 3506487) (lf 16844636186) (lf 1745107)))) (node (node (node (lf 1409392645) (lf 66526426865737) (lf 3490133) (lf 138001997414438)) (node (lf 4228112407) (lf 59930162520101) (lf 128655343566906) (lf 81370839941132)) (node (lf 16644571321) (lf 2023651) (lf 125357748158536) (lf 16644571321)) (node (lf 57729796874309) (lf 17249018049) (lf 8486457149184428113996) (lf 57729796874309))) (node (node (lf 3288473609) (lf 137453853442267) (lf 3285391) (lf 134702926594110)) (node (lf 1409189) (lf 66527500755045) (lf 123159932829786) (lf 738672804676976662)) (node (lf 4362592315) (lf 17114800375) (lf 139652204838996) (lf 4362592315)) (node (lf 12175328513094859710530) (lf 3326221) (lf 137997836435464) (lf 12175328513094859710530))) (node (node (lf 1237015) (lf 1826911) (lf 3391869) (lf 138001997447238)) (node (lf 26941055131685) (lf 16779165931) (lf 136349643374616) (lf 101166075920420)) (node (lf 106115691389089) (lf 1007723) (lf 136355146301546) (lf 106115691389089)) (node (lf 7449731147) (lf 3195179) (lf 1103469879568367636) (lf 7449731147))) (node (node (lf 101715631349909) (lf 12986944728738600517712) (lf 1671244) (lf 138003608305758)) (node (lf 7449468971) (lf 139654017663206) (lf 123157785346106) (lf 107764488405060)) (node (lf 1026937276964864197) (lf 1153058959936684220) (lf 9150449853951027707962) (lf 1026937276964864197)) (node (lf 51132995625029) (lf 3350935) (lf 16844980250) (lf 51132995625029)))) (node (node (node (lf 9740205143287027277828) (lf 66526426767385) (lf 3211615) (lf 138003608223782)) (node (lf 123708011454617) (lf 13134568226422340206628) (lf 116561118134336) (lf 96760244682764)) (node (lf 1531963) (lf 1859795) (lf 116561923440716) (lf 1531963)) (node (lf 57729259970569) (lf 3252619) (lf 8634103159368411021388) (lf 57729259970569))) (node (node (lf 1543675923) (lf 6510321755) (lf 3391859) (lf 16443179112)) (node (lf 843815) (lf 7047258185) (lf 136354743648356) (lf 90162503909402)) (node (lf 8523341871) (lf 2089207) (lf 136354072559706) (lf 8523341871)) (node (lf 44535388872717) (lf 3260687) (lf 137997836697608) (lf 44535388872717))) (node (node (lf 18143619768341) (lf 105785658228184424664121374) (lf 3506557) (lf 16844980298)) (node (lf 59926403964965) (lf 7315742765) (lf 105564659515436) (lf 828759099465662500)) (node (lf 106115288670369) (lf 2056427) (lf 7822320301741961707564) (lf 106115288670369)) (node (lf 101553310987325458780586000) (lf 3375413) (lf 137998775959574) (lf 101553310987325458780586000))) (node (node (lf 828750302635278484) (lf 123709958095008) (lf 1867876) (lf 101164196773896)) (node (lf 1450033) (lf 2097328) (lf 139650460008506) (lf 122058139566174)) (node (lf 1468229558850879559) (lf 14093884496544902398014) (lf 9372062984415078187066) (lf 1468229558850879559)) (node (lf 12544200349672429731860) (lf 3522881) (lf 137999447048224) (lf 12544200349672429731860))))) (node (node (node (node (lf 548869) (lf 14966907031) (lf 3342667) (lf 134700912672800)) (node (lf 10404369013426501148690) (lf 1859683) (lf 125355869110316) (lf 882780300735184904)) (node (lf 2523172) (lf 1666398940256026706) (lf 125357211287616) (lf 107759119564868)) (node (lf 44535120453701) (lf 9445881521099197104318) (lf 9150539929242110165056) (lf 44535120453701))) (node (node (lf 1207006482650996740) (lf 52232909905947) (lf 3514795) (lf 16844931114)) (node (lf 2886000675) (lf 134155788124324) (lf 139651399532616) (lf 855780690384781324)) (node (lf 1126004373065261234) (lf 2007253) (lf 136353133035596) (lf 1126004373065261234)) (node (lf 110514274869385) (lf 3547567) (lf 9371999951612480929882) (lf 110514274869385))) (node (node (lf 5704425491) (lf 6241820749) (lf 3449251) (lf 138001460691006)) (node (lf 7046832165) (lf 61030076801067) (lf 139654620758136) (lf 12348375066)) (node (lf 139650863194298) (lf 206716307161176) (lf 126459138850916) (lf 139650863194298)) (node (lf 14765629636) (lf 3227927) (lf 134701180551180) (lf 14765629636))) (node (node (lf 88520954929301) (lf 17114587355) (lf 3441023) (lf 138003608223824)) (node (lf 103365905588388) (lf 69826438324327) (lf 123156845821996) (lf 101166881308710)) (node (lf 5033746499) (lf 2056413) (lf 8265096202707324796972) (lf 5033746499)) (node (lf 5704933443) (lf 3359031) (lf 134700241584150) (lf 5704933443)))) (node (node (node (lf 1161964990027153412) (lf 135254830006422) (lf 3277139) (lf 134701181108260)) (node (lf 2080595991) (lf 15504023779) (lf 112162668904506) (lf 74772696924168)) (node (lf 170432221659158) (lf 2007251) (lf 112163608428616) (lf 122052770775114)) (node (lf 44535120453641) (lf 17249067201) (lf 8486457146985404858440) (lf 44535120453641))) (node (node (lf 1140957193) (lf 104576584825608357357895706) (lf 3359083) (lf 16845176874)) (node (lf 368677) (lf 108203214782563847118798886) (lf 136353133035596) (lf 6979977228)) (node (lf 12685107373) (lf 8523800679) (lf 125358553464916) (lf 12685107373)) (node (lf 58829979639883) (lf 3326217) (lf 1103463281693196296) (lf 58829979639883))) (node (node (lf 1245333) (lf 15101305045) (lf 3187075) (lf 1130534361105285182)) (node (lf 10994736874783114616866) (lf 109412288176133265261412394) (lf 125354526933016) (lf 104458571202586)) (node (lf 175926223028256) (lf 140754200461496) (lf 128658296356966) (lf 175926223028256)) (node (lf 7449747535) (lf 3244315) (lf 138001997414412) (lf 7449747535))) (node (node (lf 101715631349911) (lf 53332690018337) (lf 1523770) (lf 138003608223832)) (node (lf 103365905588388) (lf 16040943847) (lf 105565599039546) (lf 12348882986)) (node (lf 125907840344261) (lf 2007261) (lf 8634085127377715462188) (lf 125907840344261)) (node (lf 14698586323) (lf 3522871) (lf 16844668954) (lf 14698586323)))) (node (node (node (lf 2483200005) (lf 66526426865689) (lf 3539285) (lf 16844931110)) (node (lf 6375858207) (lf 59930430971941) (lf 139650460008506) (lf 82465117093900)) (node (lf 16644513944) (lf 2023635) (lf 128656283091016) (lf 16644513944)) (node (lf 44535120437257) (lf 2105569) (lf 9371900864724097204300) (lf 44535120437257))) (node (node (lf 5435957257) (lf 137453719216338) (lf 3342703) (lf 16845832266)) (node (lf 15302230181) (lf 7047274597) (lf 136354072559706) (lf 738672805079711766)) (node (lf 69823350956091) (lf 16712130791) (lf 123159932829786) (lf 69823350956091)) (node (lf 12175328519692063694914) (lf 3162383) (lf 134702523547656) (lf 12175328519692063694914))) (node (node (lf 1252017190694215698) (lf 69825498701915) (lf 3416479) (lf 138001997496390)) (node (lf 26941055131661) (lf 16779141346) (lf 8412616101106624823320) (lf 792723697592254500)) (node (lf 106115691323553) (lf 1007707) (lf 139653681234026) (lf 106115691323553)) (node (lf 7449862223) (lf 3260715) (lf 134702523645972) (lf 7449862223))) (node (node (lf 101715094446217) (lf 12986944728738600517664) (lf 1736788) (lf 1130534363252768862)) (node (lf 4228243495) (lf 17248936113) (lf 125356808634426) (lf 12348883018)) (node (lf 116561924391109) (lf 69826438225983) (lf 8043681238323460374586) (lf 116561924391109)) (node (lf 51133264076821) (lf 3375425) (lf 138003608223770) (lf 51133264076821)))) (node (node (node (lf 1245321) (lf 1794139) (lf 3277151) (lf 16845176870)) (node (lf 12886220952) (lf 13134550210374361710628) (lf 126456722931776) (lf 12348243980)) (node (lf 34638576050203) (lf 1859763) (lf 119860458373196) (lf 34638576050203)) (node (lf 57730333810761) (lf 3260675) (lf 8412724220483030745172) (lf 57730333810761))) (node (node (lf 1812111379) (lf 6241869909) (lf 3252619) (lf 138004682702958)) (node (lf 3288653861) (lf 8121032777) (lf 128658296356966) (lf 90162772344858)) (node (lf 8523341855) (lf 2023655) (lf 139652607492186) (lf 8523341855)) (node (lf 100344827939109294114947140) (lf 3326223) (lf 134699301928968) (lf 100344827939109294114947140))) (node (node (lf 48929945346069) (lf 12913288357382577569822) (lf 3539325) (lf 16845045834)) (node (lf 59926403964941) (lf 7315693645) (lf 109962706092076) (lf 7010555471708161441828)) (node (lf 141300197630113) (lf 2056411) (lf 8265042159511796252716) (lf 141300197630113)) (node (lf 12396576851988690042896) (lf 3391797) (lf 1130507970141470742) (lf 12396576851988690042896))) (node (node (lf 828746454143238280) (lf 1153045214564941984) (lf 1884262) (lf 101164196904968)) (node (lf 4362477615) (lf 1007735) (lf 112163071557696) (lf 891820483728162884)) (node (lf 1468229558850871362) (lf 140203773386943) (lf 7822320312737077985344) (lf 1468229558850871362)) (node (lf 1098999269653364932) (lf 3547567) (lf 134702523744288) (lf 1098999269653364932))))) (node (node (node (node (lf 286739) (lf 122059885166742) (lf 3490125) (lf 1130534359092019232)) (node (lf 2214846491) (lf 6913040483) (lf 126455380754476) (lf 891787498379329544)) (node (lf 2523156) (lf 2023669) (lf 126456722931776) (lf 108857557385286)) (node (lf 48933166964805) (lf 17249067257) (lf 9150566950839874437184) (lf 48933166964805))) (node (node (lf 9887797121270329483268) (lf 52232909840411) (lf 3391845) (lf 16844980266)) (node (lf 1351717) (lf 1892455) (lf 119860458373196) (lf 12348882956)) (node (lf 137451705696443) (lf 8523817079) (lf 139651667968076) (lf 137451705696443)) (node (lf 13490503816) (lf 3383707) (lf 9372063002007264231514) (lf 13490503816))) (node (node (lf 5704458261) (lf 15101305051) (lf 3473785) (lf 1130525565012131902)) (node (lf 7046733833) (lf 61030076604459) (lf 112160387203096) (lf 12348637210)) (node (lf 17047224511) (lf 206716307046488) (lf 128658162139236) (lf 17047224511)) (node (lf 5436465227) (lf 3277079) (lf 16844668940) (lf 5436465227))) (node (node (lf 84122774184073) (lf 139653010940122) (lf 3539327) (lf 16442523728)) (node (lf 11812577444) (lf 69826438324303) (lf 125355869110316) (lf 12348882982)) (node (lf 1613893) (lf 2105589) (lf 9371900847131911159852) (lf 1613893)) (node (lf 6107586627) (lf 3408183) (lf 1130534358420930582) (lf 6107586627)))) (node (node (node (lf 872488965) (lf 53332287332425) (lf 3391829) (lf 16844668966)) (node (lf 4228112411) (lf 15772459235) (lf 119859250413626) (lf 74773770665992)) (node (lf 170432221462550) (lf 2007219) (lf 119860189937736) (lf 6980042832)) (node (lf 48933166964745) (lf 2105593) (lf 8412724213885960978504) (lf 48933166964745))) (node (node (lf 2214731789) (lf 104576584816600607743361050) (lf 3391851) (lf 138004682096682)) (node (lf 827429) (lf 1108016365720846534) (lf 125358553464916) (lf 6980042764)) (node (lf 12953559213) (lf 1040503) (lf 128657088397396) (lf 12953559213)) (node (lf 58829979607107) (lf 3178765) (lf 137997836304392) (lf 58829979607107))) (node (node (lf 14228324501) (lf 15101305037) (lf 3219847) (lf 134703328460868)) (node (lf 10994736881380318601250) (lf 109412288167125515646877738) (lf 126454038577176) (lf 101165808025632)) (node (lf 106115691421881) (lf 2056315) (lf 136354877866086) (lf 106115691421881)) (node (lf 5302214727) (lf 3277083) (lf 16844980236) (lf 5302214727))) (node (node (lf 101715094462601) (lf 53332689952801) (lf 1572928) (lf 16442523736)) (node (lf 3154468903) (lf 17114718443) (lf 116560715481146) (lf 104465953390654)) (node (lf 125908377215173) (lf 2007229) (lf 8634103141776224976940) (lf 125908377215173)) (node (lf 1794259) (lf 3359035) (lf 138001460477978) (lf 1794259)))) (node (node (node (lf 4630683653) (lf 66526963769417) (lf 3359067) (lf 16844980262)) (node (lf 1318945) (lf 59930162274341) (lf 109964048269376) (lf 90162369609740)) (node (lf 136352328261784) (lf 2056419) (lf 136352864600136) (lf 136352328261784)) (node (lf 57730333745221) (lf 2105537) (lf 9150566957436944203852) (lf 57730333745221))) (node (node (lf 3288604689) (lf 137453853434066) (lf 3482023) (lf 16443179096)) (node (lf 15302230181) (lf 8121032807) (lf 125359358771296) (lf 855766397539041302)) (node (lf 8523358271) (lf 2040055) (lf 125358956118106) (lf 8523358271)) (node (lf 44535388921869) (lf 3211535) (lf 138001058430984) (lf 44535388921869))) (node (node (lf 1245335) (lf 69825364451407) (lf 3441021) (lf 138001997561926)) (node (lf 59926672416811) (lf 7315742821) (lf 8412670144302153367576) (lf 855774093314965540)) (node (lf 106115557171377) (lf 1007675) (lf 139654620758136) (lf 106115557171377)) (node (lf 53331750395977) (lf 3309867) (lf 137998775828502) (lf 53331750395977))) (node (node (lf 101715631349897) (lf 123710025212065) (lf 1785946) (lf 74773770108936)) (node (lf 7449468967) (lf 2097390) (lf 128655343566906) (lf 12348883024)) (node (lf 1630279) (lf 14093884496544902529118) (lf 8265123232001670463546) (lf 1630279)) (node (lf 48933972254741) (lf 3408193) (lf 16845176858) (lf 48933972254741)))) (node (node (node (lf 13423018121) (lf 52233044189211) (lf 3318163) (lf 138004682096678)) (node (lf 15033704600) (lf 134155788370116) (lf 112163608428616) (lf 104457765601292)) (node (lf 1414197357364863018) (lf 9224480056518695862450) (lf 123158993305676) (lf 1414197357364863018)) (node (lf 48933703852041) (lf 3293443) (lf 9371999948313946046548) (lf 48933703852041))) (node (node (lf 5570207763) (lf 6241869901) (lf 3375481) (lf 1130512370872401982)) (node (lf 7046750245) (lf 61030211084387) (lf 136354877866086) (lf 792723697592205338)) (node (lf 140200686117051) (lf 2039929) (lf 125359358771296) (lf 140200686117051)) (node (lf 14765629636) (lf 3178773) (lf 1130525561388253192) (lf 14765629636))) (node (node (lf 48930482233367) (lf 15101321435) (lf 3359103) (lf 138003608223818)) (node (lf 59926672416805) (lf 7315693613) (lf 112161729380396) (lf 101166076461092)) (node (lf 9445602264933595545760) (lf 2056379) (lf 8265060173910305767468) (lf 9445602264933595545760)) (node (lf 12396644407632502292496) (lf 3424565) (lf 137998776221718) (lf 12396644407632502292496))) (node (node (lf 50031738707987) (lf 1153045214564941984) (lf 1917034) (lf 7305793433487435923464)) (node (lf 12953460909) (lf 974947) (lf 116561118134336) (lf 891820484265033796)) (node (lf 15503794375) (lf 9445881521099734106334) (lf 8265042170506912530496) (lf 15503794375)) (node (lf 1098999269653364884) (lf 3162439) (lf 1130507970812559392) (lf 1098999269653364884))))) (node (node (node (node (lf 548883) (lf 135254830104726) (lf 3178833) (lf 134701180600356)) (node (lf 2214846487) (lf 7181475939) (lf 136350985551916) (lf 891787498916200456)) (node (lf 4228177943) (lf 2056437) (lf 136352327729216) (lf 6979977290)) (node (lf 40136939708425) (lf 2105599) (lf 9150593972437638709312) (lf 40136939708425))) (node (node (lf 647215) (lf 104576584825608357357961290) (lf 3457381) (lf 16845045802)) (node (lf 303139) (lf 61029942616163) (lf 123158993305676) (lf 104460584468492)) (node (lf 137451571470514) (lf 8121147495) (lf 119860995244116) (lf 137451571470514)) (node (lf 13490487432) (lf 3178761) (lf 9371999954911015813216) (lf 13490487432))) (node (node (lf 5704425477) (lf 14832853205) (lf 3506553) (lf 134702925938750)) (node (lf 58827831877675) (lf 109412288176133265261609034) (lf 116558433779736) (lf 12348751898)) (node (lf 17047216314) (lf 140754200477940) (lf 136354743648356) (lf 17047216314)) (node (lf 5436465223) (lf 3162395) (lf 16443179020) (lf 5436465223))) (node (node (lf 101715094462613) (lf 1843297) (lf 1245208) (lf 16845176912)) (node (lf 12617908397) (lf 69826438324271) (lf 126455380754476) (lf 12348637226)) (node (lf 46734412161093) (lf 2105565) (lf 8634058105779951190060) (lf 46734412161093)) (node (lf 12470404363979179180050) (lf 3424567) (lf 137999446966298) (lf 12470404363979179180050)))) (node (node (node (lf 1409359877) (lf 66526963769429) (lf 3424597) (lf 138001460477990)) (node (lf 6375596059) (lf 15772475619) (lf 123157785346106) (lf 74773770731528)) (node (lf 136902151184537) (lf 2056439) (lf 123158724870216) (lf 136902151184537)) (node (lf 48933703852101) (lf 17249018081) (lf 8486511190180933402696) (lf 48933703852101))) (node (node (lf 5435957261) (lf 1126021967399051474) (lf 3457387) (lf 134701986414640)) (node (lf 6778363941) (lf 135255434215622) (lf 136353669906516) (lf 101165002719252)) (node (lf 1564735) (lf 974951) (lf 136353669906516) (lf 1564735)) (node (lf 12175256455500821782594) (lf 3244301) (lf 1103469878763061256) (lf 12175256455500821782594))) (node (node (lf 1736853) (lf 14832804045) (lf 3375485) (lf 134703328591940)) (node (lf 1417261) (lf 137454927306978) (lf 128653061865496) (lf 90162772361252)) (node (lf 106115691389105) (lf 1040507) (lf 139653412798566) (lf 106115691389105)) (node (lf 6375989323) (lf 3244321) (lf 16845176844) (lf 6375989323))) (node (node (lf 88520954912905) (lf 53332287299617) (lf 1638472) (lf 138004682096728)) (node (lf 4228243499) (lf 17114718439) (lf 119859250413626) (lf 104465953521726)) (node (lf 125908377247941) (lf 1810621) (lf 9371972904725949218860) (lf 125908377247941)) (node (lf 48933972369429) (lf 3391803) (lf 16844931098) (lf 48933972369429)))) (node (node (node (lf 4630814725) (lf 66526963769369) (lf 3391835) (lf 16845045798)) (node (lf 10625756950164884619280) (lf 13134568226422340206660) (lf 112163071557696) (lf 2550349836)) (node (lf 136352328261784) (lf 2056403) (lf 139651399532616) (lf 136352328261784)) (node (lf 48933166948361) (lf 17248821441) (lf 8634085144969901506636) (lf 48933166948361))) (node (node (lf 5436088337) (lf 1810525) (lf 3359091) (lf 138003608961118)) (node (lf 1867941) (lf 8121032805) (lf 126459138850916) (lf 101165807435802)) (node (lf 8523341883) (lf 17114783975) (lf 126458467762266) (lf 8523341883)) (node (lf 59928551710733) (lf 3244303) (lf 1130507969201946632) (lf 59928551710733))) (node (node (lf 1253401) (lf 12913153249393756454942) (lf 3473789) (lf 1130534361642156102)) (node (lf 24741897609229) (lf 7315742797) (lf 8412724187497681911832) (lf 90166933143588)) (node (lf 106115557105825) (lf 2089211) (lf 8412580083304722071596) (lf 106115557105825)) (node (lf 53331750363153) (lf 3326251) (lf 137998775926806) (lf 53331750363153))) (node (node (lf 720660063086346376) (lf 140752589668572) (lf 1835104) (lf 666607518621007880)) (node (lf 7449600047) (lf 17181819056) (lf 136351925076026) (lf 12348883032)) (node (lf 1468216364308684866) (lf 14093884496544902529086) (lf 9371927876426256826426) (lf 1468216364308684866)) (node (lf 12544200349672429731908) (lf 3440961) (lf 137999447015456) (lf 12544200349672429731908)))) (node (node (node (lf 1638537) (lf 51133398278219) (lf 3440993) (lf 138001460477994)) (node (lf 15033958561) (lf 134155788370084) (lf 123158724870216) (lf 855774093314916364)) (node (lf 1414197357364863002) (lf 2040053) (lf 125358016593996) (lf 1414197357364863002)) (node (lf 57729796874249) (lf 3449251) (lf 9150612001129799385178) (lf 57729796874249))) (node (node (lf 1812127763) (lf 6510321749) (lf 3408249) (lf 138001460576318)) (node (lf 7046832167) (lf 61030211084363) (lf 139653412798566) (lf 855774093314916378)) (node (lf 12886466746) (lf 1693419988264484952) (lf 128657893703776) (lf 12886466746)) (node (lf 1679556) (lf 3277077) (lf 134699302060040) (lf 1679556))) (node (node (lf 48929945346057) (lf 140202833862875) (lf 3383707) (lf 16845176906)) (node (lf 59926403915789) (lf 7315497005) (lf 116559775957036) (lf 855774096133701668)) (node (lf 9445602264933595480224) (lf 208915397443676) (lf 8412634126500250615852) (lf 9445602264933595480224)) (node (lf 12396644407632502259728) (lf 3473717) (lf 137998776270870) (lf 12396644407632502259728))) (node (node (lf 1270046982769172498) (lf 140752589668512) (lf 2031736) (lf 882780299124572168)) (node (lf 12886352044) (lf 974931) (lf 119859653066816) (lf 107758045757508)) (node (lf 15436677319) (lf 9445881521099734106302) (lf 9150485886046581620800) (lf 15436677319)) (node (lf 1098995421161226388) (lf 3227975) (lf 137999447310368) (lf 1098995421161226388))))))
set_option maxRecDepth 524288 in
private def p12234 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x62c0d58008800b00040028083039607140038660810702340008005000e03d401483b5076e113421d83c907a210041ff83c30012020c06685d70406041c30e80f681070d6c1ab8005000e023401483b708760ffc00483b30896101c13282670caa06740ec8651036a172a004c18b02e9001e1ad835d0eba000e08d848c8003000c00086450c1e023c324861f033e03b404e40038392071432e4001800603d41ad808d00520ed42268401000a0d5c1ae8001033a001c004811b0aee06b43374009877210c420d83b5089a1004046800503ba18b2003c08d00520ee4218841b076a11341e48005000e020c08d81b30c5900061ad83b5089a10041e483b308960e9c046800506ae0d740e38009023615dc04180010032015c0bb81ad835a0c3a0bbc17702f218ea004c3b90862106c04680050c5a18a41b9825904d2189a001c00506b60d5c1ac835d01460bc400180090c3618340cf811b02fa15ca004c08d000a03cc01483b5089a100404e819f0cbe00240d7409d80520ecc225840703b6030432f8009836a173a001c08d0006002430c861b033e183404e80ef005102761d9844b074e101c00c81df0e8a015c133809d0bed002604680f300520ed4060844d0cbe0f241e880090c550c3e1b9865c83bb18a41b9825903aa06bc31141b3836619aa0e3c3b5089a0f240468005087105e60ac809a82ef0d841b1827d000a0d6c1ae86730c0a18b4136857482eb05d40bb817902c61c7c33040058ea207741ad85ff06ae099400281c70e4507760ee873a80bf18f410185db0c8600fc045805f0e7907762ff80050ea207361ad835704ca0d8c1b0835901460bc4140817d02a617240e086490c7e06d40cf849c838f054c32041ab87fa112c20381de800b0014015c02b00661732051c315061e0d5c1ac864a800b073408d808d0bfe00140e380a30ca2080c2ee865b007e017c1cc40a3839a001408d81ab07d9001600281cd01de023401483b708760f0c2ff85d70146041c32882030bb903362ec803f00a6017c33740a386b617fc1ab826504ce0734077808d00520edc21d83c3076a11341e883b30896101c08d82510bae028c06681a9020e077432985de8bb3195c10185e4854b03043334005839a03bc0468029076e10ec1ff83b5089a0f441e4811b054a001430885d902ed18460c586588bb30f242ec4005823603bc04682c500091766003807e854b05d418a830f06ae0d64152864b0cc10a960e680ef011a00a41db843b07fe0ed422683d107920024308835706b205ec15282f10cd107360e685d90396074432c4611831605da2ecc1cd01ee17fa2ebc6110406175c01f805300be185a07bc0f7011a00a41db843b07fe188c30687470c42080c2ec41cd8bfe1d7431641c7839a071c32c475d86ae0c54187835905e20abc101875b8c1a176608385d8800b0334002807e8ce30034012463382b218ca2ffc75b0c320304338448f8bfe09b4247475b844a184c060865e8c970abc178461d8bb6177400481ac87770eec01445e18bc208942ee425b8c8a089431f41b386e6096a0d6c2c503650026077811b000e002404181ad019915d608d857481eb187407a80f70c1d187630e80f30c951d661b9822504b510e600380808797114c21c8302873301fc1cc83ca8e8b09b40ef441d8e8a0f2a1eac41d07a90ebe07e80e6804300ac010801907530ea41d745a9826605221f7c45307dd0f3e3a283ce87a710c41e943b188120fc41d8455388820fda27ac341082f0d7c21f845308a10c1e18383ed026e0d5c1ac8552860f0c1c1f6c35906ba13d21a6c32506810c5e2298416860f0c1c18b834d07da0f9218bc32d069a042c028831706f211841f6c45307de1d52183c34d023e0fb422f83d9060e0c541ab835902060294056829f0b511d5e1948341021202fc0a4431784a20c3c18b820685ef03e417082f68883110c220440d88a610323aac137023d117622f845d0e6d1d4e034801a8b7316e42d6475186c20be23a7c06d00350ea621d83a88e9b117c1f6474b82061d2639a83408e3f184c15486508cc70c0c1af871f086d194e32982030cc51d1e154816302f51d1621d83c28783112c1e0474388620f323a0c44d0791054e1ae835702a6050a39fc35d06ae051a39ec029076e0e661cc83c300a510b6229842c874b0ddc22e83a5089f113c1af473b86c20bd238bc3250e2d1ce61c382ef06fd0fae1918169049e07ea1d1c3a307d50e8620883430742111a39bc3250e611cd621f83db88a60f6a1cfc441073e0fdc0a4438d81f205221a3c31f071a0d1a1bcc32d06f11cce0a5810b07e60f8e22f83e28e630d3c1bc43dd87ba052c1cf83f68e5f117422f83d88e4b0d7c39283dc881f110c207441588be1052396c31f068d1cae1cf83e702151ca622183dc837b093c0b781bc883f09c42208443083d0a76190829c824f0d740934727825a0dc21e2c43107891c96221845486970cd41a34349849a07020eec1c503b90cc603a801a86270c7c1a5420b863e0cc41a4420584160c4c102472386c20d8c14045b98b7208942de472186be0524228845307e9089e11e835303520b5c113835f082a1c7e22f844e85970d4c16b81a905951c7621f842588a6109238dc24d06e11c661a9823d035208b238bc34106ee1c5621e871388be1172388c32906851c3e1aa81310239) (ReplayFast.packedGroup 6 0x11fc098813708da01940878312805b00b423580d500c502de05b80e881ab04bc11b8367026204dc2368481067206cc0ae80d508d105761708137090204bc1aa81d106fe11ec23e828905b2031c1ce82c880c700b42358063065208dc1aa80d508d2019c23e81b901da0dfc23c82e109020b741d240d586de0eba041c1ed04c6020a033c3550805018e016823706de11ac1aa8051065211b408583e505520fbc0ff83f70e1e052407c80d501ce11a2016c0c108ea00b41e3846b00c60144194835508e611b40f0823b0262042c1f283ef079607fc387828305820e02031c46b00aa01440338397013209ec03182510652120409b873701b71cac2314067805a11ac1e3832906aa11dc239823903c2083c388843f07b610341e581ff020607dc1418291014a05940918478805b0144020802d025e0c52031c26104f500b60608475005a0154033846b00a201041aa80db08da04b4234804f03d203bc18a8105026e10143948481045e11dc11c821503f611bc16f816908e100b6016806300aa019c020846b00a2057423680db82620c52016c02d072611da060c1ed02e90196236838b090100b602781e902ea0154032806300ce0104235805700a2101410a847506aa08e41948315020a0f6415183e30892080c0868341005a046c060867a805b1adc362869b0d8619e40db802d01b6003400c83a90ce10c561948105062a042a202c6c70dd2046c37643cf879e07da201c2d9018e113c3a6811c8803117421e43ff8e3a0d021fec4170e210d8e00a836287f71ca41fb425584aa0b9416943f9826e1c4438a873087e30264125828087db0a1414c43eb84960dc21f3c24b01dd0f860b281f687a71cb418881cc87a30a8c08143cf853e0802139c253047209ca090c133024103d60b681e901e903de0b680f6879b0e4c14043c9826a042a1e3c1e903550f160b7812287870a3406641638492058a1dfc16d053908ae129822a87730c941a143b7887e0d0a1dac39506e10ece0f58162875b04ac1b8422d847608b21d5c55302950e7612d81fc85f7080c17d83428737105c1a142cd850e0b32116c1e104590e6619080b684ff0a3c066427984fe0d9c13c415b83da091412e816282af056c0ab8370870707a4077422f86720e2413081ac83bf067400c83ab045e077a1c0c17b08f90dfe17680ec86fb08e40fd437983d20faa0dcc28d02f5008e0dc802286ef040c1ed83f502910dd61e281da86e70f3c029436383ea0122039c07300350d7e029841d0101027604e81da86970ce40d7433384060a940a5420b870a082a18ac3e307b10c3e1a78716860f0d543aa4303869e0de2166c35105990b261a882c8858f0d44163422b86a608aa169c34f06e904761aa811c845b0d4c116422986a608a2090c3550241047e1aa811e85a30d3c1bb42cf863e0d2a154c44307cd07fe22981fe854b0fec1fc42a387f60f82150c42308410a7e211841084db108c202425b886a10ba12cc435085108d621a842683cf117c0f3423388be10aa118c3f1086508be1f8840883bb10c40ee420388b60d7a100c45906bd07fe228835e83fb115c1af41fb88aa0d7a0f3c4370605077620581e680170e7400541db8736002a02fc08500bd07461ab8738839b0c8414f41c786ae0e0a0d9c35706fd06be1ab837c835b0d5c1c041ab864607f20bdc35905a505de1ad823082eb0d6c119416386b608ba092c3210545048e19082a081ef0c8c10040f5864607fa077c32303f503b61ac82d0819b0d6416740a386ba0492049c35d0245020e1ad823480ff0ccc1a3406380c6015202fc03b00fd00ae13281ed046500a61e983cc803b1cfc001400987e2100a003c3ad08960f1a000c0010b6900161dc802880071d44001873b000a17b4048802b000e1752002c08d011600142ed80078406028a001c73b0006001c2f685e9020e1752003c00306c60d6c1ab836106b2002405182f1000e09940be81c10502007431f86410c92172432181b50336127200ec35b06ae0d641ae811b09261234248848b026a06a43198488800f0d8c1ad81c1003a18fc12d8641000e172200ec35b06b20d7408d848d0922122c2f081a9020e184a004c75b0c3d000e39d805f00020d5c1ac800901460bc4101801d000616b200ec0690039000e000835b06ba16e400185b680130d8c1b08009060e17bc2f885e70146080c041827d0be607040d4826d094d002602f80a30406002400085bd0e9e18da004c36106c6080c13e835d0012096c112811b091e1962004c36106c6080c13e835b0126046c32080090bf9024e1ad835d0919017e02f8623019a18b40e8809301da00a2049c6230c5a07441db83b9087610c41ff841b01de024c31440ef8c4618b40e880ef0bd503b6076862481e7019400d4093840618840b1809302f503be3ac861e819b00042d8835706b2033403480a305e200760be801c81db00bc2e240cd8c4a17ac311861f06c60d6c1b085f90eba09f431482250011017e02f80ef01da183a02fc05f0c3d027621883be812718b4154860c81070d8c1ad85c10382001c2f7405f81e61832000c0010bd203042fa402b812617ca000c02b00021d42004c26d0961001e0da84a4800b0234047864480030d5c1ae814700020a9430a40018002001400381cb038a07343304007800a00041ad835704ca073413380f500be)) (q (ReplayFast.packedGroup 6 0x8ee11d843082a7054c00144b184a209ea249c4930b11101e09984070205035e36e86a501ae1baa253c35306aa15da252c133023d05de015817688b7116c1078211056a163a075c0fd01d50f761ee810284470fbc1e58223023d0f2619683c8892704c42bc44918266052a01fc03f06e5115e09a8456891f156c107855885a70c941694457826e15c2106c4570afe160c106858688af115c108820f0af90fe61fc82e880ab015410442c7850e0b1a246c34f06a21672245c1350291120609e822e88d30234168415f872a057a177c38705dd06ce1c381b2876f0ca41db42ef85de0bd2214c1af0e5e040a1fdc35306a2159a155c3fb020909a605c82aa837709a40dd4427884e10a2103c265040d118e09e80a288bf05f40d242ad82fa0ab21d0c3290741059e108816707430e841c2441f883e0d0a22ac1e10e310f461a8845485f70f4417d445d88ba0b5c16c855c88bb165c16f856a88b70ad415d858a88b30ca408444578b0208542bd42fb88920bea047c08f05a111561a783530b45114e055810288630d4c21843ed81da0fb2228c585026a1692226c541047214e2225c12b071107560ea8270888713fc11c850088770b5416c84e4887314f4120851e8357041402081aa886f10dc293439f873e0d0221bc2390a510ffe16a83ff02f510d61c982f48867025413c4327864e0e6a218c1e1079d0ede1e583b6885708ec11f8532871b093413b4389828a028a173c38902050b96097838c80730b9c172803906e505760ae871084b70e5417a41fd83fa096c215442f814a0c4a213c2d5084d10ae14482e3058d10a621482dd05b61582214c56d05be1662213c2d905ae157a211c4230a3209042944423848608fc28e416981f2038a0a6c169029910861718408883b0294074441b85ae0b5428f44178e6a0cfa1d6c0a502050d761ca82f883a30b6c0e8431d85160cec18e416f86ba0eb2077c24f02de03ba209c4130b1a086426b4413842a085c269441180820412166c2d50599102e08b860888130cb409a82d088070d4414483270796100a1fcc3f908c5101e39782d0880b05ac0aa43e7869e0f9a201c43f0681051e0a3871088030eac38843f988820d321f3c1ff087e0d321efc20d041e14521ebc34f064a0e6a1d7c41706890ac619683f883a30ac40e8422b847208aa1d4c39305f100860068020835f04d41814159870e06ba04fc159013d0e7614681cc86f70dec132439184c605da1c7c23b0486146a1c5c129024d0e2605580ad09c90ab619d82ac83a30c9c14281d106810e1611d81e103ed0b4e169871506850e0602080d086e7021c1c04097812e021c01c8372870300d439e435f810e0d5e01c8052802b09240e04007802a001a1a3c14706810cde200834c866b07a41f34315866a0e3c3964299850e0b5414c431385160732187c31906220822174c32505a50b2e0998736852f02b4081425f866a0d1a049c1350606023e0a4808d854a1192032c36d00c9022e045808d0e65008e0958092800f00bc04782250046001c01d8080846b022c01f805906bd08c606583d704620ba2119c261071209da0fcc4cb008a14aa0e8c43f084a0a5a0d7c2ef066e06ba0e3c3970e4d05ee143829682d30bfc0b4415585160a7206fc135029503660be82ae81ab034c031c06308d5031e19782890cc5019e19b81d080c7019c23f839100c60c4a033c46901aa019c087847708ea092c06f832906aa018c0e08471047a07fc21f8341056e11e40dc81f908f9019e23480d501b211dc239839500ce0704238406781be0d54121844f0466055423e80c700ce04bc09b848104be11d40f082270596094417081c682ab037c1aa824304060a8c0dc815481b3018c23480d508ee0914126817b018e11d406c847082f711a406a8477048a08dc194835501be11cc23a847d03c205ec141866283f3031c06cc1a90dcd035623480d9021e0d5423a823901be080c15180d502ab11e407bc0af02050356087847504720d5406f81ff087e080c15181b908fa019c06a8329020a0d0c020821501ee11ba06fc2d905ba11f40dc847881b3018c194835508e608fc1078343087e0f6c0ff810301be0364350414f85c20b420a3c43f07b60412031c063028d053608282a308920d0a0a3c0d308d103b611a83de81a704b41d7406380c611aa068c24b078d018e0168063019e02c405586cf01a21b4c05f86d681a3053c0fc40b5826e0c3a031c02d03d611fc06780c701a2053c23e81b901da02d417580630236034c083c2b5056e12da069c6a701ae1b7a031c0cf016a034c06b80630d7d034e3498697020e1a72068c14d06de0d9c068815f028e031c1bf847c81a3033c0a881550236034405880d282ab033c0aa40d181ae034435142c98e4a040a0a6c02d059205341ca831482bb10fc1ed810282ab0554058815c82ab035c0688698829b05340aa80cf016202ac0ae81f90236034e34f80d30db5097e12f8176862b0dc4184817b073211f405580c70c0d0b261ab8147000507e636a86b3020e1b3a0f5c391059d043e123810e836f119c022847282d307e408282a30825057634a86bb01a61af2087c1eb02e9018e35c81070d6100b6031802d00a211fc19a810f02160f941ed8103014a02ac23480e906d21cb2087c335065a12041c2872c80c700b4235806300a901961cc80e880c7) (ReplayFast.packedGroup 6 0x62e04a818b0262100428d8554831714241588506831302542584045808a13420c3c4fd047e14020c2c25d04f9046e098811b035d060e17085550a9a0cac20340c186de030203bc2ed00ed05c609b830282d70d5411140eb825a03aa094c24d05010206094846280e70204039818d0312061433f4081810205ac0cb818f0d0905ae37d819d0cf9020604086fc82a30e4c1c64069834a01a410240e586460392040c0810e09053e0b5829c829b0ca427a4143815a0b22099c26303da058a090c28305fa053c066411b81b6118423283db07de0a940828491046a129208cc2cf0221045e12081d4821f0bcc1b840fb82d60492079c13f035903b619c81b281cf0e4c38d40e587260faa065c35906e10316076829a810301cc0c986868053047418380cb0052020205fc28d024501f6025869080eb03c4118407380e61a040c586fe80e7060c0c3868a80e3131c264820f09a1013622b8492803303f403e80c5003202fc2d7807100fa16cc00cc04d018a0c7c07e8073022e01d42e880190c0101ce31a80e7009b03141918073009a01bc2fd40c581fa0314191804d01f5031606280e5021e03cc0738634821f02540628323009e01e2072c0fd00fa039207dc31f022e03ea062c0fd018903ee07d80190c6901f607e807d0b8e031618f811080fb01f408c810f063e03f402b8117018a18e2087c3990b8601f407e810f00ae04660678020821f0c7c20540fb863e045c2e940338066077a073c0190ba501c603885bb003216aa072c31f022216ca03ec04b00fa199205fc31f022e16ca03ec07d0322063c336407d83020dac190832300fa193c0cd864c80fb07040b8404b84de0cf41ba804b019e03fc0588111017d012e1b68375009601f4072849b09120bbc22540e588d604ac20e815101ce04bc07c837680fb02c41a5404b84de0aec1b681b7009601f416b814d094206fc254407d837211f2025c1b7021e09bc15d821b06da06e41a9804b00fa12ea025c37506da012c177849b04de043c15d821b06da06dc1a98485094206fc25482c901ca06a405e86e102361b02025c119021e09bc15d821b06ea0db40db83530286012c25f807d860a0c4a025c10f04de0aec10d8353089e1d3420a81ff08c20dd41b681b7064a0954090846d04de012c02b810f0576086c03e835303fe11841fa811902660ba4248873701f60dcc112802d0d6904861168121093612541af8498824304cc09082d1058a1b2a116c455045a0bec0998121058a0b421bac0d3036e018c15cc2b907150db615a826e86af0e1c17a42b7847a11c210dc21b06da0ada17dc4970936101424a414d88de1014238410f88ea06dc087826f056a11ea087c26f0372043c1938313014a11f423982bb08de101423882d705f6083c0ad84768097012c0a6835706db11d4193823d06f211c21abc10f064f11cc121823f08e20d2423b414d829a11ba15bc23d047212741a4849e829b0aec137404b829a09bc15b804b08ce085c0688476856f0534087826f036e06e40de847508fa11c41a982d705f60c9c052831308f506de13782b708f1053613781b708ce11cc109814c869709bc15b82b509060c4c242432f81620c4a046c08d035d0c360b68382837f05ac0df417786b605da072c35505d20b2407c80a501c90c2e1b482ce860b029416442b981620c6c0e640e78256039a137c25f08fd0826031813e820f041c06a41518256028a083c129014503661b7816b0385027e11f852a812313bc11c84f080f704ac074407784c60d2a035c13308d21242032c13309a61242018c30d06da049c03280628033036431c810700ee027c03b82b900ea01ec035805701b20c7c2df85e30c5e003c0188019074e0f04048864702a2044203dc06b00ee0ae406c818100f601d42df819d0cc901ee020801f00f507d6194874a820f01dc15c809901b20c7c088863880d701dc15c806b01b218e203bc2b9008207d4083807683eb0ae406c836b060a0d94185826f03ea18e4327806d05020cbc0d18208865f0c7c1ef85410422143a137c0d90c060cbc1ba835704de0364332437581b20e64305435786420c8c056859a865f0dac1e6409181220d5a184c32907550116022852e85730c8c0db4107861a0db4093802c81b3041c15982b705720cbc18f854d06120c1406c432f863e1452083c32f06420c7c08382110a8d041e190831f0a8e0cbc190820f06ea1444190817d020d0dd6190851106160c14104836b06420d940d28753050212d2197c321064612b418f8323056e12ba134c32f04d105a6098816902910ba61aa8720855f094c174427f841e0e8208ec13702390226175827e806f022401b83ba81bf0cbc05c84a6817f02fc06180bd0dc502fe36c80bf0da1023604680de815f12e405784868517092c1cb8271812a0a020e5c1d3039609c2029c37500a505d60be833b05160aba086c31902e9014e084810d0122014a12bc25701021d0420c415f825a03f40af40db865a036c18144d389a60fd21d9c2ed0199091e12383b28a3706bc046849089af04c408f44d387de047a253c131021110de17683c286bf05b40aa405980b20d7a163c2d5058d10ae215843682f70b540bd40e38256038a063c34f094d022e1a880c6810b021404543f1872e0fc2265c23d03f50eae1d5834085570aac24844b785e20bd2218c2530605))) (q (q (ReplayFast.packedGroup 6 0x10fc1ed81e90176106c0a640c985b2042a05dc2370355005e19e8111002d016e1a8805a80e30b5c27d405b85ae090c0a64055826a02ea01ec03d0692106a01ec32906a20c9c1cd403b8076133c01d80c9042614b40648217043200ec29f8513066a0594125837900aa0c34290854b03a2151201dc0c9009600ec01e80a906520d0421f83db03ea0414052801303f2131c18981ef08061332009c329068210fc1ed8105002607d201ec03b067a0324025807106a203c411b824f029a0b5c262403b86a203240258213007a03bc07b805b046e093401d814c80b7084c1948341087a0f8c1a3805b079208cc29840f7842613f2077c03d01530ca40258341087e02761ed841101a100f60648217042614a4064821706520d440258341087e0f6c0778237049e053416b851c8027004c1a0843f06a20a1c1ff80a9079600f40b0809d06c503c61948341087e0f6c077c411078d02ee1948103073e02ec22c40c9867a045400bc04b0ded002e194833f087e109414c817b085a0b541f783db06a20e6c07b800b05aa1c4421e8351065203bc1cd400b802e0a1c1a8810501520edc0b0803d0016076c1ea81dd043e088416382cd09ae03c4064410b85ae1372084c13d041103ce1c9816e8093123c02482150ac503be14383ff03e2079a074c16d0249037e1a8848d041e169a02ac33b02fa07a402a40db89fa090c27d40d98a56090c28f40cd851207841db407782ca01da063c44f0e2606bc09a826b066503161c081468187085429e407780ee0c040fb40c18432084426a40bf872a12da05ec4db05be142a050c2d7035207f204fc24506e1025e15a8542812b009c074409386ca0be2030c0610a4d024621381fe811b0c9411c8253083d022e20482f70915021e2188273025e02540af408581320e4c09440798a1e09042854077879e0bfc1cd406580ca0d3c28b406b848a08ca032c06b00ca01d61c3807680d70d44289406586a61432030c35309950176125827680b3033418c816280a3027c29e4025838a06d40ec83b100490126108820f0ab500fe056829705660fb2014c0ef06320f12013c12b06de00a4024818d04be13dc2a680270a5e0f1c020810507b20f8c06f402784be04ac01484f706aa009c060844d007e01440a1854680a300fc12f812b005213dc1aa802701821134182825f025600a427b8355004e03042268541007e0804136853903c20144291805902ca08ec02e8227035206ea02cc25f005200fc060853903c2009c024854d089a02fc045855080a3097c0148027025613dc1aa80c1089a00fc0fd840f00b100fe12f8029025613dc0c68049007e151c03080a500ca154416b80510a45019614683c30766060a030c25f005200fc2a38065053e018402cc02904be030429c80270a8203641ef838502ca049201fc25f005201242a6828505b6148c02c8165015a0acc01f406587d2097c095802909ee063402480df0a99018629182d700bb0e742a8405986de070a028c36f03810126060804900520c2c29c404986d2009c0148049059e1502024c369025a04ac01480490616044417784f7026205042aa86ef04a610a4061809280930b3c283402980520116194804b068d00fe062810280770b5c28c4029804e04ac014803b007e083c278403f807600a4060812b004e024427884ef04fe0d4c0f0815d07fa059414a83b7014a13cc141812280770dbc095802900820f1c2764035851209a2014c027025a00a4020836f006a0f1c280820f09f900d601380c1025a00a42218355065200d427f81e102ba0ff41db8343014a0a44141843f0a0610341f08122806b0dbc096802900820f1c27e4029865204c40148711087a11241f182a50212052405d815c805304c41948041004e04b41b783c700520f6c01a830902960fdc1548109017a040a01ac329026200a41ed833d00c201c401a810b07460aa422483f7068205240618102806b02540208051022201e2014c13107ca0fd421f8756804f0304095812d06d2033c133818b031a0c5407980c7035a04c401f804101a200d4194804503120f6c1f781030e1e047c050803b010a012408d82570a4e009c0f981ef079600a416081fe809304c40c483ef023e00ec1ed81030e1e0284009832900ca0124248808d054a08740b5805d040501261b78369012a018413d804904a20ef406d83c100b10196098818907b6040c1f7870f01420ca41b7836903e607841e581ff00ba025413d82510126030c19b405d85820ca4098806b061202340e982a700e901161b4836f01e6031c02080d1006a0ca4098853b0a6207cc0f08281012a0c240a583dd06660fd405283cb05260a0c0e68548806b0104068836906de03cc0638555008a015c098832d006a1244032806b011a0fd41f982a50e2614e410e816b04060af40908550806b04c4133809504f6094404980db006a021c04b403f831a06b40988369025a04ac0c580f3062a06cc08283d907b61c4c1f1874d07ea1c3c08f8555055610240d783c90b52074c078805d007d06ce0c681b3035906261b7836907ea11840a58189059506ce098810507b20a8c1ed83e308920fd43ab41ad82560da41b7812d01e6063427c827704a209c404640f38672098407941a58296154c1a6418d825a11b20c5c12b025a0c541b4836f0502025413b82510466062c275808d09f1) (ReplayFast.packedGroup 6 0x9c00e80e502e6055423f817f07f201cc251401783720d2418a82610066005c1e8832f0162000425e84c3095600b4260403381a600ca00dc1b9086a006c22f82f0806702c4019404385c210d201cc03906420e4c003827505f20bd40a98157021e038407f403980720e4c1e94039869200ce000847e805b0b8c19582d700aa11441d2402b848a0612012c3210639008605680ab0add003e05c800e8037008409281cd03460c3c07d800104be012c04a801b090e01b406b402184be05d401081bf03720bc4058808301a6012c08880030de612cc26081a90955008621a80b101a6009c01081a3053a0bd418c831b06220d9c1c38127021a00b41034021886a0bd41b08367070e00ac1028389005900460058514801f012c372400d808608dc0bb842a800f00341c9800702a2007c02e8038801b11bc003c279000e0ea40a8839304f2003401182cf013605e4031804b01ae121a006c279001a026c03180b0801b09e4003c099000e0ea41c9805d04ce015c07f8069019e06040d1804b009e003403e86a90d561ab433a81c5001d0036006801100421a32008c0250e121c2c34480610065003600680110ced001e13c81a700360cc4037804b0d5e1be436486f50de61a9400386f080c307240e78706801f003c019405b815a02ac2ab4055847a0182014c02900010146059805a8093084410a8528805f102402881ae8027004c011c0010016147c0178023009201c4005800108720dfc29e854900ca0f5a024c00b0002025402440238152008c017c05b0005008e01780230002002c06c853d0a56083c1fe83d706a6152403a8534805f008c000800b01b201540a683e706a615240358534804701c4005800100ee00bc0118089012d008e013853d0a56083c1a28449054a05a427980e3004603e418d848b0766152203bc0770016000402ac2b500aa150a03bc00b00020124194802706821124152816900f613ca038c05b0002002c281402380460b94071404980921392032c34f018d01861a880a080b7012c069805b00c20a5a02dc3290002016c1a0403b864600ea031c0fd075100ee1ac803a80c30ca43a4405b887e0f6c22984e4807b085408b4035869a10fc1ed82e6805f0b6c16f84e4804b00bc0124001806a000403880eb0652012c1a0843f07b6016a01ac071006a0e740258329068210fc1ed845301d6042c2744035873a00d403880eb0212041a01ac00100c2108c01a804b06520cfc21f840d00ee049201ac423007a00d2030c39d00e20c4c21a82f101d61204031403580960532000c0e9000203ac0384001800201840258065042a02f401a406580c20004025808b00690186025809d000201e4030806509ba012c194833f088e0a84120811704a2012c048814c80f3027403c84dc813b012c194841708a500d602c803481230e7412383fa81170e7422e407985ae0e7427440658002138a01ac4e3042a019403c814c800303a400f808b00e20fc4190824b00960cf4089800102ae00d2045c35d00e30e74001406180ca01e41d7405b88a6137a02cc0ab03e9011e1cb804680ab0bac21a405385d60a3c156405184a20b8402c404985be147a023c35b013d00f61a780de807305cc01e8039034206540cd867e807b00e401e8197031e1a3201ec683033a1c0201cc039007a06440c9868e807b1a2c0cc870c8077092c0e340398e061bfc0cf8680806b0a2c3664017856e11d2001c003007a0ca40258341087e0f6c22984e880170ca40258341087e0f6c14b40038016000c01a803b007a005c1a4804b037e00e40de832906a20bbc02184f505b20124099835109ce03342704017837a0d24194804b00ae005c0258351008613d416c84de808708dc1c8842a807b012c009809480730ca41a0843f07b607d40828043008e00e41948341087a0f8c21f83db00a900e6052831306520d0421e83e300ae153c20181e3014e02e4029401786520d0422482a5087a0f8c389843f07b614c408281350916069420480390791002e01a8003007602dc1a4832900960d4402b8017001610ec27a4013814a07d2005c0510026002a01ac003009600d401e81bd037e0d2419e820d030e0d4426c82d9075d00f6001804b0692005c01e403580060d2405b80030652012c02d8509068210fc1ed80610069016e0de833d0652012c0388035067e06fc1064035888a096421f83db006a016a038c2e101da04bc1948341087a0f8c21f83db00b602e422c406185c6016e08180a50626141201ec18706a20ca427a82d50a05005e12780f08007000c01d80170652012c0ad8071068210f42208713007a02a405d8061071e016c21781f480c3012c1a880c9029900f6194804b068210fc1a88091013a00f202dc0610b2610842c84003865201c4025834108920a9421e8713002e0e4c0ad800301b6016c05d808b0a49036e1948341087a0f8c21f83db088202ec03080550b25018616b806081770984117812f08660c2201ec05700960364009803c816f009c05b40718176012c06d8351065201c427a40bb8152005a022c0410089000e1258323004e0394079813f0005005e00b8351009602ec211814d05ae1464107851c81770ca40258341087e0f6c1a881e90176053416b851d06a2012c1948341087e0f6c00b81e90176053416b821501de142c20880f481df0d4402583290682)) (q (ReplayFast.packedGroup 5 0x5540108165002a0d1422382a1087a1c4c21f8317081a0f6c220804900020e14294803308a6001200bc01300aa02fc001400580aa159400281468027002402e800d801200340588028801b002419e8056801300ac008800d0012002c0608711087e0f6c0fc8104801300340058011001201140124009818a004a002c253056208e41298431055e0234139803d027604e40e581d7006e0014004874300be08ac11482bf03ca06c2006c017002a003200bc0110072002c00c801b0a92012400b800104a60b4c170825a803702140064019801a0214009c00d049e00441e3800b018601040a3400d80a2004c01180a5001a07d200bc00b0a79004e0088013002e093c15d80f0802f002c29e80490072002c2a483b9088e0a8421e8713025a005c0438000802f00641ad82490769004e00580390a92006c025800b0a8a0d3421f843d0e26004c00c83ef064a0e5c0968017008e13cc00080b502e204dc08e82c302d5006e00c8397025a002c01c80110076032c023824d00021524192852b02ce147a006c2bb0021000600080070a6a007429c807f0a6e00fc006825f003a00042b482dd0035003600c801d0002097c006859f05aa0b6c2d0859506b2009c073401d8002001c016401b800e167a006c0070003097c01784ff0a6614e40168031051a003400d80010022029410a815c801b00c4006801d00460294293820f02b9007600e805709c1007621b853b051a053c008821507ae007406e815c806300bc00140178032005a017c1eb0a72034c02581f501561382015c00b0a06015400585490056000c00580890a8500ae015843505c204d4194808f01f20ea2015c2b5001604d4194800306820cdc21f843d07b61c4c29e82530a6a00bc026402182e6055200cc0930062006418f8111064202cc30480af00b601540a28021026a18c2008c25f002214540258329068210fc1ed845309b500460088511001e06e4015405d851a0734052800703ea0574044845a80af06e4007405586fe013e01c8002809b0eb4011403981020352012c0c101a2104a007c0d30006044400780d30222000c012804302b20504026804b0ddd009602a804f000e00e4132835b004900e612f80d30071015602180d3070e000c08c813f0416019c007404f8202010e069812b0712020c06980030256001c021835706f6028a021c38701a604641058159001d00e60888003001d00ce1a9837c804b07b4012402d801614d2015c0110a21003e007854c803f034c001401d865204d4025839e80030f14000401b851a0efa00bc24d02dd001e0038039072600aa003c00700860d24128804b062a098400d801f002e) (ReplayFast.packedGroup 2 0x25f08fe000c05b80010016000c04b80590006002c27240038372000a000c0010006014c00440038006001406a400182ea0002002c0050086000c15c80058016007c0278549009600d2000c01300120cf4007804b001a00440038049002e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12234 : (runProg 5 (evenMask 217) (s12234,get4 s12234 0) p12234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h78 h84 h90 h91 h104 h107 h108 h116 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3898 u14 14) 69) u78 78)
  have u20 := (R (R (R u69 (R Z4052 u14 14) 69) u78 78) u84 84)
  have u26 := (R (R (R u69 (R Z4060 u14 14) 69) u78 78) u90 90)
  have u27 := (R (R (R u69 (R Z4064 u14 14) 69) u78 78) u91 91)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s12234 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2188 u108 108),Z3663,(R Z6334 u108 108)⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z2506 u104 104) u108 108),(R (R u69 (R Z4120 u14 14) 69) u78 78),(R Z6859 u108 108)⟩,⟨(R (R (R (R Z1282 u73 73) u81 81) u90 90) u91 91),(R u57 Z2943 57),(R (R Z4984 u14 14) u78 78),(R (R Z7810 u104 104) u116 116)⟩,⟨Z1818,Z3260,Z5610,Z1818⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z2302,Z3762,(R Z6468 u85 85)⟩,⟨(R u1 Z817 1),(R Z2611 u118 118),(R u69 Z4496 69),(R (R (R Z6972 u28 28) u70 70) u85 85)⟩,⟨(R Z1471 u30 30),(R u126 (R u121 Z2996 121) 126),(R (R Z5008 u14 14) u78 78),(R Z1471 u30 30)⟩,⟨Z1838,Z3337,Z5833,Z1838⟩⟩,⟨⟨Z440,(R u62 Z2362 62),Z3860,(R Z6584 u104 104)⟩,⟨(R u20 Z980 20),Z2726,(R u69 Z4716 69),(R (R (R Z7326 u77 77) u83 83) u101 101)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5040 u14 14) u78 78),(R (R Z1602 u79 79) u91 91)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u104 104) u118 118),Z3422,(R (R Z6040 u70 70) u77 77),(R (R (R (R Z1974 u70 70) u101 101) u104 104) u118 118)⟩⟩,⟨⟨Z559,(R u107 Z2433 107),Z3882,(R Z6672 u101 101)⟩,⟨Z1113,Z2825,(R (R Z4929 u14 14) u78 78),(R (R (R Z7572 u83 83) u85 85) u101 101)⟩,⟨(R u1 Z1668 1),(R u126 Z3195 126),Z5264,(R u1 Z1668 1)⟩,⟨(R u57 Z2089 57),Z3570,Z6224,(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R u107 Z2239 107) u108 108),Z3696,(R Z6362 u28 28)⟩,⟨(R u7 Z713 7),(R u57 Z2518 57),(R u69 Z4372 69),(R (R Z6872 u101 101) u116 116)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R u121 Z2951 121),(R (R Z4990 u14 14) u78 78),(R (R (R Z7838 u101 101) u108 108) u116 116)⟩,⟨Z1823,(R u126 Z3293 126),Z5652,Z1823⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2318,Z3789,(R Z6484 u85 85)⟩,⟨(R u26 Z873 26),Z2632,(R u69 Z4536 69),(R (R (R Z7025 u70 70) u101 101) u116 116)⟩,⟨(R u126 Z1530 126),(R u57 (R u27 Z3022 27) 57),(R (R Z5014 u14 14) u78 78),(R u126 Z1530 126)⟩,⟨Z1879,Z3353,Z5859,Z1879⟩⟩,⟨⟨(R Z462 u14 14),(R u126 Z2382 126),Z3864,(R Z6596 u116 116)⟩,⟨(R Z1044 u5 5),Z2741,(R (R Z4744 u14 14) u78 78),(R (R (R Z7360 u28 28) u77 77) u116 116)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3120 u108 108),(R (R Z5046 u14 14) u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u7 Z1986 7),Z3443,(R Z6068 u70 70),(R u7 Z1986 7)⟩⟩,⟨⟨Z577,Z2459,(R (R u69 (R Z4056 u14 14) 69) u78 78),(R Z6688 u104 104)⟩,⟨(R (R (R Z1127 u70 70) u85 85) u118 118),(R Z2848 u56 56),(R (R Z4933 u14 14) u78 78),(R (R (R Z7648 u28 28) u85 85) u108 108)⟩,⟨Z1749,(R u126 Z3203 126),Z5290,Z1749⟩,⟨(R u121 (R u107 Z2112 107) 121),Z3578,(R (R Z6244 u77 77) u83 83),(R u121 (R u107 Z2112 107) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2256,Z3713,(R Z6424 u83 83)⟩,⟨(R u7 Z722 7),Z2567,(R u69 Z4408 69),(R (R Z6899 u70 70) u116 116)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2955 121),(R (R Z4996 u14 14) u78 78),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z1830,(R u126 Z3303 126),Z5712,Z1830⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2345 u77 77) u101 101),Z3823,(R Z6534 u28 28)⟩,⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),Z2668,(R u69 Z4624 69),(R Z7174 u77 77)⟩,⟨(R u27 Z1554 27),(R u121 Z3045 121),(R (R Z5020 u14 14) u78 78),(R u27 Z1554 27)⟩,⟨(R Z1894 u5 5),Z3380,(R Z5984 u85 85),(R Z1894 u5 5)⟩⟩,⟨⟨Z493,Z2401,Z3874,(R Z6632 u101 101)⟩,⟨Z1077,(R (R (R Z2769 u85 85) u101 101) u118 118),(R (R Z4749 u14 14) u78 78),(R (R Z7491 u28 28) u83 83)⟩,⟨Z1638,(R u62 (R u57 Z3129 57) 62),(R (R Z5052 u14 14) u78 78),Z1638⟩,⟨(R u7 Z1993 7),Z3519,Z6110,(R u7 Z1993 7)⟩⟩,⟨⟨Z584,(R Z2475 u64 64),(R (R u69 (R Z4080 u14 14) 69) u78 78),(R Z6704 u116 116)⟩,⟨(R u7 Z1145 7),(R (R Z2877 u87 87) u103 103),(R (R Z4972 u14 14) u78 78),(R (R Z7746 u28 28) u116 116)⟩,⟨(R Z1759 u97 97),(R u126 (R Z3210 u118 118) 126),Z5519,(R Z1759 u97 97)⟩,⟨Z2141,Z3613,(R (R Z6276 u77 77) u104 104),Z2141⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z2262,Z3752,(R Z6440 u83 83)⟩,⟨Z803,(R Z2582 u58 58),(R u69 Z4432 69),(R (R Z6921 u70 70) u77 77)⟩,⟨Z1447,(R u121 Z2961 121),(R (R Z5002 u14 14) u78 78),Z1447⟩,⟨Z1834,Z3322,Z5739,Z1834⟩⟩,⟨⟨(R u1 Z389 1),(R u62 Z2351 62),Z3835,(R (R Z6562 u28 28) u116 116)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u20 Z2682 20),(R u69 Z4688 69),(R (R Z7307 u77 77) u83 83)⟩,⟨(R u27 Z1571 27),(R u121 (R u107 Z3056 107) 121),(R (R Z5034 u14 14) u78 78),(R u27 Z1571 27)⟩,⟨Z1937,Z3386,(R Z6008 u101 101),Z1937⟩⟩,⟨⟨Z547,Z2425,Z3878,(R (R Z6656 u101 101) u104 104)⟩,⟨Z1083,(R u62 Z2781 62),(R (R Z4924 u14 14) u78 78),(R Z7512 u28 28)⟩,⟨Z1649,(R u126 (R u121 Z3155 121) 126),Z5248,Z1649⟩,⟨Z2052,Z3563,(R Z6188 u85 85),Z2052⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z2502 u104 104) u108 108),(R (R u69 (R Z4100 u14 14) 69) u78 78),(R (R Z6769 u28 28) u77 77)⟩,⟨Z1182,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z4978 u14 14) u78 78),(R (R Z7766 u28 28) u116 116)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z3234 u64 64),Z5586,(R (R Z1790 u3 3) u43 43)⟩,⟨(R Z2159 u58 58),Z3619,(R Z6304 u85 85),(R Z2159 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u107 Z2233 107),Z3670,(R Z6342 u116 116)⟩,⟨(R Z625 u5 5),Z2507,(R u69 Z4232 69),(R Z6861 u116 116)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R Z4985 u14 14) u78 78),(R (R Z7813 u108 108) u116 116)⟩,⟨Z1819,Z3261,Z5615,Z1819⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z2308,Z3763,(R (R Z6472 u85 85) u101 101)⟩,⟨(R u1 Z823 1),(R (R Z2612 u116 116) u118 118),(R u69 Z4512 69),(R Z6983 u70 70)⟩,⟨(R Z1495 u85 85),(R u126 (R u121 Z2997 121) 126),(R (R Z5010 u14 14) u78 78),(R Z1495 u85 85)⟩,⟨Z1848,Z3339,Z5834,Z1848⟩⟩,⟨⟨(R u26 Z450 26),(R u62 Z2365 62),Z3861,(R Z6588 u108 108)⟩,⟨(R u20 Z983 20),Z2732,(R u69 Z4732 69),(R (R (R Z7333 u28 28) u77 77) u85 85)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5042 u14 14) u78 78),(R (R Z1603 u79 79) u87 87)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z3425,(R Z6046 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩⟩,⟨⟨Z573,(R u107 Z2439 107),Z3883,(R Z6680 u104 104)⟩,⟨(R (R Z1124 u85 85) u118 118),Z2836,(R (R Z4930 u14 14) u78 78),(R (R Z7578 u28 28) u83 83)⟩,⟨(R u1 Z1672 1),(R u126 Z3198 126),Z5270,(R u1 Z1672 1)⟩,⟨(R u57 Z2091 57),Z3572,(R Z6226 u116 116),(R u57 Z2091 57)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R u107 Z2240 107) u108 108),Z3703,(R Z6394 u116 116)⟩,⟨(R u7 Z716 7),(R u121 Z2535 121),(R u69 Z4380 69),(R (R Z6874 u104 104) u108 108)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R u121 Z2952 121),(R (R Z4991 u14 14) u78 78),(R (R Z7840 u101 101) u116 116)⟩,⟨Z1825,(R u126 Z3294 126),Z5667,Z1825⟩⟩,⟨⟨(R u7 Z335 7),Z2319,Z3801,(R (R Z6488 u85 85) u116 116)⟩,⟨(R u26 (R u20 Z875 20) 26),Z2635,(R u69 Z4548 69),(R (R (R Z7029 u70 70) u104 104) u116 116)⟩,⟨(R u126 Z1535 126),(R u57 Z3029 57),(R (R Z5015 u14 14) u78 78),(R u126 Z1535 126)⟩,⟨Z1885,Z3359,Z5958,Z1885⟩⟩,⟨⟨(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),(R u126 Z2386 126),Z3866,Z6600⟩,⟨(R Z1046 u5 5),Z2743,(R (R Z4745 u14 14) u78 78),(R (R Z7364 u77 77) u101 101)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3123 u108 108) u116 116),(R (R Z5047 u14 14) u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u7 Z1987 7),Z3445,(R Z6076 u70 70),(R u7 Z1987 7)⟩⟩,⟨⟨Z578,Z2461,(R (R u69 (R Z4068 u14 14) 69) u78 78),(R Z6692 u108 108)⟩,⟨(R (R Z1128 u70 70) u118 118),(R u120 Z2852 120),(R (R Z4966 u14 14) u78 78),(R (R (R Z7650 u28 28) u85 85) u116 116)⟩,⟨Z1750,(R u126 Z3205 126),Z5294,Z1750⟩,⟨(R u121 Z2115 121),Z3579,(R (R Z6248 u77 77) u85 85),(R u121 Z2115 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2258,Z3715,(R (R Z6428 u83 83) u101 101)⟩,⟨(R u7 Z725 7),Z2573,(R u69 Z4420 69),(R (R Z6901 u70 70) u77 77)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R u121 Z2956 121),(R (R Z4998 u14 14) u78 78),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z1831,(R u126 (R u120 Z3304 120) 126),Z5716,Z1831⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2346 u77 77) u101 101),Z3825,(R (R Z6548 u28 28) u101 101)⟩,⟨(R (R (R Z912 u81 81) u84 84) u90 90),(R u20 Z2670 20),(R u69 Z4644 69),(R Z7203 u85 85)⟩,⟨Z1557,(R u121 Z3046 121),(R (R Z5029 u14 14) u78 78),Z1557⟩,⟨(R Z1897 u5 5),Z3382,(R Z5990 u28 28),(R Z1897 u5 5)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z2404,Z3875,(R Z6636 u104 104)⟩,⟨Z1079,(R (R (R Z2770 u85 85) u101 101) u118 118),Z4843,(R Z7501 u85 85)⟩,⟨Z1640,(R u62 (R u57 Z3130 57) 62),(R (R Z5053 u14 14) u78 78),Z1640⟩,⟨(R u7 Z1997 7),Z3522,(R Z6130 u28 28),(R u7 Z1997 7)⟩⟩,⟨⟨Z586,(R Z2477 u64 64),(R (R u69 (R Z4084 u14 14) 69) u78 78),Z6708⟩,⟨(R u7 Z1146 7),(R u120 Z2913 120),(R (R Z4973 u14 14) u78 78),(R (R (R Z7757 u28 28) u101 101) u116 116)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3231,Z5524,(R (R Z1760 u66 66) u97 97)⟩,⟨Z2149,Z3614,(R Z6284 u77 77),Z2149⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z2295,Z3754,(R (R Z6444 u83 83) u116 116)⟩,⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R Z2584 u58 58),(R u69 Z4452 69),(R (R (R Z6922 u28 28) u70 70) u77 77)⟩,⟨Z1461,(R u121 Z2962 121),(R (R Z5004 u14 14) u78 78),Z1461⟩,⟨Z1835,Z3323,Z5768,Z1835⟩⟩,⟨⟨(R u1 Z392 1),(R u62 Z2354 62),Z3854,(R Z6568 u28 28)⟩,⟨(R u20 Z971 20),(R u20 Z2686 20),(R u69 Z4696 69),(R (R Z7308 u77 77) u85 85)⟩,⟨(R u27 Z1572 27),(R u121 (R u107 Z3058 107) 121),(R (R Z5035 u14 14) u78 78),(R u27 Z1572 27)⟩,⟨Z1945,Z3390,(R Z6014 u108 108),Z1945⟩⟩,⟨⟨Z550,(R Z2427 u43 43),Z3879,(R (R Z6660 u101 101) u108 108)⟩,⟨Z1086,(R u62 Z2789 62),(R (R Z4925 u14 14) u78 78),Z7513⟩,⟨Z1652,(R u126 (R u121 Z3156 121) 126),Z5251,Z1652⟩,⟨(R Z2053 u56 56),Z3564,Z6200,(R Z2053 u56 56)⟩⟩,⟨⟨(R Z596 u108 108),(R Z2503 u108 108),(R (R u69 (R Z4104 u14 14) 69) u78 78),(R (R Z6819 u28 28) u85 85)⟩,⟨(R u20 Z1187 20),(R u57 Z2938 57),(R (R Z4980 u14 14) u78 78),(R Z7798 u104 104)⟩,⟨(R (R Z1791 u3 3) u43 43),Z3257,Z5588,(R (R Z1791 u3 3) u43 43)⟩,⟨(R Z2183 u108 108),Z3620,(R Z6310 u28 28),(R Z2183 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u107 Z2237 107) u108 108),Z3677,Z6348⟩,⟨(R u7 Z707 7),(R u57 Z2509 57),(R u69 Z4236 69),(R Z6864 u104 104)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2949 121),(R (R Z4986 u14 14) u78 78),(R (R Z7823 u104 104) u108 108)⟩,⟨Z1820,(R u126 Z3291 126),Z5630,Z1820⟩⟩,⟨⟨(R Z270 u5 5),Z2310,Z3776,(R (R Z6476 u85 85) u104 104)⟩,⟨Z864,Z2613,(R u69 Z4524 69),(R (R (R Z6999 u28 28) u70 70) u116 116)⟩,⟨(R (R Z1497 u77 77) u85 85),(R u57 Z3019 57),(R (R Z5011 u14 14) u78 78),(R (R Z1497 u77 77) u85 85)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z3341,Z5837,(R (R (R Z1869 u104 104) u108 108) u116 116)⟩⟩,⟨⟨(R u26 Z456 26),(R u126 Z2377 126),Z3862,Z6592⟩,⟨(R u20 Z986 20),Z2735,(R (R Z4740 u14 14) u78 78),(R (R (R Z7356 u28 28) u77 77) u101 101)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5043 u14 14) u78 78),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R u7 Z1981 7),Z3427,(R (R Z6056 u70 70) u85 85),(R u7 Z1981 7)⟩⟩,⟨⟨Z574,(R (R Z2451 u79 79) u103 103),Z3886,(R (R Z6682 u104 104) u116 116)⟩,⟨(R (R (R Z1125 u70 70) u85 85) u118 118),Z2839,(R (R Z4931 u14 14) u78 78),(R (R (R Z7595 u28 28) u83 83) u116 116)⟩,⟨Z1712,(R u126 Z3200 126),Z5276,Z1712⟩,⟨(R u57 Z2100 57),Z3574,Z6232,(R u57 Z2100 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2253,Z3708,(R (R Z6404 u83 83) u85 85)⟩,⟨(R u7 Z719 7),(R u121 Z2538 121),(R u69 Z4392 69),(R (R Z6876 u104 104) u116 116)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R u121 Z2953 121),(R (R Z4994 u14 14) u78 78),(R (R (R Z7844 u104 104) u108 108) u116 116)⟩,⟨Z1827,(R u126 (R u120 Z3301 120) 126),Z5687,Z1827⟩⟩,⟨⟨(R u7 Z336 7),Z2320,Z3803,(R Z6492 u85 85)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z2660 u116 116),(R u69 Z4568 69),(R (R (R Z7032 u70 70) u108 108) u116 116)⟩,⟨(R u126 Z1541 126),(R u57 (R u27 Z3031 27) 57),(R (R Z5017 u14 14) u78 78),(R u126 Z1541 126)⟩,⟨Z1888,Z3372,(R Z5968 u77 77),Z1888⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u126 Z2388 126),Z3868,(R Z6614 u108 108)⟩,⟨(R Z1049 u5 5),Z2744,(R (R Z4746 u14 14) u78 78),(R (R Z7451 u28 28) u116 116)⟩,⟨Z1633,Z3124,(R (R Z5049 u14 14) u78 78),Z1633⟩,⟨(R u7 Z1990 7),Z3446,(R (R Z6084 u70 70) u104 104),(R u7 Z1990 7)⟩⟩,⟨⟨Z580,Z2463,(R (R u69 (R Z4072 u14 14) 69) u78 78),(R (R Z6694 u108 108) u116 116)⟩,⟨(R u7 Z1141 7),(R u120 Z2853 120),(R (R Z4969 u14 14) u78 78),(R (R Z7737 u28 28) u108 108)⟩,⟨Z1752,(R u126 Z3206 126),Z5299,Z1752⟩,⟨(R u121 (R u107 Z2121 107) 121),Z3589,(R Z6260 u77 77),(R u121 (R u107 Z2121 107) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2259,Z3733,(R (R Z6432 u83 83) u104 104)⟩,⟨Z758,Z2579,(R u69 Z4424 69),(R (R Z6918 u70 70) u77 77)⟩,⟨(R (R Z1445 u84 84) u91 91),(R u121 Z2958 121),(R (R Z5000 u14 14) u78 78),(R (R Z1445 u84 84) u91 91)⟩,⟨Z1832,(R u126 (R u120 Z3305 120) 126),Z5730,Z1832⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2347 u77 77) u101 101),Z3830,(R (R Z6554 u28 28) u108 108)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u20 Z2675 20),(R u69 Z4652 69),(R Z7259 u101 101)⟩,⟨(R u27 Z1560 27),(R u121 (R u107 Z3047 107) 121),(R (R Z5030 u14 14) u78 78),(R u27 Z1560 27)⟩,⟨Z1928,Z3384,(R Z5992 u28 28),Z1928⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),Z2415,Z3876,(R Z6640 u108 108)⟩,⟨Z1080,(R u62 Z2777 62),Z4862,(R Z7503 u85 85)⟩,⟨Z1643,(R u62 (R u57 Z3131 57) 62),(R (R Z5056 u14 14) u78 78),Z1643⟩,⟨Z2041,Z3524,(R Z6172 u77 77),Z2041⟩⟩,⟨⟨Z589,Z2484,(R (R u69 (R Z4092 u14 14) 69) u78 78),(R (R Z6729 u70 70) u116 116)⟩,⟨(R u7 Z1148 7),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z4975 u14 14) u78 78),(R (R (R Z7761 u28 28) u104 104) u116 116)⟩,⟨Z1765,(R Z3232 u64 64),Z5559,Z1765⟩,⟨Z2151,Z3615,(R (R Z6288 u77 77) u116 116),Z2151⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2299,Z3756,(R Z6448 u83 83)⟩,⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R (R Z2607 u116 116) u118 118),(R u69 Z4472 69),(R (R Z6923 u70 70) u77 77)⟩,⟨(R (R Z1469 u25 25) u30 30),(R u121 Z2964 121),(R (R Z5005 u14 14) u78 78),(R (R Z1469 u25 25) u30 30)⟩,⟨Z1836,Z3325,Z5785,Z1836⟩⟩,⟨⟨(R u1 Z396 1),(R u62 Z2356 62),Z3858,Z6576⟩,⟨(R u20 Z974 20),Z2720,(R u69 Z4704 69),(R Z7309 u77 77)⟩,⟨Z1583,Z3071,(R (R Z5036 u14 14) u78 78),Z1583⟩,⟨(R (R (R Z1971 u101 101) u104 104) u118 118),Z3412,Z6020,(R (R (R Z1971 u101 101) u104 104) u118 118)⟩⟩,⟨⟨Z553,(R u107 Z2428 107),Z3880,(R Z6664 u101 101)⟩,⟨Z1089,(R u62 Z2790 62),(R (R Z4926 u14 14) u78 78),(R (R Z7529 u28 28) u116 116)⟩,⟨Z1655,(R u126 (R u121 Z3157 121) 126),Z5261,Z1655⟩,⟨(R Z2054 u56 56),Z3566,(R Z6212 u101 101),(R Z2054 u56 56)⟩⟩,⟨⟨Z618,(R Z2504 u104 104),(R (R u69 (R Z4108 u14 14) 69) u78 78),Z6856⟩,⟨(R u120 Z1223 120),(R u57 Z2939 57),(R (R Z4981 u14 14) u78 78),(R Z7799 u108 108)⟩,⟨(R u107 Z1799 107),Z3258,Z5591,(R u107 Z1799 107)⟩,⟨(R Z2185 u108 108),Z3642,Z6316,(R Z2185 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u107 Z2238 107) u108 108),Z3689,(R Z6354 u85 85)⟩,⟨(R u7 Z710 7),(R u57 Z2512 57),(R u69 Z4248 69),(R Z6865 u108 108)⟩,⟨(R u27 Z1358 27),(R u121 Z2950 121),(R (R Z4989 u14 14) u78 78),(R (R (R Z7835 u101 101) u104 104) u116 116)⟩,⟨Z1822,(R u126 (R u120 Z3292 120) 126),Z5636,Z1822⟩⟩,⟨⟨(R u7 Z316 7),Z2316,Z3780,(R (R Z6480 u85 85) u108 108)⟩,⟨(R u26 (R u20 Z866 20) 26),Z2614,(R u69 Z4528 69),(R (R Z7007 u70 70) u116 116)⟩,⟨(R (R Z1498 u77 77) u85 85),(R u57 Z3020 57),(R (R Z5013 u14 14) u78 78),(R (R Z1498 u77 77) u85 85)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z3351,Z5849,(R (R (R Z1870 u104 104) u108 108) u116 116)⟩⟩,⟨⟨(R u26 Z460 26),(R u126 Z2380 126),Z3863,(R Z6594 u116 116)⟩,⟨Z1032,Z2740,(R (R Z4741 u14 14) u78 78),(R (R (R Z7358 u28 28) u77 77) u108 108)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z3118 u108 108) u116 116),(R (R Z5045 u14 14) u78 78),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u7 Z1984 7),Z3441,(R (R Z6062 u28 28) u70 70),(R u7 Z1984 7)⟩⟩,⟨⟨Z575,Z2454,(R (R u69 (R Z3976 u14 14) 69) u78 78),(R (R Z6684 u104 104) u116 116)⟩,⟨(R (R (R Z1126 u70 70) u85 85) u118 118),Z2840,(R (R Z4932 u14 14) u78 78),(R (R (R Z7646 u28 28) u85 85) u101 101)⟩,⟨Z1723,(R u126 Z3202 126),Z5288,Z1723⟩,⟨(R Z2105 u43 43),Z3575,(R Z6236 u77 77),(R Z2105 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2254,Z3710,(R Z6416 u83 83)⟩,⟨(R u7 Z720 7),(R u121 Z2544 121),(R u69 Z4396 69),(R (R Z6879 u108 108) u116 116)⟩,⟨Z1439,(R u121 Z2954 121),(R (R Z4995 u14 14) u78 78),Z1439⟩,⟨Z1829,(R u126 Z3302 126),Z5688,Z1829⟩⟩,⟨⟨(R u7 Z338 7),(R Z2342 u101 101),Z3806,(R Z6526 u116 116)⟩,⟨(R u26 Z882 26),(R (R Z2663 u83 83) u116 116),(R u69 Z4584 69),(R (R Z7135 u28 28) u116 116)⟩,⟨Z1553,(R u57 (R u27 Z3033 27) 57),(R (R Z5019 u14 14) u78 78),Z1553⟩,⟨(R Z1893 u5 5),Z3375,Z5970,(R Z1893 u5 5)⟩⟩,⟨⟨(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90),(R u126 Z2391 126),Z3873,(R Z6622 u116 116)⟩,⟨Z1076,(R (R Z2766 u101 101) u118 118),(R (R Z4747 u14 14) u78 78),(R (R Z7489 u83 83) u85 85)⟩,⟨Z1637,(R u62 (R u57 Z3125 57) 62),(R (R Z5050 u14 14) u78 78),Z1637⟩,⟨(R u7 Z1992 7),Z3471,(R (R Z6096 u70 70) u116 116),(R u7 Z1992 7)⟩⟩,⟨⟨Z583,Z2472,(R (R u69 (R Z4076 u14 14) 69) u78 78),(R Z6700 u108 108)⟩,⟨(R u7 Z1143 7),(R u120 Z2856 120),(R (R Z4971 u14 14) u78 78),(R (R Z7739 u28 28) u116 116)⟩,⟨Z1755,(R u126 Z3209 126),Z5302,Z1755⟩,⟨Z2140,Z3591,(R (R Z6272 u77 77) u101 101),Z2140⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2261,Z3735,(R (R Z6436 u83 83) u108 108)⟩,⟨(R Z780 u14 14),(R Z2581 u58 58),(R u69 Z4428 69),(R (R (R Z6919 u70 70) u77 77) u83 83)⟩,⟨(R (R Z1446 u84 84) u90 90),(R u121 Z2959 121),(R (R Z5001 u14 14) u78 78),(R (R Z1446 u84 84) u90 90)⟩,⟨Z1833,(R u126 Z3306 126),Z5734,Z1833⟩⟩,⟨⟨(R u7 Z343 7),Z2348,Z3833,(R Z6560 u28 28)⟩,⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R u20 Z2681 20),(R u69 Z4676 69),(R (R Z7297 u28 28) u77 77)⟩,⟨(R u27 Z1566 27),(R u121 Z3055 121),(R (R Z5031 u14 14) u78 78),(R u27 Z1566 27)⟩,⟨Z1934,Z3385,Z5996,Z1934⟩⟩,⟨⟨Z546,(R Z2423 u43 43),Z3877,Z6652⟩,⟨Z1082,(R u62 Z2780 62),Z4883,(R (R Z7510 u85 85) u116 116)⟩,⟨Z1646,(R u126 (R u121 Z3151 121) 126),Z5241,Z1646⟩,⟨Z2048,Z3525,(R Z6184 u83 83),Z2048⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z2501 u104 104) u108 108),(R (R u69 (R Z4096 u14 14) 69) u78 78),(R Z6746 u116 116)⟩,⟨(R u7 Z1149 7),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z4977 u14 14) u78 78),(R (R (R Z7764 u28 28) u108 108) u116 116)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z3233 u64 64),Z5565,(R (R Z1787 u3 3) u43 43)⟩,⟨(R Z2157 u58 58),Z3616,(R Z6300 u83 83),(R Z2157 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z2300,Z3760,(R Z6460 u85 85)⟩,⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R (R Z2608 u116 116) u118 118),(R u69 Z4488 69),(R Z6950 u70 70)⟩,⟨(R (R Z1470 u25 25) u30 30),(R u126 (R u121 Z2992 121) 126),(R (R Z5006 u14 14) u78 78),(R (R Z1470 u25 25) u30 30)⟩,⟨Z1837,Z3333,Z5826,Z1837⟩⟩,⟨⟨(R u1 Z398 1),(R u62 Z2360 62),Z3859,(R Z6580 u101 101)⟩,⟨(R u20 Z977 20),Z2722,(R u69 Z4708 69),(R Z7311 u77 77)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z3092 u58 58) u64 64),(R (R Z5038 u14 14) u78 78),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R (R (R (R Z1973 u70 70) u101 101) u104 104) u118 118),Z3417,(R Z6022 u116 116),(R (R (R (R Z1973 u70 70) u101 101) u104 104) u118 118)⟩⟩,⟨⟨Z555,Z2430,Z3881,(R (R Z6668 u101 101) u116 116)⟩,⟨Z1095,(R u62 Z2792 62),(R (R Z4927 u14 14) u78 78),(R Z7537 u116 116)⟩,⟨Z1656,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5262,Z1656⟩,⟨(R Z2055 u56 56),Z3568,(R Z6216 u104 104),(R Z2055 u56 56)⟩⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R (R Z2505 u104 104) u108 108),(R (R u69 (R Z4116 u14 14) 69) u78 78),(R Z6858 u104 104)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R u57 Z2940 57),(R (R Z4983 u14 14) u78 78),(R (R Z7808 u104 104) u108 108)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3259,Z5596,(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R Z2186 u108 108),Z3645,(R Z6328 u101 101),(R Z2186 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12234 ok12234)
