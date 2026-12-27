import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450951569432) (lf 90117) (lf 90117)) (node (lf 97318390292621) (lf 125356540198966) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1130507970812559392) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8191327228716233981974) (lf 3227907) (lf 3227907))) (node (node (lf 253963) (lf 8486511165991677591580) (lf 253963) (lf 253963)) (node (lf 101717107859607) (lf 136352327729216) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658223678075989245982) (lf 1130534361910591562) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 7969849215037097885734) (lf 3375413) (lf 3375413))) (node (node (lf 48930482233367) (lf 963864884029063212) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 101166881308680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 123158188531868) (lf 125351036928052) (lf 123158188531868) (lf 123158188531868)) (node (lf 1495239061920055308) (lf 16845832200) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023603) (lf 6493929535256949604372) (lf 2023603) (lf 2023603)) (lf 1116978477548142616))) (node (node (node (lf 1597587) (lf 819740897712701468) (lf 1597587) (lf 1597587)) (node (lf 1958065) (lf 9372026953419035902006) (lf 1958065) (lf 1958065)) (node (lf 9076798002144061472918) (lf 134702523793446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 1116987273641295912) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 14227816532) (lf 16644571321) (lf 16644571321)) (node (lf 123709890961569) (lf 972854491231649800) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227973) (lf 999895880608383024) (lf 3227973) (lf 3227973))) (node (node (lf 1278107) (lf 954857684640153644) (lf 1278107) (lf 1278107)) (node (lf 11953940561512599404548) (lf 1080980466318524500) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177957) (lf 118753162035208) (lf 16175177957) (lf 16175177957)) (lf 3375473)) (node (node (lf 29140078370853) (lf 15435874356) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214727) (lf 1130500272888872972) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 8191093040436098662420) (lf 8523800679) (lf 8523800679)) (lf 139646432870424))) (node (node (node (lf 11074183301) (lf 963856087936090140) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914660876304) (lf 112157300195386) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930391) (lf 1130525563669954602) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 7114014760) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 15435874394) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 720658405899026440) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 999907975236288582) (lf 3244369) (lf 3244369))) (node (node (lf 88521223348365) (lf 9371864818334892130348) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687883331) (lf 1117015860944044122) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503521126143666995278) (lf 666609716033650700) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3539321)) (node (node (lf 1368103) (lf 1035945568885194804) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 1130534358286712852) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 8191237155624174780436) (lf 2039929) (lf 2039929)) (lf 737304))) (node (node (node (lf 614411) (lf 9150503880653881835548) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 1117015860944044090) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 1130514569895690302) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 999889283538616356) (lf 3227943) (lf 3227943))) (node (node (lf 47832447000599) (lf 139646433181736) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 139653412798566) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 87966299193352) (lf 61029808365639) (lf 61029808365639)) (lf 3440987)) (node (node (lf 4228112407) (lf 954863182198259764) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 1080987063388291168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177905) (lf 7969732107153134878732) (lf 16175177905) (lf 16175177905)) (lf 100059450884103)) (node (node (lf 58827831861283) (lf 139646433312820) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311307530389) (lf 1130494776270176282) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438225983) (lf 7231871356900223533078) (lf 69826438225983) (lf 69826438225983)) (lf 1117009263874179096)))) (node (node (node (node (lf 548871) (lf 774704900767809564) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 139650191573046) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881943) (lf 1130522264463933472) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 7969732114849716273178) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 8855473069064303984668) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 8855473088855513284672) (lf 135802505322647) (lf 135802505322647)) (node (lf 17047486687) (lf 1130525566756962392) (lf 17047486687) (lf 17047486687)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031))) (node (node (lf 48929945329673) (lf 1035922479140732972) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 9372062994310682837068) (lf 14161584323) (lf 14161584323)) (node (lf 16712081637) (lf 12348686344) (lf 16712081637) (lf 16712081637)) (lf 3457383)) (node (node (lf 2886000675) (lf 136347495383092) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 138002265882632) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795)) (lf 7113867288))) (node (node (node (lf 872488965) (lf 954848888547082268) (lf 872488965) (lf 872488965)) (node (lf 1564839) (lf 14227767354) (lf 1564839) (lf 1564839)) (node (lf 66526426882133) (lf 1130514568285077542) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 7969759139746015428640) (lf 3293453) (lf 3293453))) (node (node (lf 3422773267) (lf 123151745187880) (lf 3422773267) (lf 3422773267)) (node (lf 34638576050203) (lf 14227947604) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958062240) (lf 720657306387382280) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227975) (lf 107764488208452) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 1026915279751823404) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 1035945568885227606) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 5534689831825006821388) (lf 15906676909) (lf 15906676909)) (lf 3482023)) (node (node (lf 55528894275589) (lf 17046683700) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 1130485979774369812) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 8191102047635353419796) (lf 7986798647) (lf 7986798647)) (lf 116553870163992))) (node (node (node (lf 73735) (lf 8412580074508629049372) (lf 73735) (lf 73735)) (node (lf 12953460909) (lf 1035944469373550650) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454570708) (lf 1130512369932877872) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 7305703376888051138596) (lf 3244315) (lf 3244315))) (node (node (lf 46732801187861) (lf 13690830888) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 17046683738) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542276) (lf 101165136265224) (lf 195719848542276) (lf 195719848542276)) (lf 3424597)) (node (node (lf 720662262378037388) (lf 8412724198492798189612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 126450951569498) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735783) (lf 6051207673089068548108) (lf 140203907735783) (lf 140203907735783)) (lf 3359103)) (node (node (lf 10847144912192706764806) (lf 7114276916) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 25233924184) (lf 8191327227616722354196) (lf 25233924184) (lf 25233924184)) (lf 868376))) (node (node (node (lf 81000833945388945089052676) (lf 8486457122796149047324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65425170161703) (lf 1080990361923141690) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7969759143044550311974) (lf 3408169) (lf 3408169))) (node (node (lf 84023517546408279848181766) (lf 1080990361923141672) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691389105) (lf 136355548954736) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911075) (lf 101166075904008) (lf 16040911075) (lf 16040911075)) (lf 3318163)) (node (node (lf 35736342732825) (lf 1026920777309929524) (lf 35736342732825) (lf 35736342732825)) (node (lf 13691871426) (lf 9371981942711529554020) (lf 13691871426) (lf 13691871426)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899)) (lf 139646433181703)) (node (node (lf 10994736881380117200906) (lf 954863182198292534) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311307415701) (lf 1130507970409906202) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884026638398) (lf 8781397859094644441110) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1035945568885194776)))) (node (node (node (node (lf 286739) (lf 85769020833820) (lf 286739) (lf 286739)) (node (lf 792728653582860428) (lf 100062672404534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976631495) (lf 1130496975964553252) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 972878684917268506) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 9372026939125384740892) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 116561923440716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 693631310173929480) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 972878685991010346) (lf 3522871) (lf 3522871))) (node (node (lf 50031738724379) (lf 819749694074175532) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 8412724220483030745172) (lf 15235342531) (lf 15235342531)) (node (lf 16644964582) (lf 972881979022753800) (lf 16644964582) (lf 16644964582)) (lf 3441003)) (node (node (lf 15235063971) (lf 105560230330420) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 138004682096648) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 6125039689778361270292) (lf 2040053) (lf 2040053)) (lf 954857684640038936))) (node (node (node (lf 1409392645) (lf 1035913683047710748) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 15301640250) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 1130534359494672422) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 972878685319921696) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 483373) (lf 14362034262) (lf 483373) (lf 483373)) (node (lf 7181475939) (lf 101165002031112) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 118759604551760) (lf 3162443) (lf 3162443))) (node (node (lf 18143888187405) (lf 105564659515436) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 8855464093750886432854) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929895) (lf 6124985642184786214924) (lf 62129856929895) (lf 62129856929895)) (lf 3506547)) (node (node (lf 125905692565667) (lf 1008922871206674484) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502292496) (lf 1130494775867523092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130775) (lf 101165002522644) (lf 16712130775) (lf 16712130775)) (lf 139646432919576))) (node (node (node (lf 22541666230281) (lf 10469720092) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 1144031961552699450) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 1130525564072607792) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178785) (lf 101166076264484) (lf 3178785) (lf 3178785))) (node (node (lf 85771907383428) (lf 15435874344) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732696719620923932702) (lf 131956428636256) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15369789637) (lf 972862187813158920) (lf 15369789637) (lf 15369789637)) (lf 3424599)) (node (node (lf 990879889489035404) (lf 8855473077860397006892) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 126458200121538) (lf 139646433312858) (lf 126458200121538) (lf 126458200121538)) (node (lf 139654084813030) (lf 7231799293808627335180) (lf 139654084813030) (lf 139654084813030)) (lf 3473791)) (node (node (lf 126456052375714) (lf 1026943867054456884) (lf 126456052375714) (lf 126456052375714)) (node (lf 963886882651390098) (lf 1130512368188047382) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1121531563521802424) (lf 7010483406417541988374) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026932871938015256))) (node (node (node (lf 112711552835717) (lf 8265105201110486532124) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512780695877238806) (lf 1144046255204073530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001951) (lf 1130534361507938372) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331))) (node (node (lf 14362534034) (lf 139646433312808) (lf 14362534034) (lf 14362534034)) (node (lf 869299194036617376) (lf 8855392030659290234956) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911047) (lf 1071946878649925640) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 87045020344130017658339344) (lf 1144014369366392884) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663170) (lf 137998641561608) (lf 1663170) (lf 1663170)) (node (lf 1666396739890462770) (lf 101164465651724) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85765396856856)) (node (node (lf 26941055131685) (lf 100062672142390) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 137999044706330) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678910) (lf 8191147084731138834454) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 139646433181720)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 9371981917422762115126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571270) (lf 1130525563267301412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 6125057710773940551712) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 94564040146984) (lf 5436088337) (lf 5436088337)) (node (lf 12886417590) (lf 13691076684) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457315872) (lf 792710503452475400) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3350935) (lf 7969876242132420296752) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 9371765739143089799212) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 8486529211176512684116) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 999906875724562440) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3260783)) (node (node (lf 15235113123) (lf 14362001460) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 1130488178260787212) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 6493992585651732906004) (lf 8523817079) (lf 8523817079)) (lf 125351036878872))) (node (node (node (lf 4630814725) (lf 7822239228152575868956) (lf 4630814725) (lf 4630814725)) (node (lf 62125695672337) (lf 16643981370) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 1130512369530224682) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227925) (lf 8191264183819008819232) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 6040272936) (lf 14161207443) (lf 14161207443)) (node (lf 532509) (lf 136353804124246) (lf 532509) (lf 532509)) (node (lf 15504023779) (lf 81369229328392) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 972885277557784644) (lf 3375437) (lf 3375437))) (node (node (lf 88521223397517) (lf 11543593004) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276495052932) (lf 1026943867054456922) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324327) (lf 7010429357724455305228) (lf 69826438324327) (lf 69826438324327)) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 1117009263874179124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 1130512368053829652) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 7969849205141493235732) (lf 17114783927) (lf 17114783927)) (lf 1144019866924613656))) (node (node (node (lf 9740061028098951421958) (lf 131951865233436) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12282388643) (lf 131948912263226) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 138003608961118) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 7969876235535350530084) (lf 3195173) (lf 3195173))) (node (node (lf 954848892909928580) (lf 1117004865827602472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117047) (lf 15301689444) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369543845) (lf 101165807435784) (lf 15369543845) (lf 15369543845)) (lf 3277145)) (node (node (lf 6375612447) (lf 9372026947921477763116) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 9371972933313251541088) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713584) (lf 6125012663782550487052) (lf 202317723713584) (lf 202317723713584)) (lf 94560953106439)) (node (node (lf 26940786647049) (lf 1144039658134208564) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522516036) (lf 1130525562327777302) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 6493992586751244533782) (lf 2007261) (lf 2007261)) (lf 1026937269984591896))) (node (node (node (lf 112161729912964) (lf 85769021243420) (lf 112161729912964) (lf 112161729912964)) (node (lf 101717107957911) (lf 123158187999296) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451359) (lf 1130534361642156102) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 101166210482214) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768341) (lf 864785690750517292) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115221553312) (lf 112157300310092) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143526599) (lf 1071947978161569800) (lf 131407143526599) (lf 131407143526599)) (lf 3391845)) (node (node (lf 123708011454621) (lf 116553870164020) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 137999715434504) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 8781623033578455236620) (lf 2007251) (lf 2007251)) (lf 963856087935844376)) (node (node (lf 3288703013) (lf 112162400469046) (lf 3288703013) (lf 3288703013)) (node (lf 52232775721031) (lf 1130493677161185312) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371)) (lf 1144037459110920216))))) (node (node (node (node (node (lf 155653) (lf 1080990361923141656) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 126456051843126) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1130512368859136032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 8781650060673777647638) (lf 3252619) (lf 3252619))) (node (node (lf 253959) (lf 9150593952646429409308) (lf 253959) (lf 253959)) (node (lf 135802102669479) (lf 9371900858127027437632) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862871) (lf 138003205521488) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391797) (lf 8191237165519779430438) (lf 3391797) (lf 3391797))) (node (node (lf 48929945346057) (lf 94564040212524) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644359235) (lf 8486529206778466173004) (lf 6644359235) (lf 6644359235)) (node (lf 16175128805) (lf 891809487940616200) (lf 16175128805) (lf 16175128805)) (lf 3359079)) (node (node (lf 1335331) (lf 126450682773556) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 138001460477960) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 828744804740546580) (lf 2056419) (lf 2056419)) (lf 94560953106456))) (node (node (node (lf 1597603) (lf 85765799706652) (lf 1597603) (lf 1597603)) (node (lf 1400999) (lf 12885426234) (lf 1400999) (lf 1400999)) (node (lf 9076798001593970114710) (lf 138001058676774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 3422724115) (lf 1144008871808172072) (lf 3422724115) (lf 3422724115)) (node (lf 4228341803) (lf 123159530176596) (lf 4228341803) (lf 4228341803)) (node (lf 123709958095064) (lf 999876089398525960) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342661) (lf 8191327243009885143088) (lf 3342661) (lf 3342661))) (node (node (lf 10470252690) (lf 963864884029112364) (lf 10470252690) (lf 10470252690)) (node (lf 11953940565911115702276) (lf 1144030862041235540) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16175177933) (lf 122052099571720) (lf 16175177933) (lf 16175177933)) (lf 3408241)) (node (node (lf 55528357437477) (lf 868404) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989323) (lf 1130507969470382092) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 6494001592850987663380) (lf 8523800663) (lf 8523800663)) (lf 12214255640))) (node (node (node (lf 13221666949) (lf 1008892084880883740) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333661712) (lf 1144026463994478650) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 136904298930389) (lf 1130534359763107882) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 7969741127546529169444) (lf 3293463) (lf 3293463))) (node (node (lf 29139004497941) (lf 131948912001064) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356244535) (lf 868442) (lf 35738356244535) (lf 35738356244535)) (node (lf 1035953273856082082) (lf 738672804676943880) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 999910174259544138) (lf 3342673) (lf 3342673))) (node (node (lf 121506840682645) (lf 8412670155297269645356) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 1144037459110920282) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13503584177088541573198) (lf 7969660049559096819724) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3187075)) (node (node (lf 56628540153895) (lf 1144031961552699444) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 1130488178931875862) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 8191246162823429537812) (lf 206716307161176) (lf 206716307161176)) (lf 15033171992))) (node (node (node (lf 1155085) (lf 7896161312436369653788) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1144037459110920250) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 138001460625470) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 8191327236412815376420) (lf 3260711) (lf 3260711))) (node (node (lf 84022336846697872777953286) (lf 1026943867054456872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592305) (lf 16107044970) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 972865486348091400) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 6375596055) (lf 963870381587218484) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 1117015860944126048) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507124990128) (lf 8191093036038052151308) (lf 132507124990128) (lf 132507124990128)) (lf 100059450884107)) (node (node (lf 10994520700901422022666) (lf 1144046255204073524) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 117112149942421) (lf 1130496975293464602) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 7305658333195195957270) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144030862041055256)))) (node (node (node (node (lf 155659) (lf 85765396955164) (lf 155659) (lf 155659)) (node (lf 130304007577765) (lf 7822338321638029361206) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804250415303) (lf 1130525562998865952) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 9371981903129110954012) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1080969471202246720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139653010940118) (lf 1130534362850115672) (lf 139653010940118) (lf 139653010940118)) (node (lf 3408183) (lf 8781623047872106397734) (lf 3408183) (lf 3408183))) (node (node (lf 48930482233353) (lf 94565113954348) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 8486466160781729382484) (lf 15235326147) (lf 15235326147)) (node (lf 136355549855972) (lf 118759604551688) (lf 136355549855972) (lf 136355549855972)) (lf 3539303)) (node (node (lf 11208532131) (lf 12885426228) (lf 11208532131) (lf 11208532131)) (node (lf 130305886822541) (lf 16844980232) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 6051225691885624573972) (lf 1859763) (lf 1859763)) (lf 139646432772120))) (node (node (node (lf 1409359877) (lf 963856087936040988) (lf 1409359877) (lf 1409359877)) (node (lf 1958055) (lf 14362001466) (lf 1958055) (lf 1958055)) (node (lf 48934106603545) (lf 137999850012710) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326221) (lf 882806692772347936) (lf 3326221) (lf 3326221))) (node (node (lf 5570256915) (lf 7113965608) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709823844512) (lf 738671705165299720) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260743) (lf 972885284000301124) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 1035922479140782124) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 8412724221582542372950) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301)) (lf 3359091)) (node (node (lf 88253503491431971867082756) (lf 1080976068271767604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 1130488178797658132) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7969759133148945661972) (lf 7986667575) (lf 7986667575)) (lf 6040272920))) (node (node (node (lf 188423) (lf 9150449837458353291292) (lf 188423) (lf 188423)) (node (lf 16174686381) (lf 116555346772026) (lf 16174686381) (lf 16174686381)) (node (lf 136354006221012) (lf 1130514568956166192) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083))) (node (node (lf 83417800140907063963435012) (lf 14227767336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705591) (lf 125359358771296) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542244) (lf 855766396733407240) (lf 195719848542244) (lf 195719848542244)) (lf 3490133)) (node (node (lf 990879889489084564) (lf 9150593961442522431532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023044291) (lf 1080990361923141722) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194343) (lf 6124994649384040972300) (lf 16175194343) (lf 16175194343)) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 131948912263220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295916691) (lf 1130496975025029142) (lf 14295916691) (lf 14295916691)) (node (lf 16712130777) (lf 7010456384819777716246) (lf 16712130777) (lf 16712130777)) (lf 16107044888))) (node (node (node (lf 81000834017446539126980612) (lf 954848890023739420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437260579116744491030) (lf 1144040757645852730) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034775) (lf 1130512371275055172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522857) (lf 828759099599880230) (lf 3522857) (lf 3522857))) (node (node (lf 84023517546408279781031942) (lf 1144040757645852712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389089) (lf 139654083887216) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007367) (lf 891802890870751240) (lf 15504007367) (lf 15504007367)) (lf 3342687)) (node (node (lf 53328528777241) (lf 1035927976698888244) (lf 53328528777241) (lf 53328528777241)) (node (lf 13691871426) (lf 1080990361923174502) (lf 13691871426) (lf 13691871426)) (node (lf 811091) (lf 7969759128750899150860) (lf 811091) (lf 811091)) (lf 1144040757645852683)) (node (node (lf 11611234467) (lf 100061598400566) (lf 11611234467) (lf 11611234467)) (node (lf 121510330671253) (lf 1130511268944838682) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310257855) (lf 6494019608349008805910) (lf 140204310257855) (lf 140204310257855)) (lf 1144031961552699416)))) (node (node (node (node (lf 548883) (lf 774704901304713244) (lf 548883) (lf 548883)) (node (lf 1062946280693907620) (lf 1144014369366687798) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118211661586583) (lf 138001058660388) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 7969849208440028119066) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 94561490010152) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 13690945612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 720652908340805640) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211583) (lf 909828291610361904) (lf 3211583) (lf 3211583))) (node (node (lf 50031738740763) (lf 100067101294636) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 8855446078252865290324) (lf 14161633475) (lf 14161633475)) (node (lf 16644964580) (lf 909834881834975240) (lf 16644964580) (lf 16644964580)) (lf 3457387)) (node (node (lf 12013854883) (lf 1116998268757737524) (lf 12013854883) (lf 12013854883)) (node (lf 1062970472097464460) (lf 1103463281961631756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007269) (lf 828750302298767380) (lf 2007269) (lf 2007269)) (lf 1026915279751708696))) (node (node (node (lf 2483134469) (lf 85769020932124) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 15435874362) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 1130500274902138922) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 7969849211738563002400) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 475176) (lf 14161191059) (lf 14161191059)) (node (lf 483357) (lf 123159664394326) (lf 483357) (lf 483357)) (node (lf 7181492323) (lf 855765297221763080) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 130854232637520) (lf 3195211) (lf 3195211))) (node (node (lf 2214830101) (lf 112161729380396) (lf 2214830101) (lf 2214830101)) (node (lf 1026937276964839618) (lf 9371972927815693402198) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574827) (lf 6272559594774731063308) (lf 69826572574827) (lf 69826572574827)) (lf 3252619)) (node (node (lf 125905692565637) (lf 1026937269984591924) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396716465226540220432) (lf 1130496974890811412) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130743) (lf 972878684514615316) (lf 16712130743) (lf 16712130743)) (lf 12885426200))) (node (node (node (lf 79790579942186610048679940) (lf 123155772080156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691421747) (lf 123151745499194) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1130534360165761072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 972878685588357156) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 868392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719620923899934) (lf 136354475212896) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15369789605) (lf 738678302235164680) (lf 15369789605) (lf 15369789605)) (lf 3490135)) (node (node (lf 2214846491) (lf 9371981911925203976236) (lf 2214846491) (lf 2214846491)) (node (lf 15436792007) (lf 1144046255204073562) (lf 15436792007) (lf 15436792007)) (node (lf 1974385) (lf 7453160222693544607756) (lf 1974385) (lf 1974385)) (lf 3506559)) (node (node (lf 26940786663461) (lf 1117015860944044084) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 1130514567211335702) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 7969714098252183502870) (lf 2089211) (lf 2089211)) (lf 1035940071326973976))) (node (node (node (lf 112711552966797) (lf 8486466129995403804700) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503480342) (lf 112163071557696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701855) (lf 1130514570432561222) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260715) (lf 882806693175001126) (lf 3260715) (lf 3260715))) (node (node (lf 117659959222418) (lf 1144046255204073512) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115624272048) (lf 8412679180088710447180) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911015) (lf 101166210138120) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 87046200935750735069642768) (lf 105557411708980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 137998775795720) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 972878683977744396) (lf 2023669) (lf 2023669)) (lf 819740897712504856)) (node (node (lf 3288703019) (lf 1080963973643714614) (lf 3288703019) (lf 3288703019)) (node (lf 9003002017000365523092) (lf 1130522264061280282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443547838) (lf 972878684648833046) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 1026943867054456856)))) (node (node (node (node (lf 1335429) (lf 7822194192156302082076) (lf 1335429) (lf 1335429)) (node (lf 1450155) (lf 1080963973644107830) (lf 1450155) (lf 1450155)) (node (lf 8191327264458147414166) (lf 1130534359360454692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 6493992592248802672672) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 1008900880973791272) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 136353133035596) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401054597152) (lf 882782497342062600) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 8191237171017337569328) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 864785690750566444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1035944469642133588) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 972886377069330440) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 737332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1130493675819008012) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 7231862348601457147924) (lf 8121147495) (lf 8121147495)) (lf 126450682724376))) (node (node (node (lf 10000375941) (lf 864776894657544220) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446953) (lf 17046683706) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691792317210438565912) (lf 1130514568553513002) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162391) (lf 972865486348484640) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 123151745237032) (lf 12013756563) (lf 12013756563)) (node (lf 434221) (lf 139652339056726) (lf 434221) (lf 434221)) (node (lf 15369789635) (lf 972858889278226440) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 8781623064364780814404) (lf 3391821) (lf 3391821))) (node (node (lf 121506840682651) (lf 131952938975276) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172895966150788) (lf 1035951066443415642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833871) (lf 7231790286609372577804) (lf 61030076833871) (lf 61030076833871)) (lf 3449251)) (node (node (lf 125355399856260) (lf 1144030862041055284) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 1130514567077117972) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7453367392674450538516) (lf 16577781975) (lf 16577781975)) (lf 13690830872))) (node (node (node (lf 106507) (lf 136349911810076) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 139646433181754) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 138004682702958) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 8191237164420267802660) (lf 3227941) (lf 3227941))) (node (node (lf 116558702747780) (lf 126450683035688) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114341567) (lf 136354743648356) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 855771894291628040) (lf 130307497435301) (lf 130307497435301)) (lf 3342681)) (node (node (lf 2080595991) (lf 100059450884148) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 1035951066711900256) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723467824) (lf 6051252709085342334988) (lf 202317723467824) (lf 202317723467824)) (lf 94560953106443)) (node (node (lf 1333091880732491784) (lf 1080990361923141684) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1531272257522515988) (lf 1130534358420930582) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 7969732112650693017622) (lf 1941725) (lf 1941725)) (lf 1035944469373550616))) (node (node (node (lf 112161730035853) (lf 1116978477548650524) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015777091751) (lf 125357211287616) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 138002265931850) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 972878685722574886) (lf 3211569) (lf 3211569))) (node (node (lf 13745439023113) (lf 11543150636) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1080976068271882316) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 792726996127137800) (lf 127008828350631) (lf 127008828350631)) (lf 3424613)) (node (node (lf 12886220956) (lf 117653516009524) (lf 12886220956) (lf 12886220956)) (node (lf 44535388872717) (lf 137999849668616) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 5903633724897170210836) (lf 2056439) (lf 2056439)) (lf 1026906483658555416)) (node (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 1130494776672829472) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 882787995705966614) (lf 3187075) (lf 3187075)) (lf 1035953265466703896))))) (node (node (node (node (node (lf 286725) (lf 1144040757645852696) (lf 286725) (lf 286725)) (node (lf 130303739125925) (lf 12214681654) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441748119) (lf 1130514567882424352) (lf 119311441748119) (lf 119311441748119)) (node (lf 3285391) (lf 6051252716781923729434) (lf 3285391) (lf 3285391))) (node (node (lf 647199) (lf 9371954881531346681884) (lf 647199) (lf 647199)) (node (lf 135802102669463) (lf 1144019866924826688) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034212566) (lf 138003608223824) (lf 15034212566) (lf 15034212566)) (node (lf 3473717) (lf 972868784883367974) (lf 3473717) (lf 3473717))) (node (node (lf 18143619751945) (lf 1008900880973856812) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 1117004865827848268) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 972874282441244680) (lf 16711999717) (lf 16711999717)) (lf 3408231)) (node (node (lf 2617548835) (lf 7114014772) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 138001863180296) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 7010438369321756573716) (lf 2056403) (lf 2056403)) (lf 3489988632))) (node (node (node (lf 106663500726404) (lf 864776894657495068) (lf 106663500726404) (lf 106663500726404)) (node (lf 1564843) (lf 954868679756480570) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 1130507971215212582) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 7969741125347505913888) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 3892740136) (lf 5570207763) (lf 5570207763)) (node (lf 4228341787) (lf 125358553464916) (lf 4228341787) (lf 4228341787)) (node (lf 1013431976714764448) (lf 675621309442588680) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162439) (lf 8781623053369664536624) (lf 3162439) (lf 3162439))) (node (node (lf 1269906) (lf 94564040261676) (lf 1269906) (lf 1269906)) (node (lf 117111747289283) (lf 9372026969911710318676) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177901) (lf 999917870841004040) (lf 16175177901) (lf 16175177901)) (lf 3441009)) (node (node (lf 55528894308389) (lf 16107044916) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731147) (lf 137998105182220) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 828753600833699860) (lf 8523800631) (lf 8523800631)) (lf 954863182198259736))) (node (node (node (lf 13221798021) (lf 1026906483658801180) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333628944) (lf 963886874261880890) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1117015867454570708) (lf 138001058758704) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326231) (lf 7969759141945038684196) (lf 3326231) (lf 3326231))) (node (node (lf 46731190542357) (lf 136347495383080) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244511) (lf 16107044954) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 747680004065902600) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8191327257303536304202) (lf 3375445) (lf 3375445))) (node (node (lf 121506840682637) (lf 1035922479141044268) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 1080989262411497562) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503584177088541540430) (lf 8191020978444014092300) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3219847)) (node (node (lf 10846928731713944436742) (lf 123151745499188) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5839151123) (lf 1130491477466808342) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 909808493958610964) (lf 25233924214) (lf 25233924214)) (lf 15301640216))) (node (node (node (lf 42334217805837) (lf 954848888949997596) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 1144039658134208570) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 1130522266477199422) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 8781623046772594769956) (lf 3309863) (lf 3309863))) (node (node (lf 84023517438318590189256710) (lf 1144039658134208552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592289) (lf 16643981418) (lf 4362592289) (lf 4362592289)) (node (lf 13208400242012121219142) (lf 765702099425329160) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490139)) (node (node (lf 6375858207) (lf 100061598367796) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 1144037459111002208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947)) (lf 126450682773515)) (node (node (lf 10994736873683535806474) (lf 12214288438) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510599237829) (lf 1130500273828397082) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884563640382) (lf 747680006884605974) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 117653784674328)))) (node (node (node (node (lf 286731) (lf 10469310492) (lf 286731) (lf 286731)) (node (lf 130304007577741) (lf 8412634131997808754742) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441649815) (lf 1130534359092019232) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 7969759136447480545306) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 1116978477548781596) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 1144019866924957760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17047478486) (lf 1130534363252768862) (lf 17047478486) (lf 17047478486)) (node (lf 3424567) (lf 828759099868315690) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 1080958476085526572) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 9150548947436481200212) (lf 13624729795) (lf 13624729795)) (node (lf 16108011748) (lf 122058139484168) (lf 16108011748) (lf 16108011748)) (lf 3359083)) (node (node (lf 11476967587) (lf 954868679756480564) (lf 11476967587) (lf 11476967587)) (node (lf 1062970472097464516) (lf 138003205521416) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1728691) (lf 6125012668180596998164) (lf 1728691) (lf 1728691)) (lf 94561490010136))) (node (node (node (lf 2483101701) (lf 1008892084880834588) (lf 2483101701) (lf 2483101701)) (node (lf 1958079) (lf 737338) (lf 1958079) (lf 1958079)) (node (lf 66526963769431) (lf 1130522264866586662) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 909828290536620064) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 131948911951912) (lf 10134659219) (lf 10134659219)) (node (lf 532539) (lf 136353669906516) (lf 532539) (lf 532539)) (node (lf 1859683) (lf 747678904554258440) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 111063023091786) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 94565114003500) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 8486511197877514797142) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080994217999302828) (lf 5903624713299868942348) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3391859)) (node (node (lf 88255274378863047984037892) (lf 1117004865827602484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192783) (lf 1130491477332590612) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114800375) (lf 7969786154746709934100) (lf 17114800375) (lf 17114800375)) (lf 126450682773528))) (node (node (node (lf 319495) (lf 112160655638556) (lf 319495) (lf 319495)) (node (lf 16174817457) (lf 1080980466318344250) (lf 16174817457) (lf 16174817457)) (node (lf 136354476007638) (lf 138000521101360) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293467) (lf 855785095276511268) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 737320) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705567) (lf 126458870415456) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603336999258325028) (lf 972859988789870600) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359063)) (node (node (lf 990879889489084556) (lf 9371972904725949218860) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14362927298) (lf 1144040757645852762) (lf 14362927298) (lf 14362927298)) (node (lf 17114734831) (lf 6272568601973985820684) (lf 17114734831) (lf 17114734831)) (lf 3408255)) (node (node (lf 127005875298467) (lf 136347495645236) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 1130500273559961622) (lf 14430134467) (lf 14430134467)) (node (lf 16712130745) (lf 8191048005539336503318) (lf 16712130745) (lf 16712130745)) (lf 16643981336))) (node (node (node (lf 95118293049477) (lf 9150539909450900865052) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578662) (lf 131948912394298) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 138001863278660) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7305703377987562766374) (lf 3162411) (lf 3162411))) (node (node (lf 118209782145171) (lf 131948912394280) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007335) (lf 90165322481672) (lf 15504007335) (lf 15504007335)) (lf 3375457)) (node (node (lf 53330676293661) (lf 100062672109620) (lf 53330676293661) (lf 53330676293661)) (node (lf 1671371) (lf 9372026979807314968678) (lf 1671371) (lf 1671371)) (node (lf 811059) (lf 7969786150348663422988) (lf 811059) (lf 811059)) (lf 85764591550488)) (node (node (lf 11544125602) (lf 1008906378532044854) (lf 11544125602) (lf 11544125602)) (node (lf 9003002018649834406084) (lf 1130512368456482842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773386943) (lf 7305703369191469744150) (lf 140203773386943) (lf 140203773386943)) (lf 123151745499160)))) (node (node (node (node (lf 548899) (lf 774704901707366428) (lf 548899) (lf 548899)) (node (lf 1062946280693907596) (lf 8855464076158700388406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976533143) (lf 1130507971080994852) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 8191210137324945391642) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 94561892663336) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 738667307118723080) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 101166881570864) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 7822239236948668891180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 107757508788232) (lf 61030076604459) (lf 61030076604459)) (lf 3162479)) (node (node (lf 15235080355) (lf 13690830900) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 1130484879725854732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 7969714097152671875092) (lf 2007253) (lf 2007253)) (lf 100059182432280))) (node (node (node (lf 4630618117) (lf 1116978477548339228) (lf 4630618117) (lf 4630618117)) (node (lf 26941055115281) (lf 868410) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287332377) (lf 138001058709546) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 7969876233336327274528) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 112155286781992) (lf 10403111059) (lf 10403111059)) (node (lf 532533) (lf 125358687682646) (lf 532533) (lf 532533)) (node (lf 6913024067) (lf 882786895388639240) (lf 6913024067) (lf 6913024067)) (node (lf 3244363) (lf 999917876880851032) (lf 3244363) (lf 3244363))) (node (node (lf 1946329101) (lf 116559775957036) (lf 1946329101) (lf 1946329101)) (node (lf 954875284410613892) (lf 1035945569153761366) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929871) (lf 6493920523659648335884) (lf 62129856929871) (lf 62129856929871)) (lf 3375481)) (node (node (lf 94569074278532) (lf 1035944469373550644) (lf 94569074278532) (lf 94569074278532)) (node (lf 101553901350691461298487312) (lf 1130500273425743892) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783975) (lf 999900282278887444) (lf 17114783975) (lf 17114783975)) (lf 963875879145439256))) (node (node (node (lf 9739988966106397196292) (lf 125354795368476) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959857203) (lf 126450683035706) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 138001461477438) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 999900283352629284) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747794) (lf 16643981352) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732696719070832541726) (lf 139653010145376) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15906676933) (lf 747685501624123400) (lf 15906676933) (lf 15906676933)) (lf 3178841)) (node (node (lf 2214846487) (lf 1080958476085968940) (lf 2214846487) (lf 2214846487)) (node (lf 126458200121538) (lf 8486529217773582450784) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856716849) (lf 675616915288408076) (lf 62129856716849) (lf 62129856716849)) (lf 2684551179)) (node (node (lf 22542605918217) (lf 1144037459110920244) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 137998776270870) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 6125057705276382412822) (lf 2056429) (lf 2056429)) (lf 1080976068271767576))) (node (node (node (lf 94568470126724) (lf 1008892084881145884) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015777091763) (lf 116561118134336) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909938767) (lf 138001997496390) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 14362787991) (lf 819749693805723692) (lf 14362787991) (lf 14362787991)) (node (lf 106115624272032) (lf 1026932871938129996) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577781959) (lf 891803990382395400) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 87046201075363972919820304) (lf 475188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921925) (lf 137999044263944) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 7969903243938975268876) (lf 2056437) (lf 2056437)) (lf 10469212184)) (node (node (lf 26941055131661) (lf 1144014369366425654) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 1130525562596212762) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555359906676926) (lf 7969849206241004863510) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1035951066443415576)))) (node (node (node (node (lf 1597573) (lf 774704903854850076) (lf 1597573) (lf 1597573)) (node (lf 1450151) (lf 1144014369366818870) (lf 1450151) (lf 1450151)) (node (lf 9076798002144061571222) (lf 1130496976098770982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 828752502127362080) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1035922479140667432) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 139651667968076) (lf 16644513974) (lf 16644513974)) (node (lf 123710025212065) (lf 909804095508938760) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178821) (lf 8191246178216592326704) (lf 3178821) (lf 3178821))) (node (node (lf 10470252690) (lf 11543199788) (lf 10470252690) (lf 10470252690)) (node (lf 46734412128261) (lf 8855473099850629562452) (lf 46734412128261) (lf 46734412128261)) (node (lf 1630361895557480490) (lf 111056043720712) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935)) (node (node (lf 1351717) (lf 15033172020) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1130494775330652172) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479)) (lf 7113965592))) (node (node (node (lf 11074117765) (lf 10469457948) (lf 11074117765) (lf 11074117765)) (node (lf 62125695639569) (lf 954875276826345530) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709622509781) (lf 138000118448170) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211543) (lf 8191327234213792120864) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 125351036928040) (lf 14161240211) (lf 14161240211)) (node (lf 434205) (lf 15033172058) (lf 434205) (lf 434205)) (node (lf 15369789603) (lf 999880487445102600) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 909835981749305414) (lf 3178833) (lf 3178833))) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839556) (lf 123152416637018) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438324303) (lf 7305577262904345001996) (lf 69826438324303) (lf 69826438324303)) (lf 3473785)) (node (node (lf 1026915284114751620) (lf 117653784674356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 137998642053140) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 882786896194338836) (lf 16577781943) (lf 16577781943)) (lf 14227767320))) (node (node (node (lf 221195) (lf 139648446742556) (lf 221195) (lf 221195)) (node (lf 100067571941522) (lf 1035951066443415610) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305045) (lf 1130511271360757822) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 8191246171619522560036) (lf 3162407) (lf 3162407))) (node (node (lf 30238650343447) (lf 7114276904) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 15435907174) (lf 17114325175) (lf 17114325175)) (node (lf 9003074083391570215076) (lf 882793492458504200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359067)) (node (node (lf 4228112411) (lf 12214255668) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 9150621011627589025888) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194349) (lf 6125039685380314759180) (lf 16175194349) (lf 16175194349)) (lf 126450682626059)) (node (node (lf 1400875) (lf 1144040757645852724) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 1130491477735243802) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 137455329968348) (lf 6494001593950499291158) (lf 137455329968348) (lf 137455329968348)) (lf 116555346771992))) (node (node (node (lf 918828892453707908) (lf 1144000075715526684) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091735) (lf 126456722931776) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424664121374) (lf 1130522267282505802) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 48929945346069) (lf 918828887084269612) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 1144026463994593356) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 101166478606344) (lf 135805726941383) (lf 135805726941383)) (lf 3457381)) (node (node (lf 15033704604) (lf 6040272948) (lf 15033704604) (lf 15033704604)) (node (lf 1495239061920104460) (lf 138000118136840) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 6051207677487115059220) (lf 2023651) (lf 2023651)) (lf 1035913683047514136)) (node (node (lf 3020201997) (lf 12214550582) (lf 3020201997) (lf 3020201997)) (node (lf 48934106488855) (lf 1130496975696117792) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 909809593470238742) (lf 3195139) (lf 3195139)) (lf 125351439925272))))) (node (node (node (node (node (lf 548869) (lf 136347495776280) (lf 548869) (lf 548869)) (node (lf 130303739125901) (lf 136351656640566) (lf 130303739125901) (lf 130303739125901)) (node (lf 122610110881991) (lf 137999447359520) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 6125039693076896153626) (lf 3318163) (lf 3318163))) (node (node (lf 9961593097067841011718) (lf 9150611967044938924060) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 139653010940118) (lf 138004682096720) (lf 139653010940118) (lf 139653010940118)) (node (lf 3506485) (lf 999890383050244134) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233365) (lf 1026915279751774252) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624713411) (lf 9150666036628746534988) (lf 13624713411) (lf 13624713411)) (node (lf 16712081639) (lf 111063023042568) (lf 16712081639) (lf 16712081639)) (lf 3424615)) (node (node (lf 2885984291) (lf 131948912001076) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871693) (lf 138001997414408) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 7969669061156398088212) (lf 2056371) (lf 2056371)) (lf 125351036780568))) (node (node (node (lf 1089541) (lf 10469408796) (lf 1089541) (lf 1089541)) (node (lf 1958059) (lf 13690830906) (lf 1958059) (lf 1958059)) (node (lf 53332287348821) (lf 1130512369261789222) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 8781397864592202580000) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 426024) (lf 1812127763) (lf 1812127763)) (node (lf 3959775259) (lf 126458065109076) (lf 3959775259) (lf 3959775259)) (node (lf 123709958095008) (lf 693635708220506120) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211591) (lf 972881985465417790) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 1008900880973905964) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 1026938369496268886) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 1071975465952673800) (lf 15906676941) (lf 15906676941)) (lf 3457393)) (node (node (lf 55528894341157) (lf 16643981364) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 1130534357749841932) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 7969741118750436147220) (lf 7986798679) (lf 7986798679)) (lf 475160))) (node (node (node (lf 882795696851353733) (lf 85769020981276) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 91882494649641645356941328) (lf 1008922871206674490) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 123159866687700) (lf 1130507971886301232) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163))) (node (node (lf 46732801155093) (lf 139646432919592) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956091) (lf 16643981402) (lf 69823350956091) (lf 69823350956091)) (node (lf 55531981545509) (lf 792716001010696200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391829) (lf 8781623067663315697738) (lf 3391829) (lf 3391829))) (node (node (lf 121506572181645) (lf 94565114265644) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511622) (lf 1144039658134208602) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13503584176538450182222) (lf 8781316788803793485836) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3416479)) (node (node (lf 10847144904496058220550) (lf 126450683035700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430150867) (lf 1130493676490096662) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161176) (lf 972858889278717972) (lf 206716307161176) (lf 206716307161176)) (lf 15435874328))) (node (node (node (lf 80999653353768227677749252) (lf 8412670146501176623132) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 126450951569466) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1130525565012131902) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 84023517546404981246148614) (lf 126450951569448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356162593) (lf 17046683754) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 792723697592205320) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 1318945) (lf 1008906378532012084) (lf 1318945) (lf 1318945)) (node (lf 13691871426) (lf 8855473108646722584676) (lf 13691871426) (lf 13691871426)) (node (lf 974931) (lf 8191102043237306908684) (lf 974931) (lf 974931)) (lf 1035945568885194763)) (node (node (lf 10994736881380184383498) (lf 918834384642457654) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 121510599237781) (lf 138001058578458) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563509310) (lf 7969741119849947774998) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1008923970718318616)))) (node (node (node (node (lf 548875) (lf 1026906483658653724) (lf 548875) (lf 548875)) (node (lf 130303739076749) (lf 8855392018564662329398) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415255) (lf 1130494776941264932) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 101165405175834) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 1144000075715657756) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 9372026958916594040896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 666609712007053320) (lf 1843297) (lf 1843297)) (node (lf 3473719) (lf 7969786166841337839658) (lf 3473719) (lf 3473719))) (node (node (lf 32437673631771) (lf 1144008871808237612) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 1080980466318393428) (lf 14161600707) (lf 14161600707)) (node (lf 16644882660) (lf 130854232637448) (lf 16644882660) (lf 16644882660)) (lf 3391851)) (node (node (lf 12013838499) (lf 1026926274868150324) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 138003608223752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056518695862450) (lf 6051252713483388846100) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 11543085080))) (node (node (node (lf 4630585349) (lf 1026906483658752028) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176731369638) (lf 15033172026) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53332287348761) (lf 1130525563401519142) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 101165807829024) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 139646432870440) (lf 10403094675) (lf 10403094675)) (node (lf 483381) (lf 139652204838996) (lf 483381) (lf 483381)) (node (lf 6913040483) (lf 792714901499052040) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 972888582535184458) (lf 3342663) (lf 3342663))) (node (node (lf 1946378261) (lf 1080958476085575724) (lf 1946378261) (lf 1946378261)) (node (lf 125907840311429) (lf 8486529212276024311894) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (lf 3424627)) (node (node (lf 88255274414894044026257412) (lf 1144026463994478644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 62128917192781) (lf 1130493676355878932) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 855785094202769428) (lf 16712130791) (lf 16712130791)) (lf 7114014744))) (node (node (node (lf 581639) (lf 116558702215196) (lf 581639) (lf 581639)) (node (lf 132504104607917) (lf 1144030862041055290) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007636) (lf 1130522265537675312) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326235) (lf 882806693040783396) (lf 3326235) (lf 3326235))) (node (node (lf 117108525670533) (lf 15301640232) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732417495893935570974) (lf 15033253984) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 195719848296484) (lf 720660604922314760) (lf 195719848296484) (lf 195719848296484)) (lf 3408215)) (node (node (lf 990878240020267148) (lf 1035922479409578028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15436669122) (lf 131948912394330) (lf 15436669122) (lf 15436669122)) (node (lf 17114718439) (lf 6493929530858903093260) (lf 17114718439) (lf 17114718439)) (lf 3441023)) (node (node (lf 15503646887) (lf 139646433181748) (lf 15503646887) (lf 15503646887)) (node (lf 14430134419) (lf 1130507970141470742) (lf 14430134419) (lf 14430134419)) (node (lf 16711884985) (lf 6051252714582900473878) (lf 16711884985) (lf 16711884985)) (lf 17046683672))) (node (node (node (lf 112710479093893) (lf 963856088204754972) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578646) (lf 139646433312826) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1130525565414785092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 7969786164642314584102) (lf 3195179) (lf 3195179))) (node (node (lf 12215050386) (lf 136347495776296) (lf 12215050386) (lf 12215050386)) (node (lf 106115288670369) (lf 8486457149184428113996) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577847527) (lf 972867685371379720) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 53330676293657) (lf 1080963973643681844) (lf 53330676293657) (lf 53330676293657)) (node (lf 13691871426) (lf 137998104625160) (lf 13691871426) (lf 13691871426)) (node (lf 679987) (lf 8191147079233580695564) (lf 679987) (lf 679987)) (lf 774704900767711256)) (node (node (lf 1417261) (lf 1035927976698921014) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1130514567479771162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443678942) (lf 7969786155846221561878) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 136347495645208)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084324429206577840156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 1035927976967716918) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068439) (lf 1130512369127571492) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 8781623041275036631066) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 11543085096) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 126457528238156) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457315920) (lf 765688905285599240) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309887) (lf 1071957878195994672) (lf 3309887) (lf 3309887))) (node (node (lf 85232590831888008332066826) (lf 8412535047308448284716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 9371954912317672259668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 972885277557686280) (lf 58830516477995) (lf 58830516477995)) (lf 3244399)) (node (node (lf 12013887651) (lf 14227767348) (lf 12013887651) (lf 12013887651)) (node (lf 1062970472097415308) (lf 1130485979237498892) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543)) (lf 426008))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 62125695672361) (lf 16107044922) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865689) (lf 1130507971483648042) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 7969903254934091546656) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 116553870164008) (lf 12013723795) (lf 12013723795)) (node (lf 532525) (lf 14362165334) (lf 532525) (lf 532525)) (node (lf 6913024035) (lf 909808493555515400) (lf 6913024035) (lf 6913024035)) (node (lf 3342667) (lf 1071975470918910040) (lf 3342667) (lf 3342667))) (node (node (lf 88521223397525) (lf 126455380754476) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878448541828) (lf 9371981935014948159574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574823) (lf 828743704692031500) (lf 69826572574823) (lf 69826572574823)) (lf 3408249)) (node (node (lf 125355869642914) (lf 116555346772020) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396716473473078771728) (lf 1130507970007253012) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114783959) (lf 1071957876316946452) (lf 17114783959) (lf 17114783959)) (lf 1116998268757737496))) (node (node (node (lf 9740061023700435124228) (lf 126454307012636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 7114276922) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 134704671424600) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293473) (lf 7969849213937586257956) (lf 3293473) (lf 3293473))) (node (node (lf 116558232961156) (lf 17046683688) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575607) (lf 126459138850916) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 792721498568917000) (lf 15906676901) (lf 15906676901)) (lf 3227993)) (node (node (lf 4228128799) (lf 1144008871808679980) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 6051225687487578062860) (lf 202317723713616) (lf 202317723713616)) (lf 85769020735495)) (node (node (lf 26940786663433) (lf 1117018059967332404) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 1130522263792844822) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 6272631657866327261206) (lf 2056413) (lf 2056413)) (lf 1117004865827602456))) (node (node (node (lf 112160656171140) (lf 1035913683048022044) (lf 112160656171140) (lf 112160656171140)) (node (lf 101717107957927) (lf 12885639232) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 1130525565549002822) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251))) (node (node (lf 117659959222418) (lf 94561892728876) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115624206496) (lf 1035940071327088716) (lf 106115624206496) (lf 106115624206496)) (node (lf 15503777959) (lf 972868784883023880) (lf 15503777959) (lf 15503777959)) (lf 3375461)) (node (node (lf 87046201075363972919787536) (lf 112155286782004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921869) (lf 137999446966280) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 8191327223218675843084) (lf 2007267) (lf 2007267)) (lf 954848888546885656)) (node (node (lf 24741897609229) (lf 864791191127326774) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 1130534358689366042) (lf 1761367) (lf 1761367)) (node (lf 9408965512754617893054) (lf 8191210135125922136086) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1117015860944044056)))) (node (node (node (node (lf 1335443) (lf 8412490002516081475612) (lf 1335443) (lf 1335443)) (node (lf 1564849) (lf 9150666024534118629430) (lf 1564849) (lf 1564849)) (node (lf 9076770979996205891734) (lf 1130500274633703462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 7969732118148251156512) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 94565113888808) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 117661971955796) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 76971182751752) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195205) (lf 972874282441506864) (lf 3195205) (lf 3195205))) (node (node (lf 10470252690) (lf 918828887084318764) (lf 10470252690) (lf 10470252690)) (node (lf 11953868503918561476612) (lf 9371981933915436531796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13355938164155175485482) (lf 972888576092618760) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342703)) (node (node (lf 29139809902627) (lf 15301640244) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449747535) (lf 1130496974353940492) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7969732111551181389844) (lf 8121147447) (lf 8121147447)) (lf 136347495333912))) (node (node (node (lf 13221601413) (lf 954848888547131420) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132547092496) (lf 1008918473160097850) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 136903762043093) (lf 1130522265135022122) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 7748434236364146507923) (lf 126450682773544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 368669) (lf 15301640282) (lf 368669) (lf 368669)) (node (lf 15504007363) (lf 1071938082556772360) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 8191264204709729747014) (lf 3211601) (lf 3211601))) (node (node (lf 121506572230797) (lf 139649520484396) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 1080987063388209242) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 7453151215494289850380) (lf 69826438291535) (lf 69826438291535)) (lf 3506553)) (node (node (lf 125355869642884) (lf 1008923970718318644) (lf 125355869642884) (lf 125355869642884)) (node (lf 5704933443) (lf 1130525562193559572) (lf 5704933443) (lf 5704933443)) (node (lf 16577650871) (lf 7969876226739257507860) (lf 16577650871) (lf 16577650871)) (lf 14362001432))) (node (node (node (lf 352267) (lf 8486421093999130017820) (lf 352267) (lf 352267)) (node (lf 3557072917) (lf 123152416636986) (lf 3557072917) (lf 3557072917)) (node (lf 15101305037) (lf 1130512370872401982) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 7969903257133114802212) (lf 3211559) (lf 3211559))) (node (node (lf 47830836387863) (lf 131948912263208) (lf 47830836387863) (lf 47830836387863)) (node (lf 139650863194294) (lf 131956831289446) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892455) (lf 909815090625380360) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 6375596059) (lf 918834384642424884) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 9371981940512506298464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 828750301761896460) (lf 16175194289) (lf 16175194289)) (lf 126450682724363)) (node (node (lf 58827831877675) (lf 136347495776308) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 1130493676758532122) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089087) (lf 828753600967917590) (lf 2089087) (lf 2089087)) (lf 1080980466318344216))) (node (node (node (lf 253969) (lf 8412724189696705167388) (lf 253969) (lf 253969)) (node (lf 135802505339063) (lf 12885770304) (lf 135802505339063) (lf 135802505339063)) (node (lf 105785658228184424395685918) (lf 1130525565817438282) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 954857684640104492) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 8412724216084984234060) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 972870983906312200) (lf 135805189808295) (lf 135805189808295)) (lf 3506533)) (node (node (lf 15033958561) (lf 123151745237044) (lf 15033958561) (lf 15033958561)) (node (lf 1495237412451287052) (lf 138000520839176) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635)) (lf 85769020735512)) (node (node (lf 97318390292645) (lf 123157516910646) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470487) (lf 1130500274231050272) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 972859988790345750) (lf 3219847) (lf 3219847)) (lf 1080989262411497496))))))
set_option maxRecDepth 524288 in
private def p29840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c5478a8b0a722a227c6c63f1f171ccc3184f899de2038a7c3cf791716021c2aa8f858c6a090c33fc6070cfd3e0e7c08bf502c62f0a7c0c15b02be2f627bfc00706893df628a8bd29ef7017402f8be29ef3026c0498b8a9eef2f940ad8bcc9eeb2f8c0ad8bca9ee305047a14f598e8618ea7a4c0871e8f3d2430a4f45812e026c6034f3f8e36192a77cc5d303be231c29c88be913b174c44f88a30a722272302cef9047d020e79f860501061754118875b844a084a3acc04d0ba6021c7a6863105c2180c16f866104c60712348c2e104c60b7a302c2290eb2049c62d8605181a0bac0bd46059ee2020c1048c531722080c6218c31009a1d6c02f81ef0ba6181434882df05c23d1244cc8990cb91d6e7b880830412314c1148f468eb31d641318f71010608246298b91012601247ac8c0d0406310c3ad817b045205046188bc103ae043c015865d0bf618540298c5b01f609f45ed475b9eb21d6a7adc13902411d667ac8c0d0ba61d6416f4f5997223dc404182291862082462985d30d220b7c1708f5a8d233dc4041820918a6075c1018c430312098c7ac86909ee71d0c32e4f7181063dbe10f8f6a9edb1d143234f6b8baa3da611282149ecf1d0c3524f658736013c0af80870c5a18c42fd86030d7a1aa41d8846b06853d8e0438f618c8e1d1431740838106316a7afc65102e53cb604b8171010e3d243284c1b8ba60b7c10f82f88107020c1128c430ba608a410f8c3118a607c40fa8c1b174e00f403a81271e5a0b7c17082eb181a2e447adcf5b020a03fc5e08bdb1ebb02b40774f5b83ae025c302804d02e2194c301861900b13cb61128c430106087c62981f1183607d45d3803d00ea08a4618818904c609f47968bda9eb301340e2865d0bf6185404986051eb203fc00180529e5b00f40da801f024a2fdc0ad80a71e5a05046068b911eb3013407f81d701c607147aac6410e36198a796cbf7014e056c0268bc1172203ec01581d70126228607180530c7622663a186148107020c4508229043e30c462981d3036e306a3adcc0d0eb30bac62d45e98e961caa0f0c6070cc9020e44f8895044a310c0f088a11e5a12c43ac875b1132174c451808305823d5416f82630452087c6188c53038a198430186310bd2021c0498b908bd33d041ad85e90a323d5e3a6870f8e8e1c3a7aacc5b05c21d643ad808305d2314c7a2cf45190d3d4e13e80ee837f199404386070c69020e3028c0d01062fdc0ad8bdb1ea2316a0dbc1b7003606fa7a8c5d304fa0bac16f40838c0a3034040807f11423cb40908125026e049c09c8019003e027405a8bc1174e2f6c01880670c4a180c31c80830372306c0d280cb01f62e42302c15302aa3d42087c1890389020e04185d30452087c1128f531862314c6218c8d0312123424483f7021e0b7c13181c50cc618143208f5517ee049404e80b5015e2f6c5e0815501ce303407e849f19153d560ad86918d222f6a087c08100fe0b847aa823f17ee19e40a985fb181a19b40bc81e30226043c40e4f55824204940bc80b5181a05545ed4f5382c6057c7a8cbdb17ee3d3e05a81249e9b08fc7a5c0870cf23d263a1862c9e8b026c11f86790bf618b40438399073624ea7a1c03b00e93d061d383a3127731e47818c80914324ec2e982c10452087c6188c531e8a228476888a29277174c49d82df0a0a3d0400d81d1172230c462d85cf05d20bac6458c53181a042c0eb87829e83174c49d82df1e86316c2e782e905d6322c0da8c53181a062c7a08f4798623d160eb8b909e87174c16f8c1b18b6173c17482eb1916314c6068f4103b22e427a0c78302162e4249dcf411276173c62d47278ea21564306c60d0e4d3d0649e893b084a0b0479c85d3127d3ce62cc86130bc924ee79c8f2f0a12225c498893b04763cfe10f8c529e7b007401181b49e7324f41608f389e773b7c20f4f398ba624fc768c5991da11a4613e8c5a8c2318443484f378b2a10fc2e84195832606542c7460f87b61b2c2e3860f0e7d3cd679186138c261d22799c5990bcd3cc639b86838e8e1a0a309c6130e6a171a797c5b30b220a5c2e84f2d92520abc4834f2b8b32171a794c18f00493c9e36483da9e4b063401e81b89e4716942f346898e961a22790c4970d8e1d1c3774f1f877a0f6a78ec0e104dd1cbe39785708d931cec3644f1b8ba616b42f84f1985d20bac2b185db0b9e12aa78bc6c50dbb1d2c36e4f1582f212aa305c60b0d1a09ba366c74b0d993c4e00f802109853c462d5842f1e1f038420145778b0615dc76d4f0d8b86125c378c7390e761bc2785c3bb07b13c2600c802106693c1e20a8411017d3c1605880d086d30c341b44f03861a0dc2780c0ad01a13bfe275858e9dfb034400f81ba9df7090477cc65d0e8619e277bc41509093bd62e985dc9de71aac778c71b0c813bbe1a784f589d613d42c7418f831e06442c74eed8b5a16c42434dc388be0e4a6c4cdc91b120ff46e143b587320ed2775c45f072d3ba62c885ad0ba13b9e289850d0b5e1742772c6a508431d0c35e441b884215fc20d4ee39712114c5c74ee182fa12742ee4edf860a0d3a76ec52b0af316142bc8edb88ce177276cc5c509963b5e39b86f98e8e1be276ac45f0bb93b4e1ac845a9da317142f287351d9f1d2c3a4411f817a047a766c59f0b8d3b2e1e483cb00493b2623583c308ad) (ReplayFast.packedGroup 6 0xbfc01b80168383180c04181c1009a08942c1857b0ba61a443ae85150eda1e24092801f003206d45fd87548f132e6c5e1815317891db604182250c061a443ae85150382160c2bd85d31e9e1e240af815318162ddc246841503ae1db23c4c1c10b0615ec5ba8bef03ae3c0c3b6c50111391d765fe815302aa2f8c7a78bca8d23180c040807f010608947a886911eea2df40eb89568d23070402685830af6174c28a869103ae1d5644e88a309be14042998f0312a11a465b98b8902b60dc45ba860780420492301c231046514fe7c4804d0c66198c043853f039517fe3a1866c8bf7204450d8b9e84671d7404187570eda17ec7c780830eae1db43ae85fb012e0134114822516fa017c04387590c5e18c431a85ff0c06181c33786610e3a1a442ea8755046608dc3c48b890a2a150426f81c30ac62a2450b82970a211e262ea85830af60d5c7818b510a02158c2718b6a8eab062402f85d50b0615ec0f2851517122d4478184e30a02158c4a746918312017c02685d303de079428a8b5109c63e1c34881ca8bf708940eb85d30eaa17ec1cf83a507523f445e980ff0f1614f43c448e798763c0c61c475580be1d5407f8bca8bf7075c04b804d0ba6021c31686310bf6180c30a86610eb22f2c07f80530f161e240028539038d1d6602680870c62180c330862d0bf619e42e981891f4a043c3ac84df04c63be416f88f105c214dc122475d8eae013404182290ba6160c2bd8c111e8a2ddc0eb8fdf180a3c0c2808c030752138c3ae88e711d608942998bfd1df23d2a7efc04d00c20e94043862d0c6217ec30186790cc23f7c1128bfc9fbf01342e98515021e3e9447882630a6e0b7c170824498230bac0bd8c11073e3f3e1d283a91fa231ea608c5d305d60b7c1318225009a30441ab8f0306e23de401081251ef6021c31886030cc23f3c0eb8b7d16a23f660c484e303953f3e026810f0392138c61c4c118ba60bac16f8263044a01346088b891876024c0eb805f010e3e2c0874f958e661982608c1270ba60bac16f8263044a1db40308f951eb63de460881d716e62dd4053804d0ba6021c6088fdb0c5e075c1fb85ff16ea12343238ee3022d3e560308127009a3f34043862f0c6217fc301866f0c7e19847ef8bcb1f2a3f3c09b8fd89fbf01840268189021e14540eb81e503ea2dba7eccbcb17662df47e9c0fb01c53f36049808d16dd30467bd804d010e18c43018661021e2f2c7ca8fcf18752fee0e981d716f120460fd81f518211db62e9827d1ea20b7c17082251e8a3d3c7bd85d710222f8c5fe80ef015a2ecc0a58b7d0252075c082876c90f3194c30cc7330c3120467a7881117ba3d3c0778021015a0dc45d58b7517de075c08285150f1120467a785d701de03d401080ad06e2052c5fd85fb0c2a19447e9887916e220445dd487990f23f327e9cb77180a20460eb851511822374088881090f304a4082810717122e3428a84091dc621e27e6c95516ee04a40b84bfb809a174c316865d010e0e941d48b5103ae3e9429d853f11e12d465c48f03170d255602681d71f991d5e04182290ba63f647e9895504fa3d4416f82e1044a30740778f4f17c22fec0a98fdd0bae174c01080ad06e22ec40a58c29025214543ab8879010e114c3168c2f0bf61224328848f02e925561148fd31fb2020c2ea8bc916a205540ad8bfb17c204947ad822500423dac5ce8563185630741b881f50aaa30a428a89549fa7017c7f04b5184522f247e9804b01063f742ea85d3010e18b431886350bf6180c30386510c7e1c741128c1d16a22fec17582df04c63f6c1fb8fd7091a309c6178f03185214542b18c2b0aaa150c23b8b4e96a33f7c7e9804b0ba6038c072826307ee0b7c1708177091e121c617840108d611bc6138b511e063f8e28a8c289fc3089460e4fdf81fe2dea7eec39f18553f6e02580871f1a03aa7ecc09316f53f4e04e80a71fa53f5e2e983f7080212346174fd58136021a7e9c12517c13f467818c749f9f01842e98f7517c6021c31786310bfe180c323863f022e03ac22983f7091a31024abc225024a02bc5d98121024e01342e982eb1eb60b7c5cf82630062019c31086230bf617fc32e867b03920904298853712ad2e6e0aa815b17b9286e0f88b9a942f174c50e8a1b0a6e285a7e6c02b00a53f2e61484e318e53f263a286229e973d2c1204fc797c22fbc2718f0317d93f1620684a29f873b3c37b4fc198ea3e7c6424fbf899617a62b885e90ded3ef629b853116a13eee01e80749f73017c02681891f4a079432f8fb78e8a19ba7c5cf8b0cc13e860bc82f89df701347d24b6b9f422daa4a9c533169925466148b891f4a024c77d494f8ba6253c4a9853312a13ed62e98a6b0a66299a7d9c3a5075231ca304c6af010e182431b4f7f8cba19942fd86070c2a1ab47bf4fb18c063ebe31880869f5b021c31686310bf6180c30a86a91eff3dfc02b4fab810e0d143188fa98e661aa27d3c04d009e309a62ccc0b1ea231627d2c189038d3e8e271830106913e860ef8a689f3f174c7cd4f9d89c60d127ccc5d304c63e6416f4bff9eb62ffa7cdc41509193e661758c4492b3312c7818c4892a3174c4a889550a7225627cbcf0318ed3e5604e80a7024a2f8a7c9cbed1e062fba7c8c0530006038a7c2cf85010d3e1e7c38f8f873e2e2a547c7450cf52a2e399863e9513)) (q (ReplayFast.packedGroup 6 0x3d9481fc22718793d9602e80951ec940f61138c3aa07718c430c8056a073174c5645037991a10045ed503597b631a405382a9023540ce1cf8fd0a0632f3c5e9835d06c93fde2f08ff6a05f18dc04341e78552145415f81e6a05b2f642298bd2a0572f6c1d28bd2a0530e64643502798be319c781845318c1409647384531881302e7bd85d3204a296c08d80a7181540967f782a9179631042f084010901408e1f4844ea0430dcc1b6501f86e60ec280ec0fb01c9406e02480ff01c94066338889d913a2fda1b2c51506c9405e1d4839b190d405630c86c0a02714540f481e700220afc08a435d8552004c00a811b06ba07a27d6c0491f5940467818c7e9f673ecc63c83a11901403e3168086a01b3dec5f181891fe13e4e1d183a71f25402e2788c48a0130aa45294f979f2e31fa803c4e318550b962f082a905ca0b42802c51514ad3fc60df81c6986b3fc40434c13986a3d1c609429b8b9e0a6a801c7470e5b1cb42b84ff38ba63fcc16182c914b5400602080d09fff0aa41674ffd8c3219f27fdcf4900b13fe602480549fef145463f4ff5805200ac5ce8123176122860248f910dd219940e28011000a22827c8c0490c3a190c7c84f4187563d027c5cf8b03913fce2e98a13058e27aa7f8c6330e361a525fccbfd1e8e2fe262acc4704ce2f32324c0a702b6017c1548267022a315454586488ceb1ba433a4fef9fde2fda7a3c18d1e8d3fbe1548c429fcb057402e8fe48d431ccc3504fed83763fae0c682149fd302b47a946af8d321aba7f3c1411e013f9616781150d2e1ba43264fe1855e20f27efc03d040606340da4f8f8c5e021a7b0c2a9010e3d8408a4f8985de0a827bac087076e10843164f5198660aa46234f4783fe07b2601c87902e12d966018b649df30124044806700aa3b8e30c862498ab029c0714c458552078a607c9a9055e28ea5f3c46b16b12eae1de83d88f3b017c0f1467181ba15d43388bab0f392ebe1568a7e97573d3c2c3857b0baa3d6c7b782950446087410a46718ce21e72435c125015e0542338c5751e9e19c45d58bc7024204dc5d780fb10d52eae2ba8bab129e06d25eec10902062ea25d5c019024922ae1578a6e8ce31e74455867103420ac44c246718aea06747ad8a8d0ce12e66157892c951b1754544c2190436085a50dc71b0ce51db609085d7024a02bc0a880631e9e1db23cec5751e9e175c3c5812102a2018c435876d8eda2ea40828bc4851f0a3c11482908aeb2dd411988ab0aea2f940eb8be104562a222bacb750aea286c3ce49f78d520d123cec57501ba161c2bd879d17860a3c1778bdd01fe21aa3cecbe90aea1e745d580dd1156161c2bd80ad043a0884078828d17c221ac5fb82ef03aa2f745ef810b00822fcc06b8409087a2a345fa457581ba15d410f89f71732161c2bd828d0b9e0a825ccc0dd05022f9a4fbc21f043a27da4dbc6c30d3218aa2bac21f0f3a2eac45585d70aea161410e8be113ee07540568bdf0082035c06883ed024e13640db81bb03de08240ff818317322f8c7bd80890052079403386298cea1ba43144847855e211a4c8c2091f751f7610f8be48f3b2f9c5ba89b70fba03742e9898513c226443ce82c701f62fa413e8bc2936f2f9c5ba87dd054226dc08485cf17e51f763ee8b74936f0abc3d747dd81ba2f9c45587dd10d71ebc157879c8fbb03ec0828bc317ba0a041778be103ae2f923bfc77f0f3a26dc06288328eff1dfc06180c710d51dfe3ee80c90efd302e5ec85e117b530260438f4700a9300e6018bc502162dca601c10302022dda5b2cbd7181203fc5c640dd946a25b451a80dd0ba60b2c6014a8d97ba174c2f08b6509262fc2307c3bd086e183a378c6f109310376455823301ba2dac5f48c550f162edc3d7829901f22a341778c00951b26142ea8c4705ee2a347ad8c150432068449640dd915608a410f80dd181e308c62281d3182503762e9823313e2261416f88ab18163b8c06e87ae9dc7175c5f38bab05d6052c42380c30f5d302e3c58be70f16306c5f2822918162f8260dc5d305d20b7a4b6c2af12d930462cc85c4981f306c5f3821f024a3d6c00f80191ed606d2605c1d716e92a362ea823105ee04947ad801f003206d410a8b8303ae088c61247578eae307a36fc7470dbd08ce15789a281bb3d3c2eb82eb05d204840a8822d00c62a3406e876d04662dfa546cbc5151a04145b94c03855e27825d6c4990de2171a39cc73b0e712e6e31a808696d72fa47a78bce951b2a347a7827d01de02b45d54a8d97861e2c5d446c78e8e1b1a455c8c1055e22aa544cbf717ca17545f88563143b155453649f797c22fa42c3857b17860a5413389f713e1286e1748be693ef174c4fb82c305962a324fbc5d3143a0b1c4fb4a1782f20bda2f3c5a308de179a4abc1ed129f007c092490b830607b244fc02900562e8c5db8123815e04f4091476d81fe03ec5d68f5b17291d263a587491e6507060e0876c913b2f8c28a8bee838308a40e08c2303ae2e0240acee316e911e6089847917e9070611881c1045a1d5a408c1d9181d1e2e05781248edb225415788928eab0abc40a41c1845a0702348cc0502aa2f4a338c92d055e242a0e0c6030102013411281c1128e227c49681d717f6044c5be8b75031204940f2801f0032008404e80af0ce206e41b88b710e6613645c48601170a) (ReplayFast.packedGroup 6 0x306602e815d0092021c31887330d52174c61d8c1d18de30e47cf8c19179531be271904b187931660f38479190240a462182231862057402e80490ba6021c31887330d5229c463c8f9f17b6306624680a704ce0fdc7ed4a71860229ae02485d313ef0d0c478c3f70919222e10d8c4288f308ac2e9848d02ba088423c888b1f3e101c1138c1d187e30cc5e5810303ae230613388a09117150c639839918e9150e1d0839b18f511e60ae805d0092021c31887330d5211e42a185d3091a0fdc0ae805d1f3e089c60e82d11795150e1138c3888f3174c24683f7009240f4180834285a3029c1338fda83cf410416881e71e0631dc460854311e2319c23c8f8102a6316223ccc8d08f20ea402e80490312087c271888b1fe123c62a1805d02ba0aa46468f0318ee0ea402480870c621ccc354866111e227dc6288a6b190a29b62e985d50aaa158c538853914d929ae02480870c621ccc354862f0e8a19bc7d6834503b2005417e8c1903c631bc0c584d9008a07bc0dc49f79e06323463b83a90092021c31887330d52198410e88f1991a31dc1d48049185e062427181cb068e098c13383f701ea2f62460d04105a232340f38f0318ee0ea402e8c41044630bc27188f1044a319c0ae88c091e30b44620809304363142460c223185e3c0c63b821b1f5a222e0eb8c5083cf0b440f38543812a3212172c4e314cd079e82082d1191a31fc1d281e718ce0894620851505ca11e61148c2e85cb41041688c8d044a310402e810d0ba6087c62881d711e21d6423c88c083cf41041688c8d074a0174024815d010e18bc3a286470cde0b941118c410a2a0aa40f381e900220452172d04105a232341d2805d02ba0124043862f0e8a19bc61782e518821454154818903d10b961688c2f208232341d2805d02ba012410d8c5103ae0b942aa8c8485cb021c31687430cf20b8c12242d1a0820b9444589f705a2150c04a86358452318a2a1c88b20820b944fb82d118d23d040af805d0092021c31686310c6a1d0c39986e90d7a1aa438e901f0452311c8138c631eca15545358542a03f08744fb4a6b8092407c2988a6aa03f012480f4a6b876e0ecc235837306860bec1b742d182be0174154821d205a08747a08049010e409431686310c6617843a187330e361af4354869505a241242e985d50ac629ac62650498ba629bc7818f41009217542b18a710a621554624901f9f620d1c17d846b203e0dba812cf410092021c319871b0d2a18c439986a90c5a1d0c35e8f030ba6175463c8c53190e3d942b182d114d729c411d88c693ef222c172904114d6415482082e5111629ac634837105f63c0c7a0815f00ba012404386310e661aa4812821f209227dc2718756a04b41046348049204e3e746124a6b86e20bec1b683730af63c0c2c185011e82057c02e80490ba60aa48128087012a3f4464385e1200e29aa812c57b0b0614040af85d30c661c6c34a90250bc20b545358a6f0a62414c46381c318554096319871b0d2a18c439986a90af6160c2808f41009230c463c902508ee0d0a82ac093012a318c10f8c4c8eaf1d5c611504998d2317c6138c0518913d960248f64a04b174c53582d50386231a7b2c47708da0d0c1d8889185f60dcc1b7488b911622441118229186d2246820888b18d23d040af805d1122089410d9027184a311c271809303ae3eb2634c08318d1224681282e506da0dc41b982fb1121222e172836d06e20dcc17d888b04464094448cf651879222e17283710046224410d81ed111640b604980951899222e820857b05ca3c0c2c1850106e20c1c1b68f4102be017402480870c5a1d0c30a8c710bc2175c2e985d5072e158c039888b022229bc535853114e1222e2e9888a98e301246188c5318e2075c0178056912341048168c42911f00a4035488b9122223c298888aa05b1784820857b05ca3c0c2c185010ba6409460e84e3054a29aa7e2c3f701e90b96820845319023d040af805d009231ec04a80870c661c6c34a8fc518760b946308229043e30a46258c0583ae1d62172c45318f632042e985d505521784172821d18090b962298c810bc20aa42c1857b0ba60b942808fcb14d53f1663d8c810ba61754112821b18c2158c62585e10aaa0a945384c058ac6312c2aa8a7085cb0aa40af85e105aa098c16882e108a6175c61482e504ce301481680f51f8a05fa820d04120923c0c1b88c77060e31bc0178c8500ba012404a839b044208ac1168c51185e319c0eb815d207541268208c7f00ba01242e98c85012a0e64110822b045a089c6288c2f18ce31040eb818902ba4122827c5510aa607cc7a5504b8732012418083449f6301241a249f780920e9c7d889f69743024c0448ba093ef01244fb466d80ae18543a1866d03e6078a820c22b0442114c0af805d0092174c820904b1e060db41b8837305f60c1c82784df0aa2154c8298c2b189a31d463681d701260e9c017903ba076021a829c15f00ba012404a839d20a3021c31687430d7a0eca827c15f00ba413c6158c4d18ea075c04983a71f59413e0af805d009202541ce8f65184e31240c4904d83ae3fc2825c0490ba631ec6258c29012a0e740c481d72093021c7f8862d09be1d0c2a886790aa607cc1205041844e114c8205047868641161fb80f0a0834104473504383e20702820c453207a0db41b8837305f6))) (q (q (ReplayFast.packedGroup 6 0x129c0f38c8d181a222c249900885c70cfc1a1834705f60c041b88fcb1901079e171905503ce08a43d741e78c6a0d9c0f3846911da1ebc632805d1856313463a901703ae3c0c0ad8c7b074a1d64637c2251879319610f87ae91db0b8c634822d0f5f0b8c631863585c618d41158c69073e08a43d7463586ce079c2e98489091e12341fb82e30bae175431a8c69073e1ebc10f856311d23e7c20384ab11da1554632815b02262f240eb88c298cb15541cf805d00923dd2534c6bd076d23b602e810d1eee2f340538f991fb523a62ea85630b0615ec2e98c27189214040eb855511d11ebe1b381e70ba612341fb82e300ba012432ecc5f1f3e101c5e78c65014e056c0818637810e3e34072463585c608841b3822d18be18d4781839918c118d61b381e70ba61234171805d0092309462f8c4703ae3e7c2038bcf18ca056c0818ffa86cf0b8c1b3863506ce23b417181e700ba012431b8c69075223cc35487330c62021c089857b067e160c28085d51856158c27183b48c6f0d9c171822d18c50d9e47681e70ba61224247848d07ee0b8c02e804907360d9c1158c690452311c2aa83b70d821b0c39986990d5218dc1a38087022629b21b3c39b11da079c2e98489091e12341fb82e300ba01246368c690cba044c04387af06cd19762bd833f0b06140432e8a6898db0e6c024822d044e30dc6128c470312075c537834305f60c04635c37118c129be2e986a50d5a1d0c37486bd0cca0edc0e3855309be1542476c21d11d927de26f89f691db0b8c476821f18c523ce1d4833f0ba612341fb804911e60bec18083711f960d1a479c3a90ba612341fb8049200e0d22476c2e3044231a447684e3043e3092476c04903ce174c24683f70912123c171833f044231a44768367075215ec2c1850100ba23cc5344a6b84363072534c3a91f6a27de1a38ee5076d0d9e1d4833f0c5a18c43a187330d7a1aa41d88343068e0dcc17d83671f9523b6171833f044231a41d4857b0b0614040f385d30912123c24683f700ba012418083430d4a1aa43a187330d7a18c41db83b106b223b4479c113010d23b62a985d314de14dc1da48e991d223b429c88f28f5f18c439986a90c5a1d0c35e80490ba60c04825834309c60fdc60f84870aaa27da32ec4e314da307a1dacfb514d10b8e0f382e301260254626835b05520ed410e8fd10cb919b6133851513e1197616084690b0e15ec63d8fc1202e30ac14a8267044227c428a8c86876b0b8c04a8093189a0d6c15485830af60cfc10e8221190e140461584e314650d6e10d8c3c85c70b8c154835b06ae0ed432e866d1fa219ce1cf822b127519b61b883071e0631ac02e8c270ce6088462481d7031200bc024866c8ce70d5c637465d876a0d6c17183a90736321c115854386e20c1c17d8021044201740248c2b189a31b40c481d7005e015c30a87430bf2197400b810f014e098c0778bd4876b079c2e9835b0912123c24683f706e20bec1b6837302ba017402480870c5a18c43a187330d7a1aa453583b11fa10d6e17182a902ba079c02e80490ba60ed424683f70a860d6c6398f9f080e2f4c63e80a702060394320871b0ce61ebc1158c81073e31ea3d7cbd30582161c2bd85d318520a540c4826703d227d4450853d03ae32041108c4a86b7079c17183b50a860aa41cc835b0ba612342348c75080e1ebc80b810319050ed6171815d03ce017402485d3010e18bc31887450e66191c337863f1f020ed46388c731f3e2f4c24680a707ee101c072810318f90ed67c0805d02ba012404386310e6618fc0f385d3091a0fdc645822b185a0ed41688c731f3e2f4a645c5d3091a0fdc0248c791f5a101c05380e50206322a1dac1e70ba61224247848d07ee0b8c02e815d0092021c31887330c7e18bc3a2866f0c5a1d0c35e82a908d230b40c481e906b20b447d68221202615442a983b5202f3f045ea50138092137c7f881d720153eb663c8f9f17b50b460ae805d05a13e06171805d02ba012404386310e661aa431787450552079c2e9848d07ee0d0c337864700ba004c00a81151ecb0afc0f14c718552057402e901293ef123c1db42e382ba079c02e82e306ae27dc62c8227202e31be819893a98b30d5c4738a71873630f24fbc5d3091a0fdc1b8830705f63c0c02489f70446089c10d80870c5a18c43a187330c2a1aa46388a6b18de309a535c049068527de2e98489091e0dc417d836d06e60d5c4738a6b0d4a1d0c35e83b118790b8e62c82e3073e0e9463d42e382ba079c02e80490ba6021c31887330d5218fc1718223187629c461c8f9f1796123405383f7080e03940818c3e85c731640f38c19043627dc0f3815d00ba012404386310e6618fc1718c2d8092174c6138f9f1792123405383f7080e03940818c2c85c7012404386310e6618fc31687430cf20b042e9848d07ee31bc7cf8407189e075c7b281ed03de0b8c11f4f658c621ccc33080490046060c0e38c8589be0d3a627c04918aa313c5e6810301d131be31887330cc218b43a18679009231240eb8c6f03de07b400f8183038a098c13380ef17a131be120855518e927de02e815d0092021c31887330cc21aa419f89f718523f2c62581d7038e072400a826304ce0d247e28bd293ef017402480870c621ccc35485d3060227da478c3010092021c31887330d52174c27188f10691) (ReplayFast.packedGroup 6 0x15547818a6a9423310c7f78a6893ef017402480870c621ccc33081e703ae3d340e282631fe51cb62e985550bc22d4a28bc5830af631e42808c1886c701542ea80a90ac60d940f3805d0092311c6248c53142205741118087183e18c4399863f0a2e0d8c62845178ba6123420a83f7080e313a1b1c1e70bc240e2054c22d04560d942e980a902ba056c1ae8c5f01573e6c5e740a986ca145c02a81e700ba01242e980a918be3094781822703ae318461b8087031218bc80987450aa2191c35985531e9607bc0fa81f11746305401e807900ea0dcc093836303be0462054c3650a5e01540f3805d0092174c043862f0e8a191c39682a914ae296c08d8011015602a44fb8a550966168427290030e0927de2789013184d1cb61b28bf90a2f14bc02a81e700ba01242e98c47189205747818227189608ac6198f51183e062452b8a5b2026021c28b8a550c5e16843a284e50c8e1c1408d8747015602a4396436580aa079c2c1857b0ba6175419f8b430ac60d9411480830a0230644458c1f09c6254e4a98b4886cb01542ea8b430ac6079c02485d31826088c508836502ba0d74634848d0912155460c83f7091e27da1b2cb431826088c0f380550baa158c508805d0092021c316862f0e861d1435e86b3182e31a461b855506ca0ecc8108c60982f2d0c609822300ba0124043862f0e8a19bc323862d0e861af430a81e700aa17542b18a11182e0aa45344c178ba6310c2aa8b53076e178424784891881304e02a85d51686158c19f81e700ba01242c1857b0a02304c043815d18d230646234c13867e15ec2c185010baa158c2e9862d0c621d0c39986150d52198417183f7091a304c60b8c198aaa222a60bc3f7009230c481b81d700ae00140e2826301e9304e19f857b0b0614042e98c47183e314c62885e109c62d325a1c22d00aa08ac2e98b4302ba0d74246848907ee123c6364b4380ba01245a180870c5a18c43a187330c2a1aa43308c13182e0aa461281d7021e015c02c8263000e0d0c1fb80e101ea2f3a60bc1e71459304e02e804900aa021c31887330d5218bc3a2864703ba079c7a8811b013a004c0538343208a2f325a1cb4317f3089c02e8049010e18c439986610c5e1d14323862d0e8619e430a81e70ba6307461b81d718ba015c26f8003000a154408d81c50aa60b0c1224b4380aa089c6194a6b98c214545a74a6983ce0174024811b14b2000c0088057046e078a508c5d31ea2314c52b8a5b11e714cc52c48ed98a210045e6488b8ba62d4c5a7853916951ebe15488b880ab087402a475987ee012461c8415080e2f2c61f80a70206039232ecc771882323478182a9200a31fa1b2c30106c90d760ae815f18cd015610f805486833e2c043405580aa318c02a81e70b0e15ec2e9834106ba088432e8c751e063e7c14a902b190e3f741338a130a7a284232ec3a9190d0d761108f41191a0ea41d2901118e10d060ae805500ba01241a08221010e18c439986a90c7e321c4798c2d068201540ae805d0092088404386310e661aa464388f30ba612341fb846905a2405a1a0c0551856057402e804900aa088404381e70ba60d047818c8706b60aa452b8ff714b50d060f385830af6174c2808c710682138c52a8b4d0552178447643418c5e1d14337864702ba079c02e888b055206247b2811880ab0d741a08c2500aa079c02e80490ba61234244822107ee123c634865d0b0615ec2e9833f05c6138c28086a5169a2d243a1853314d118d63a286b286830d041aec39b073e0e64110893a8683057402a81e700ba01242e9848d07ee0884043862f0c621d1439986470cde1acc354863f05c60d046458c2d1e063e7c1689031043630621a0c5d3091a0fdc110805d02ba012404386310e661aa4171862f0e8a1acc33786470c5a1d0c35e86150912123c6138c7907620dcc1a0836d18e50d060f3805d06ba0d9463242e380920b8a02ac1e700ba01241a0836700aa319c6128c5f02be3c0c630822118d2021c316862f0e861d1430a86470d662fe460b4367873a0e647cb40558682079c2e9822118e201546178c310bc2296c1548a6a80ab01740ae8049010e3c0c31787450d66191c0ae81e700ba174c02a86350552296c08c812706ce0d945a1436786ce1d6462d463583ce174c44587af11d9015631787450c8e18b43a186bd0c2a05740f3805d0092001c009805500ae046c08b81d50552049c609888b0eb218d2638c5d318ee31e42f08a5b0552319610d8c3898bb0124043862d0e86185402b80051fe1305e1b28c0b843630da5fccf0318c2079c02e80490bae175417d800700260bfc02b811718ba07540938c1509b201144c88393066d2d0e2f08c7e91db086c62047af8bc22b22240c5e109011d66177817a8c6b175c2e984a717f205ac5a18b3d0a660eda1aec15d00ba0124003835d00ae30e40ea8f47182d0d060f3805d0092160c2bd85d3067e0e6c11085010682319c6128c6902be138c0438b4d169218b431885330e861ccc35e86a9076e11bc171434184420e6c0f3805d021a01240ae80870c5e18c431987450e661c6c32386a90dce0b8c1fb834106e2008410d80f118150d0631887330d5218bc3a286b30af60cfc2c185010736079c02e83411f6218d47e584e306ca29aa31ac1e711160aa451643418ba60c041a08c7f190217845a643678bae)) (q (ReplayFast.packedGroup 6 0x1ebc2e98489091e12341fb802700920d0c5378bf08f5f009c5f081d7044e2f8c0c483a100c2024c33880490ba6079c0438ff10c5a18c426f87430e66154433c86bd0cc2154c1208245038a2fc40ef82c907660d6452d454386ca30ac5ea8bbd189a038e07d89548153009c338822101522fa463481250042038c28a8c6a81c7302c054c21d004e02a40718f0304cb0dc43038bec81c702a411080270ce201242c3857b0ba609947a78125052a008404e80af0436038c24683f70ed61ebc28a8c2918e62f4c5dd818904ce03ec2a180e68f5f3d3c61d8bcb02c20b8a3b5c04917b6310c6188c7902c2099c0c487ab0a87190438d8663190a072a071c21b024a02bc04e8f4f004e19c402485d303ce09a417188e71f2e30a45e98bbb0312178413380fb13ea038c0ef864112321c6c1258663144214c40e542e3824a02bc04e8f4f004e19c40248061074a145460e8bb3179603ec13380e30c821c6c3198087012202245fe8f5b173d09a601381e7024a02bc04e8f4f0092310c64687ab00be3d04320871b0c660b8c0434265843622e2054c221004e01242e980a9091a0fdc2a1835706da0dc41b9802105f60c1c0928beb17ee2f847e3802f07520d2435286a70d5a1d0c3a286e90d3a17f43328321063e086c0138671096201247bd8be303123e947ec801703aa09a413283c11f7d150e2e980a9091a0fdc244833f0442161c2bd85850a863d3c14a865d883e127c3b685d30f461f3c16587a68a870cfc7d9802700922fdc5f08bef1172138c1808f4706922f7c356818503aa1ba433281c6815315ec1108583067e140401380490ba6079c054835706e2008417d812517ee2fd47e383a90bc20d143b586a90e6618c41b28086815315ec1108583067e140401386710b0e174c2c28fb301521ebc7a782950846086c23c805f0a7e14547e58c7f17a617842a1453f824a02747a7802703ce2f6c81b8c3104ce3f6c171c09101121972054c221067e3ecc01381e70ce201242c3857b012a02a47a78125052a0274057821b08f214fc02f80870c621ccc354863f05c61eac2008f7c8153025419f8fb3004e2fdc5f08bef09c602a245cc0272031222e02f8fda8f5f009c5f8454388022cda23cc57b0b060cfc2808c410a8611e23d5c04917b62f043598c308eb32f4c5dd805f005603ec604475782c22f6c5e9872d8a2a2f2a359c2671fa519766068f5b174d14fe01381e7067e15ec2c185010092174c6468c41185e2f645df805f09c6062413380fb0a7e28622a1cc4309c6307223cc5d3188630745e585e104ce28621b3c40120390d960138091011202546038ba51eb62fc21b1c34306b73d9c30a41e782c205945ec8f4f17e902a602480610c12412a013c02701260254626821f015102ae6128c690b0615ec2808c5f09c62d22054c027012a024c0f38c4d18c60d6c15488b9004e079c02887aa804f009c055405598960e8c6284027845a02ac0548055004e079c2c3857b18c608ac1548c2b06c631d47818c7b0746405c7e08267052a27aa1b1c0550456009c1d0854318f502a605480ab80aa009c7e78c86815301541138c3714e2239c1ab83a308f2310202ac05503ce02ac0548365010608a41b383630092160c2bd85d31172238446e853903be145429988db12a23c0c28043678152009c6374365845a02a60138c6301520d94013805503ce0aa42e98a5b14ae17542b188f3190d02a60548223004e30f21b2c22b0153009c1b280ab00ba012405480870c5a18bc31887430e8a1ccc33c86470cc20d9c32e8c6303ce009c1548a571fa21acc7f18c308d67009c1b2805d03ce0aa408d809d0ba6296c02481d7021e3e9413186b301de40d232ec02718c6009c615802706ca017402480a9015601540f381d70cb91ace29c853714ae0b1c122465d8ba6175461e8563190e197426f8fbd11151976043862d0e8619e41a08ff104c6060c7f981ed03de08fa1b3c027015201540f383668a2f07b40f78f4a86cf15ec2c1833f0a02174c2ea8c2b0ac6321c271895316950d960ae8c6281530d94055802703ce30ac0548c6286cb009c81f40ab804e0154626402780aa079c2c3857b004e0e6c1cf839906ce24ec339822d12b20d947818f9f18c230a4055847886cb0e7c1cd83991276079c6138c5f18e6075c11387af18b102ae14a8bd30552099c4f540a983ae1eba013c05503ce17540548563004e08a404180ab0aaa237c1b1c1d70ead02ae1b280550152009c114808311d202ac1128c3281573c0c62581e70a2a2b0a013c0550baa02a42b1836503ce017402485d306c6009c1118a5502ba021c31887330c7e02ac2aa872d14b219741548759091902ae05480270446017402481e706ca01542ea856306c629540ae80870c5e1d1433786470c5a1d0c30a810d1421009e1b180550baa02a42b1836503ce174c28b802702ba056c055835c804f02a41b180550baa158c1b281e700ba01240138c69184a29542aa8c1903ae137c7a58ff103de242a013c0a900ba012404386310e6618fc31687430cf20d8c02a85d50ac60d940f385d3004e15543968b5314b20b1c12281d7185a30ba013c0a900ba0124043862d0e8618541b28363127630c40eb805700ba0124043862f0e8a1acc32381e7004e001c001800500520d7c08b89f7174e0dcc09381ef00f929566348c5f186e) (ReplayFast.packedGroup 6 0x3ec47489550c2a1d0c31d862d00c2027402485d3010e03941d183f7091a319a02ac0a9004e01242e980551e060724111822b04ca01fc04281e7091a0dc41b688f307ee0bec1b98f4f17ca2fb45fb834317e21a94210847884cb3c0c013826506c60b341b344798aaa0eca1b3c0270092174c5f28bc31ef62fdc04983a9010e18c439986a906e20bec1a183f7080212345fa4363804e01247a78be51ef62fdc04983a9010e18c439986a906e2008417d90468393015478180a9004e01242e981c900fe02140f3848d06e223cc1fb82fb060e3d3c5f58be517da2f8401781d706c6015a0e4c0a900aa3c0c1ab8027039225645f68c2701263d3c09281d7015e27da0e4c0a900aa0724166c125058700841b841c981020d5c013804917ee2f945f08fc70752024c0eb8c5d1efe00340e340819e06009c024822706e20084183812517d62f945f68be11ef600bc04981d700ae18543a1862d010e0e6c5f84055804e19c402a81c9044622e47a7875700aa072411188b9024a02bc04e8021015223a47a7808100920b0c6398bd3177630ec07d805f059a021c3398c7a859b012431887330c7e11e2161c0550392088c45c8125015e027401080a911d23d3c040804900c20b0c1b380868587009c3388223059a012431887330c7e0b0c28a8c39176603ec23cc0e505c70fdc1a642c38c621ccc31f8049178231e407d80e507ee13dc1a841c98102015405480270bae174c2ea82c31e9e049405781c902c2055c0f38bcd17b62f445e98bc5091a3d6c203856317aa0e4c5cb8bd70aaa0ddc5ee87d4839302a402a80810586049405788e91e9e072448c895883930154054808105863d3c2c3857b052a0b8c0e48367874a40a20e4c95703de018409280af013a048409388e91e9e0124043862d0c621d0c39986210c2a18fc3d5836703923fd45e48bb100ce03ec5ce8053040620420e4c0610092021c31887330cc218b43a186790c4207bc013867103ae09047a685311fe63fc40e48359000a0614133806b178e080c5cb436780922f345da86b3183d0b8e09280af013a00847a782e30ed50b0e0138bf711722f945f78bed17c201841d282c302c2079c7cf8bc28587075c04980270ce20124043862d0c621d0c39986150cf219841618bc304ce0d040e285310306145a161c1d70126009c161801f03da07bc120855517e10b0e02480ef04c6071400280568103015405480270ce2020411188b91e9e23a43ab88b9024a02bc7a7833f1f66012416183670eb230ea1b3c125013a3d3c19f80270ce201242bd85d30b0a018416680870c621ccc31f848d09120fdc20f849f0eda0392161c8b9024a02bc04e8f4f067e3ecc013867100920b0c03080870c621ccc31f82cd06ce145481b901d17810d9e0248bb306ce3102166c72d17b50b0e0248c3b17a62eec63f805f01f6100431b4269989630cc28a8c5281030cfc02a80a901023d3c47980a900aa02042c3857b1e9e0a5419f85d30b0a09a4246865d091109a602a80a901023d3c4748125013a02bc19f8fb3009211e404386310e6618fc46e8055015202047a78479024a02742c3857b052a23a419f8fb304d20b344ab81ef058511e62c2857b067e108c2c1850100c232045e98c7f1f9610043b342c383ae0cfc2bd85830a02012429f8f4d1e96138c7da82c306810b366258c55179a23b40308fda84d302047a788e9067e3ecc02488db08f209a4625805f03123f2c8264081867e15ec2c185011f66009c2e985d517ee2f945f78be109c602042b18bf1076a15541668b6c8103138c030802717ca075c04985d311e22fd42f088ea80ab08ac3d780a9004e174c4508f4f0242049409380af044e0154040816102ae079c4798bcd17522f2c5e2848d080e00ac7ad8bd7172e2f740fa8ef880ab02a43d788a11e9e23a409280af044e027402485d300aa12341fb893b183a2f245d88c2900be03ec072863b0c821d0c38d86150c66150c043493b81521ebc4508f4f11d2049405780211276254c0eb834f13ed254e1a78c489277174c02a848d07ee02a43d788a11e9e23a409280af044e027402484df1276075c4a98fa500be062433290130dd21874321854317a6099c075454381520e642a1493b8152402a02ac0a90f5e2284092802100aa309c485c4f1069d015605487af11423d3c4748125015e089c04e802100aa075c4a989f7069e24ec5e9890b177527de5e8890b177124ee0c4805f0092137c8098fa5074619945ec8bbf0dd2099c07d8f9080ab02a46258c4918aa2f3402a80611fb624ec1fb835492a72ecc4858bca927730cc02a81892025228601385d317ca2fbc5f68be10126075c49d848d082a101c5e18bf302c2099c08188a09277009c1138be3031201845f281d7012601242e981e717ea3e4c809904e8f5f08ac19f87af1e9e23cc05488e9024a02bc11388db189624666148bd31776075c485c26701f62282479c0270af6174c2c2816102ae079c5e2848d0912127c20f48e98122024c5ff8ba091b70c041d08061024a02bc04e8f4f0092021c316862f0c621d0c3a287330c2a17f431f866101c6236c46ecbc917623f5c80e48db824a02bc04e8f4f0092062400b802b176a2ea40eb8267021d038e09280af1e9e30cc5d98bcb01c630723d7c02717de08ac18083a10152009c5f2809317c2075c1138be30312)))) (q (q (q (ReplayFast.packedGroup 6 0x18e236dc743201d17e63a185f88d631d0c38a469b8e861ac2335c69b0cd51b6637a86f28da71bd437246cb8dea1b4a361c6f50d951ade39487128d671ca438446a98e521bf2300c74b0c011a963a5870c8d471d2c38146998d321c7a34fc6990db51a5e34c86c28d2b1a6435146918dd21c7233cc71b0dcd19ce38d86d88cab1c6c32a45fd8e8a17f2338c7450d3d19663a286588ae31cc42b846018e5615c200bc601002d17f62fe80168bf317e400b405381220124029466f85520574167410f809a043a336c5b11e6d19960208f048bef174c2fb45f58ba617d22f8c5d30be117be2e985ee8be7174c2f943ef8b2a0fba26ec59309b90fd62ca83f487e316541f843ed8b2a0fb21f9c59507e517462c885d08cc30d5c06e41e782ba079a32ec02716a1192e186834c8c93009c5c74647804e2e32320c027171518fe0138b868c77009c5c24633804e2dea318c02716f118be0138b728c5b009c5b84623804e2dba2fdc65302e1014e60180528aeb14ac109436380be057415483630229150e547866e8a7f14ac1c6453d89b20cda29dc021069d11d623b8475186a0b52240c03b01a111f624f817c876b127c0c0436787ce036a1b1c1e91436192a168c6e90d2d09a634c86b681bb087c043c08704c902a602d808d03f600cc033408781ba02a4013808717122e0c0308121026e049c7ad8f4f004e2dfc5b98fcd16de2dc4025816100620b4403386230e8a18bc1348b8a85a3009c0f781f512ae2df2043c0271706009c5c480dd05a2088c17b80a91e9e009c5bf8f4516e62ddc0b082e706c62dc404f80f9004e3d3c5b9804b00c2174c090812702e2194c32a87330e3618fc31980e5010e0fdc1d1848d171d0d8e0138b7d16fe17540918b6f042a07d4151891a85a302a47a785870af60a5406e82f70531037610e80dc84cb009c5c040dd81523d3c2c3857b052a03720f1c1a51db1037608680dd004e2e241108b910a2a086c5be40a98392038c0f180a9044608ac0138b7f171217545c8856304c90916111805483c70874054c0a9039102ae60c84e302260ed2054c0e3004e2e240138b7b00ba05740558363015217542b18421074a078c1ae8245009a0e942e980270b0e15ec7bc8b8b010e155431887330d520b4414a8b7304ce27cc1638a2085a3009c02683a51f3e2e1c1808f9c848b009c5bd8f791716013404385551f0e18b40f7874303da19e40c68bfb048909960138b7d17160aa428a8a1c8153009c5c480a905a20d8c055802708420d745c783a502ba114c2f0805d004e09940bd817f024e05042478b7108fa028437581170d32193a132c5d30ed23f34043817f0c66123c38d86e708f902a60138b8901560d8c01380a916f610841ae82e1009a09940138815171e17842e988e11fbe2fea132c3a506ba057402e8027102a2e3c7e685e1010e18cc38d86950dce0b4c240826307ee03d413240a986c6161c2bd80a9052a0992054c36301520152168c027171202ac1b1835d06ce0b4428bc02716ed0b460138b7b0842057402e8097009a0e9404386310e661aa401385d3091a0fdc1688b731f3e3e8c5c34421804e2e421b3c0ab05ee0d8c01385d317222ddc40a8b8f05ce17845424363844e0d8a1b2c2e71e990d8e01381e317110d760138b7e85cb18cc04341e38156078a134c3991fa9078e0ae805d004e2dec5c58b7d16fe013404d839905520624043862f0c661d1438d86470cde1a540f181ef03ea07c45b78b79007a09a47b88b7100ea0284093811484d30aa40ae80270bae174c5bb826905ce12242468fff0956099c2048b72859b01343244265804e174c5bd8b73172220545c7826704c909a62eb84a7004e20545c78b8b16ee124c52941c9804e2dd2071c027170502ae10d85830af6072411080e302ba056c1ae8c61184a30dc6348bcf1f3e14542808c5f0156138c0898a668393009c0e4822101c601545c185870af60a542e982a904d230a45e98c81009a0624053826713ea27c42f0853918fe072c246866507ee1ba432180ea84d30aa42c3857b052a009c5bd8b730cda2e42132c5e11425072602a82210152038e44e85748153009c2c1857b16f62e0c5c48b910552145452b88151f3e14041728b868103009c5c4405596fa009e02a822901c60b3402a8027010208945f140818152009c5f28be103ae038c7818bed06ae0204042807f00aa012413280831f8e3dfc7d240e380aa08940e481250032007c7a780a900aa009c3388265010609a40718f5b1ed607040da85fa81c7020401386710eba1454348408180aa0d9411480e3059a038c0548f0300aa009c0248be117da2f940eb808101060ea427182252019038e02a822900aa038c1b1821f11d10d8e0498055004e1f72071c055044a038c0548055004e19c402485d304ca020c13483a9074a3f7429d85350a7a239c0eb88c703be2542132c22d00a9038e02a822501c6017c0308c3a81c7009c33880a900aa0724112822d04d2020c02480870c5a1d0c30a80e30a2a301461441c980aa089411688b88153087c02ac02700aa2fa4092802118d6009c02a8671015230941118c370a2a08ac63440a980c2009c02a8b6b17d204940578bb701f6048409380a911d2227c62389550c2e1d1431181c902aa30046318f5b17460ddc03441c981520154623802716d62fa409280af176e) (ReplayFast.packedGroup 6 0xf9c2ee471b8e361d4a376c6ed1e2130f60eb81d51c8d1bb636686ec8e5f148c3974c3b8c361aac1a180071ff11c4e38981c6987316242c6819a986f02ec058814a986b035c0688c3388ca0fb2365c6cb0d8130c600e80231d960fc2617c39906ea0d7c18f86b58d421ad2616c38318570c1c1b546298b7217c208ac2a903ea30ac08a8003002218a2615c64d1e7e19d4313870d000a019a5efc453023526ce0ad80a701d519de18a858e847b010c19b423982c203aa11ac0610a2a062411a8715038e3ee433382390d32150211ac23503ca19dc7db86991f1e08f42a04235846e08d45ef854090cf120c21e84a28dc71adc371477b936630ac3bd80c710cd30ae06180c90fb126ce3cc882f018a26ca614cd9d1b3e0ff46be4c278aba3c6a612c5490b6a17ba60fc3c70b7e163a60ec56d04c11b4e25884c8894f118425345698b720b642f945658ad21aa426585650ada171479882608ad31a1439e82610ad217122b3c46d0da615ac2b38c198a323d5c2f14083845a020a369c46d0da6304a60bc5db029a052c01d8078982b14cc5b6c4b116da1462609c46d08ad303625886f70d4a1462605c53109661462604c52b00e60852603c03f00f930167338e770a2a39fa372c6e50e49226644c8056980703041ed4c01980235541ba8d5098030ddc1bc8dfa97ff09742c74bfd88822f225fccecf0bc92fd636183d897e714842ee4bf188ce0e4a5f5c6a90d092fa62ed821497cb117421e8a7097bf1a445cd4bdd9b1e04ac6974bdb83462f6625884ca97af14a40dd4bd586b214625e9c4351e3d2f462d58f1c979f0eec21583da979b176c0a644e989d2163a305c60b0e9d1d0613786110e812f2e0148ff91dc61bd25e4c5b10ba12f1e01f80788333065c0cc858e978b017c5cd40e9820603a223fc49108fd2f0e5e18ec5092638da5e1c491092a38e25e0c20100f12efe2d085e48e931d2439a4bbd9dae17125ddc37706ea34ea14cc299053d2ee62ac8bb78c1a1cf214cc5b10531254e4a98342976b350c0818d28853305fc220827385321742135c26b0ad209ca5d9c02906ee01a25d8c45306bd18a60fa86289753010406b4ba78c42019a314c0670c521e725d2c095073218de02586369747011426c81ba974312fc5cfc5bd0b1d150e11f85430f392e7626e85270a5201f25cbc18703e207925c8c0b501ed2e3e20383528da71b4c3a986e30d6e14cc28c85650bc52e36106807897170b2c79a4b8988ce01cc0a84b8792fe0aec4934b85895e132a5c1c6a30ded2dee1dd8b7a97031be42654b7f895e3efa5bec6d90ea52dee21385e707b62de6364874e96ef11742ee4b7588ba0fb206ac0db003203525b9c5330bc92dc6186834e96df14942864b6d89920cf6372871086670ccc00e833c96d700fc1c1830706692d46236849896931b1c37c84c90ad60f625a1c5930bb92a3e2df8422950b0f1c1f84a71878e0fba537c32b09b929b60bc82f494d73c9c3704a698ce21afa533c7370b8d296e06783f294af12f425d802494ab10cc1ec8319072d1d9612782f68ebf1d7c15787649443093c2b1437d80c2016c1be4a1d8b861ce4388437d875e0df2356c04d0d5a3ea40f08faf001a071a50dc01903692866182834c942700fc03b42d585520b52508c36d06e20c1c77549f7808206ea4fac9f702b627d24fbc9f71b96058c70a49f782c205740b28dcc93eb057c0ae8df692b33f243534957868a0d6c02b49559eb21882167c2e717360b44167495386b63fe24a8c0b502390e562958394927716dc2f8491b815e04dc08e4919860a23ce20a834c91e3023c01a837b00d523b6176817e89fb13f41ce83a71d7913f6761839b1d7d13e601080b101660d5427c84fd0b1d23ae2ef848c91d3118c473c5950bb9238623285dc91bb120c251428584f20a14188c311061e163a46dc6af068522e602f8f60913322640e348a1878e0fb244fc6e90dc2115a44ec2210be1223e2db84830be52056014837b1ff2204677180688fbb187c34b83b68fab148c2ee47af8552057408a47ab85fa0d0a3b6c0f100420d323b5c4d30b1d1cae01480890e551da62a9850c8ecf0dec034475d88c60fba3acc337004606ea3abc18f03751d2e01183368e8f1b6c81786150d5e015c00383428e8b16442ee4743880203aa39dc6db1ebd1cce0a0817a8e63083c2ee472f88c617720dec18f03791b2e30c80568ae31b2c2b846dd8dba115a029c153025200ac029472d860a0ce2395c0670c520792394c1450bb90c2618583090b1d1c7e01e820f071601e238ec5b7090617ba38dc6d9092d0a4e2df828c85170a2c2c082928e2b01347f84341809a0d02389c04f1efd1c3602f8c448e1302541d84707846229b2381c0411df91bf60aa901a8df70e6c7d846f580b6223a379c02710291bae02081b480af012402b40598092016208ac05d0229071602681c480d7016c03541e580be079208bc05d022d046e02e811a868b013c1a2406780b6019a1b0c06106c10d0e02783428693013c1a44347809e0d1a08cc05d0231072e02681ca838f01340e340eb809603aa072c04b01c9039e02580e681d3012c074435f80c20d7a034c05b00d107a602f81e88dd31cec39746e78e761c1a368c73b0da11a3639d868c8dcb1cec37d46bb8e8e1aea00bc733002d1b5e39986d68cb71ccc32d46398e66)) (q (ReplayFast.packedGroup 6 0x258a4dec9bd139e11ac4e149bd88de11b44de500d889a0fb2805c439085a1efa804c7c308622aca5d2c06117492fce2c98bf28acf0d642b35007875e2b12571c3af15c540165dc8c109fff0f1c21f83ec9ff711dc2f1445b821a116a7fbc5271db53dee1e38f7a8da31b443704ff58a461d12593c46d164d226e0d381a511353dee21f8f7a9fe716f4260858e9fe316242bf8ff080df118c037832d072d342673c81d71a1124c615d89309fe307342804b2b88ee2caa457c1a3115d3fbe76b85c29a3b16ec2c748e38342238a63dc09718f52fd6022804107e52ef62908d1c9443149451048f9977a1b4a412c6d317ea1bfa40bc81711f2209240bc2b5057a205a764cec90b853f8e02283389fc314e42d085e298e7094c6394fdd86362d2276cc1a31db13f6622f84a2905323fc15f8828914706944514fd788de178a351c6a30e693f560638774905f0ad441742b7856e23ea7e9c5ad0bdd205e15d8816904b204c15b88249fa317bc29785189f9f166c2e24fcb8a5e158a33bc3130ced3476011801d1a3923e615c88f89f8f0aec40d48f9857e23e268ec315060e34727e0c33509b93efe01e80769f7b08c41094fb586363c2a7d9c3bd18e13ec611685629f5b0e142ee4fa58ba616dc2c74ec98e6e1b7c7644fa3983e3e7e15e8fe09eef0acc41349939eee264a593c46f164d288e5118c5e94b7118c1968a5a94470ad41578a229f3b0abc51a4a55886629542e44f9b97523e66092814e8f730ad43dc4f9788662b527c9c25304c13e461e680248c1f031c3074a83856a2a0a7c6c4670e893e2e2d282c90bc93e1e2cf85c49f03008400e80d69eff0c541b84a5588ce1cdc3638a5498e312cc2cd8c709efb11047bdc5b10831147e25985a10a3d302e36186fe943b166c50e8c0a9e6b3cd43a74ad188662b427bbc2bd056a212a4c9c8350572264a7bac7370b913d963878f618e46155a7afc5a10a6e178a590c4b11d852c6e590853716352b7e299853915bd3d6e299853916393bf621a8efc93b714cc29c89da98270ef46094f57879e163a596c47716592a3e1e780ed151d3d465a487369e83026c8284f318962078a512c01d037526364c682af056a28924c6c979055a263228fcf310a3d2c7e2988b1e8e931d242e3451f896614e428f4833908e20ca6fdcdfb15c53cde2998f38865f0cbc6dbc1b309b936be6d78db70bc236d279ac73918213cc63748710977f14dc5df433d867a132a793c43315b520ee41d897285eb0a7417a4f1d8b5a17ca782c433084e2ae277ec4270f7d3be60c681ba94bb297429c8a62905b20b4421c2bd055e210a416c97f056620b241fc2af057a20fa4f1c9db0a72278a423c2bd108d20ee15a82bd055e20ea64fc5990b3e25c24c2c981056620ba4b9c97305720ab44114833930a0acc4194973904a0acc4b94c5f931630ee1568974985f10cc21a879e983f209c1598974971716945c5453d808a14f245cc15d117113962d084e497ef025461d4bef85fe30ba23fc39d08fd01ae019806a97db013464f45678a66159a5efc15f17bd20562ca8c1e8ecf023c3b34707811e2052029c10500a509de29787068327064c13b481f8732207a5f1c46718bd2f8605a80ee8deb022437a475f80ba01845f78f0317da017c5f1822317c2089c5fb85830af61d7a775c387040e01e400e836a8e27138c389475f89c614043af4ee5880e2862762c3af092d129e0bc84a6979f031c5e74ec3834a132a75fc52f1d7b0b643144e6d803e00640dd4e478672319c19b427784ee07424abc18b03a10a6617582988e27255c38945ed8bda1222720c189039538e602080d89c4b11741f74e159bf62b842988ae69bf714dc2998adc9bef0c6c4644ca7817a0492625c4c10049184e2cc8612903f0bfc1ba835e901f312c0eb8ca6901702d47a948099012202c40981a5103d202e0d081a3105d2026404880f034e202a6eac01d060e30d26e6c0ad04f203ba346c5370bca1d3c34686e704da15b427346598cb2197a534c37b006a023c1cd82fd14d21eac3538fa90ce21b0418f8435076129a61bd8035011e10ac217831f14d20ec26e5c42b085e10c458a4c7198e217126cec4e3038d35f623183f29aab149c2c98d5188be3bd2309c6130bc531ee0c28c7a84ff09fc13a858e9a3b06d426e4ccf8f3a19d45e24ca783aa392264fc05f031217f23eac45f0fa9324e2c483f29923118c1e383f2991b16ec211406b83f601aa645c73d0b9131961c48c64990f06140e244e58a6e1392642c2650bb9320e0c4871499031d246084c7f8cb219ea63ec5250bb931ee0e9871498f3410c02a4c778a4a144a63acd1d06f2327a639c5c318e3180439a4c6f8d563ea47788faf001603921b1c18906c531b62c4857d083d31ae289851109721372633c46314e131961c585dc98c713542ee4c618b32178a62fc52b00e60e5a378c6f10b91317662e8ca9191e04ac6534c5d98ba324c0968cce98bb04c40948c9092af0054002895698b700bc7fc83210ce2185a62cc24f05f1315630a8f67068525664ac806898a714a477a4c518a521772627c0c707bd1d4e1298752989b0ff46ea4c4b9c8207647364c49834a2dfa623c1d303aa3412622cddb19de03fc70f4c4383ae04246cc4c41998e03f46574c3f9bce03fc7124753895e2e142d485e881d7072c7aa80ea87cf) (ReplayFast.packedGroup 6 0x11942ee80870c620ba41ae865718f1180e1b880dc836b288c2c9852100a611942ee8265036a0ba4175835d0c061614232813d09b20fca301c5170392054c13fc22d0c0506d62c9852108ca1774043836d00e605d65de8370827f24f41588a3880a7288c2908127036a05d42308467028e051409f80530cae2f1a029c5210a060b8426e84bb097a195c13f82f9043a113c1518db31c2239ec6858e3100a6394a32bc24f04260d8e11282f684ff0dbc0f6827f05d23ec213fc2e105ee157c10e827f054730bc15d907a84ff113c13f836316d6195c15188c5127936e63dc89c299ff29745f6c2af05622412151cbed0f720a8c4ba47b9855e0aec851892508da1ee25f6c2a3170d2dae7098d111d0238cc0298db88caf0a8c51d43639c1a33fc7348e291b56014e0ea805284ff39147218e5f1b3e38241b18e5682eb148428182e10aa6049c2c985dd0b06099431884dd16d6021c17482eb06ba145c7a2827f029607247f4815317da123c0ba86570cfe31e40f7824298f3089463c4bed8af6161481186471e762c3213fcb6b010e04944a78f0900e607b463c41b5944614842c9803d04fe11840bc907f09b209945f6829d1752007c0da824f05ae0bda0f2c51503c909fe26c85210b26140c13f81470bba16142bd844f1752191c01080ad161a402e1a7841e84ff288c2c990a717da175c23381452016093c62c82f709a609fc14e4bed9fbe00f417085210aa6164c2ee863b04ca01543168037215606d40f78073049e0db41ae8087010208a417582ff0c66052c7a28125048602745f6867aa15718b41708127129e052c0e482eb053a038c1318fe4a1530dc404350a7944614842c985850af217740a2900b18b2402c12782f705ae0a72805c03d00f1251e078829091ab30f446a47b38f660ad43cb4945928e14e44a24fe585523f921b1c0a106c540261138562938f3f2c76849c3938611b429c89c69a0327ec4ff8433140d1d062cc87411e551f9e3f38db899d316f484f858e987b34046748c3d1c7d291e8059008936326c41578a4693bf0a44477c0b90b1d23164ef81a111de077c46249df9312077c4ef50a588ce2fca84fc259213d428e49585391259428620784050b1d42561578926a0f741ec58b4d01a12a340284fc25b0049427684e87bd08722a8a84ec43708661f0a84dc2a104c9426623285210b260a8464250979cf6394c0ea8d0a962f2c5c5564a5d94ba297a84ac1d903a633ca849c4651d96009406683ee918f0abc4634f9794722bb615789a68fc72bb47cb87e2a1071fb415a8c2ea073274c4e6846d21053bf621989e88fdb2a0453a843314f11f9e6fa80fb1a211f963f287ed08ee1f9a3f8cefd20711fae3f8846b0fd534067358c3d1a01424612e8308a11f010c06b508d80e62fc2845c5b3210942262308744a10f02c4059858ea10b096c146439588ce0e52841c9a90f72269a840c0b7083d3aa62e78ea89e6b401c54947b99e6a31823d0c7b90f410bc614e82f0a0ff11842ee47b594ea10a453a84370f6941f655687cd08562ae283dc935086e1e3a55bcaa908522ada83ccaa108522ac283bc0ef083d24c615a8930a0eb077483a4ec786b23b1a83ac3570a39397e7228e5f0a2a3992839c30506a141c625885189e1f11dc7874bb98a662ee47954f0f87863c3a82bc31b15353d862418c248d9f120c367888e98071be47b046cf88c211045fe8299094911662d59056821b0eec2d580e108b2100c08686cf02961b1c601506f88d2129a836c6350d7d415e25881a704a6415a835c93f057626a2834c31b1525419e23283eea0cb0b041794fe581423f92831c24d05f1312e2dd858f097f12fc6255061864a0fca76cc4b11db11d262cc87489917322c265505f84a61694374505d8a460e5a0fcc53303f1416e4db83b0a0b31a6c3104c8b8d52322a368c6d10b913d2e04d85551e9531ce2cf8c729daf170c368ced717b111662d580e10da2116236ec6dd0ded2fe65fc8720a0af180437b8bd8a0ab121478e46e5821a052a0fcc1a317b21b940fc4fc3887e29c22f1c5330bc622be7e18bd89147228c15d88ae9147228c4874ff588ce3fd219ec4651ffd07e6258855903e607e419e89dca0a703ec6f747e588da11bc3f249dd8962146a4edc9db0a6227723c2c1a30f09413e25985a90a6241360e184e68da31b4420146778cee0dc2371c6e30a31412601183d0a08f267c15a8a7a856f0adc498898a856f0ad415b42738b5a09ca822c31106a9410e18d8bab1816133a412c31b10494106244841ca07f052c0a6903d8076035a81cca9f085e1ef281bcab308561f0a81ac52f08d23f4a819c31306dd40c611385f5927612142fa502d817203ca376c6ed092d40ae11b8558a0530c6463550278a664012812c35706320e32364c6e10d922eaa555c3af1555408601f814e9e230f0c2358f10a03f11a428c852f1fa540762cf896a8bdf14bc2f7501b8bf21a74190501989ba176c80bc079029d3b4e1de8ed2a0270ebc808c5330aad403e00d802306692e7e2c984b9173d2c5e58b87cc9e0b16942f24b17886a2b4a3f1cb1708721f8a346c5a50d19372e129859f04d92c565a083bd162930be4ce8c2f132d2c368078f0520161f846e58b0ca01f2a8c569842915650a2e078828a93c310e43cb49c9875e26524e1c9e108da27224b1c59f0b3a))) (q (q (ReplayFast.packedGroup 6 0x1f963f287eb0ff1408e2de8294915f22bc5b950098b5241327dec1dd1f7923862ca88e0a00b101c32542918b2a0a444ef881501e13aa67548eb896932d245334fd189620d6436986dd0dee11a43528fd08e97006c3a54ffd8a5208627e6c46306560fb27cdc4691ef509b60e1826c98ff175410982cc8357024c0c3802d03e2076411f8c7f03553dbe0c589f698c311b46304d6d88ca35b235ac2ff06c21ad41904f65925223dc0d288949eaf42a418380869e9b010c78046dd877a12c418d84c906b21b727a3cbe508ba10f479dc04307d9146e299851a9e7311941f94d59826204a46ac471387521c4a799c08900ad363623183f497ef34c46c6812b1b2125a65fb855a922f3ccc4b481a1122d3cce0d281a311e93c8e0168ff89bdf3c8c08580ff1bdd3c8e7998cc698873c8c0858c429e6704046824f2399de04046614ed1803e0342763c0a701c93ade0c789f691cf11744734eaf814e045a753c697076105c60aa80ff02e13a3e7fe823e9d0317042894e6589da163a72fc121039139360148ff89c77006471d492f855e24ba2a1c18703e2150a71dc021066d38c60118021212138a602f81f11e991a560c281c68c571a54315485390ba214c2368850977f02d40784727861a0d5238ac00f002a1c5229bc537177e08ec3934e1787560e7c24b4e13809601341384e118a4a084a706c0ad01e537ce3638bce9bab0e641d94d798a66300c5ec4d738a6623e483883750aad35b676583ec88f711ec17247518d661d425f6c3cf083d1ade25886a90d6e2fb426541e78a66079c17b8231200935ae7b2851899ff1be436384cf04be0f72305c5a50c163c8a23cc09b08f1338e024903a832b06540e8486b89ee3b7a141c11710d63fe20c9c19306aa4114011828303a131e61d0830106851d0e0b1874298df0b6414e4c4381fe376a609c09300ad21e62d1860b0bcd0f1604f83c5080509b612b826c82e302440b888791ff12eb62198bac97ef2edc2e24b858df21c3c5c28bed93ba06740ee8212970f0e6c5fb42d582ba0b524a9c0f912a50e56039839496c7174c5f9432f8a560cba537c52714dd01ae046806a8e670bac3994b5d815a03c2433c45d10cd0c4e1898dd4859f055c1674b41809631ba1c8c1d518850e3e1c885db071d254e0aa8bbc8dfb00bc7fc400381fe2fdc77886fd0026000c4a9496d92da27c258ac0431e12034a2a7c5b50a9e17c2580c043066929861ba8e3a94bf0b6c52ec5f104420bca529cdb31a1603ec6f94a438492086251fc46d1e45286e076900a929703b41484115811a0452163c2c712e921ae7b68616827f0f2c0924053827e4264029472b86de021a0ffcf6f010d014e09f82a100a609948524053827e0a842908593190a04fc150886b03de014c290812708c2286c4a581ff043a0db4227872a94371484125472b8abe420c7488eaf1cf635cc6858eb70312145439549d3945a270e157899a8c2712f43094317879a0c5a4a5d0090429092e12582188d931b246094623855e249a0e0c35d0382188a4a2c2af148521ae09f82b68fc7178472647678b763d5a309c5211c19126624c8e8f1ada07dc7254499893207c40fd8d6a893335840fa8e44859b0d740438c790c61079e1608ed0827f014c09f817588c205e40da413f85c2014c29085530b2604fc23285dd02ea07bc1278f6b042a021c111822705860d5c7818fa7084204941ae80e30cba12241d4875f1f9a079c7c241758b26148423285dd0c4609341ae81c102ea021a0e0c225038207d402a42a5806a1d9a0fecc7906b904fe02985210b2604fc0fe85dd054a093c7b5808705863e6a152c44f049a191c1ae862320f607d402a818d03d907f6029852103fa093c10a82a3844e28820fec2a30a0614840fe42a3854a04fc09d8143024e0bbc17682a305c2077c7a3844f059a098c7088e911b663f9475342cd843a03bc6858e111cf63a446d98ea71be603ec16642a580a61484152824f06c70d8c10a42a5827e077c5d4813f03be014c092814883bf007c50d413f80a614842c98b6b027e177422786470c4618c483d81fb049a0d720dac86b029904fe0ef813b08ce14840298b6b054614845b5906b0a422dac3098503027e157c83281b4827f0db422781670a0606d43f1813f1e561cfc36c849908da178451682a51c2d1f8e5f687e28c27148428182ef03fb07f483585630a5e184c3dccbed170d184e3098ce31279184e309846d0f7225d41588902924f28bc2198a288fc728fc5298a5d1d8e297a12ac36f09760c1c26e41b5836a07f63f18c2f124e36e20dad06b03fa09545b18a61129606d44e9425599fe3ce20fec13f1e563ce439a8ecf1e6611b44e182bb1289077e02981fd0fc630bc2908b6b0a0635e46dc41b5962a2c045ae8b4103be09540da4db9857642526bccc2f124f1ee409f41fd80a607f42908b6b20d507f60fe855f045a0bda0fec44f0a42014c5b585031b7233fc7328d7903fa249c15789049b7304fc6dc82c1049a0bda6dccc811b723b42706c01b00463f026cac8c51b2a32ec07f8d8699c70aec81c4bbd813e03925b5c24f0431231628f8ccd020a374a28fc0f901f6338a0dac3590a3d014e51185930a42014c23285dd0b0606d4537836d010e23141758264918b288c2c9852108ca17742c184dd007e29bc4628c5900f1231651185930a42) (ReplayFast.packedGroup 6 0x39e0288d29013a0fdc2038bb501cd08e60288d29013a008410e821f043634c469c8d33069a0d3c1fb84df04720d067aa8e4085cb02ec05e8eee83d33f6c08dc26303a1014604e8021016a34ac02e90b300a2351c110822d044e08ac69a8d391a6634c433c82a9009a0d0408d8d3d215635141b88d3f17be0e8c7b1411b80a2351c1158d3109fe089c69982211a6a42bc087826301ea01446a3822b1a62089c69981890032088469a90af009a02d4695822d1a720aa433c80b72166017405c809d003e2e545c9847f03d2046c3268f3f0cea0b9438683a703de35140dc84170ed507a60288d47045634c41108d35009a19e485980b51a5601740f486b91f1d07a60288d47044208b405a82271a5634e469982a9003234d41158d31215e11fc0c48c8f0042007c7db86710e1a07a40f781b906e2131426c8d3f1a760c041ac802f064113fe0288d47045634c402680b51a56088469a8679216601740108f951f5e0e841d5434180a2351c05c80b7172a2e4c2744051a16602d4695805d017202dc5ca8b93068234d410e853d00a213fc27a8d3c89ff34c402683a91e0e3e3a028c53d0cbe0d0469a821d1a62013405a8d2b043e34e410d8d3305520624859805d09fe3e3c29d8d3d09c6367464780510f5914f605a8d2b068234d410f8d39043634cc154821d1a6206240108fb703d214541d5c3711a7d0d061a08d311a6e02dc05c801f0502429c0e84341a15e19e429e8d45075642cc02680b51a5601747d78fa9173607844488d3d09c636741a0801504c63f141a44891817202dc0108b9517263bba29ec53d0cf242cc02680b51a5601747d7802111e6224469e50b3816a34ac05c80b70042057c0ae8d451a7208b410f82291a8e323c69a8d31216634f43898d40a1672e545c98415216313d41aa50af83ae323a856c6b91a7942ae20a83549e0f3ee46a044ff816e02d41d583a9074a351469e8d3f1e0e1c9a27dc4fb09fe163a853cb93172a03d4732c5bb1cc93fc612c8ff11fe5429669c81611a5205747a78d2a9827075c60950a38122042c7fc5051843a34c27dcc095191d3d067fc800706892f165b88d3e8d330e746a0447f9a6634bc69a821103e2225204dc4df1a82088c699805f043a34d41158d470096026c1cf8555205e1a642a285df0bc212346a240eb9a8e15541cf809b09be0fdc23f8d29009605840088d31044634cc5e286910a8214547818d3e80230584025826700163ebc7ed8f950022072a005c00b001a03aa38cc229118234c223fc34b08fd1a562aa8f408cc714f46a34235874a08d2074cd2902b634ac26f83f70312350c0748d39043e34d41168d470b762e545c9841f06963c0c69f85150e3234bc0c7802501763bba074c16104ce072c3318ef101d2323a0e3c4df008a323c6978bb5012a3c8c30a8f73038e34cc1118d3103aa1a520e3cd2f09be07740e38d31043a34d410881f103b2225a477c0b711dd071e0c381d5038d3e160778d28913310546a24717824e047237dc05f1f5d1ac6016834688e303dc6944347812a015a0c5c1f103a60902007c8991a62062c04d86b10d7a1c5c7d486910752013c1db800f09be088c6998229178a34e40b08d2903a20a0469b400f87521bec8258347001e34fc23882991a89320e02f8c829183350444cc713191d224627183a91f523e541a280151b391c4e04d81d70e251c660e981f11f711ae61cd8d408cf3026c6a0453d873e3502000c001001a226228ecd29176a230214cc39b05321c5c3588fa90d7a0d1444884788533155404d839b0a8a177c14c83451f521b041db848f09110a6617d837083e70a6469b400f85fa34ec00782fb0aaa026c1cd804f205e2e6c82886990cea0dcc0f9854109c634c429e8d2f172e0c0e1118d3283e70c0417e8303002a003c04d839b009e0dfc35c86a50a3a07cc7c282ad199d0a665f08d2b02a6057407a8d2d053234e223fc39f069a0d3c1fb8415081a137c6a28d430bc205942a2847f0cf21c62277c2af0f3913a627784e8a13314a46354c178a46305a6eac54d0ac52c5e84e8b16962310dc21c8b109af7040c084810b1af5353e157891e9a9335240fb81f11a9d35266a481f51bb1206e2df841c8f231e446ea881b018e204a6eac0c3018a23fa3c8c7910ede03243c64bbb977636f26e2cdd51b8a0de46a04dd586f60dd469f46cb812a1b2c6ea5095828242425e5c0891795424601d80d8a0f70dd46ea85150d7e18d41b04e05808603626eac3751ba9362e04a83b7202a3fe24dbc9b707652d0631b8b4100260d0a434c77d10d2031c4184a6b877a29ac22b4b7996f22eaa24dc3af09350f6e1dd842907b535762308ef48dc70d6437184569ab714ac76d4bdd97ba362a64ccd5b1c0a04b46c74c97825a357264acc9720f632540f88c98a0f707d40fb8ce699f704ac0b94ce587d20ce264bcc9719ca07ec67d506596e20e4a826c0230042097281dc5250e8940e62328b629927118c1958c9314dd3fbe7f786d2982b0e5c1c9831906ae30525a1c529168536de29483311b6d1e9625e81b114dd1e563ca87a501921dca4a4c09f02c60392471c12710d922a645489d10346241244dc89b11c625224acc6110e150d6e1ad8c78894b05e425245e98bd2132234ecf670d3921b60478c7906ee256241ac0950df91fe62c985950e591fae43680c71069)) (q (ReplayFast.packedGroup 6 0x34e41168d471a8215541128d33000a19e400586150c3a3dcc33f8efb0482062c26f81ef1a5e3cf41aa400d800a02f2005c0051a82005469e8c8f0396003c69881d70016286469d4005802a34f464781cb001e34c40eb8679000a34e41128d33001a137c77d8f730c2a01442068d4301760162028cc8f0396003c69881d71a82005469e80051a720894699800d09be3bec7b98615001634ec0008d2902c635142088407038e03a2006c0051a72350400a8d3d191e072c0078d311dbe026a002c001002a34f40b08165023500066a080010396003c6988c8f03ae19e400280511a66015c69d802f0016338c30a800d1ee60714131822505c9015e00a8d3d060a01446998d41002a34f40e5834f044a0d3469c822701d501466a08001002a34f40e5800f1a62323c0eb86790092017c6418faf09be18640df800b805e0d1a000cd410396003c6988679191e075c073800100a234e41cf800a8003015c00a8d3d1dca101c69d8d41191e00bc04280151a7a072c0078d3103ae0e641a38d3f0c2a000439340e7802a34f400280f1082a015e34c8d44802b35040e5800f1a62323c3898d470472003c6988c8f03961c4c6a38015045a34e200ac00f1a62062402f839b191e072c0eb86790092001400a8faf0e8e3e541fb82cf038900561cd8c8f0396003c69881d7000a05846948015038a199c7b986151826001c07883f711b500560b081f2801f072c33c8c8f0456088c1148d471a6634e46a0839f0aaa039c69e80571a5e003c00a84df0a8a15042f085151a8a0a6469f4015991e072c33c822b1a8e088c69982291a7235040738d3d00ae34bc118839f00be34dc00a85cf0a1e1444290856281cf35041118d330456351c0e58679191e21ac27b8d3b16e205dc69f405780be012401681d903e2061c02b86150c3a17fc33f8b970f3a039c11f82c50a6a1b6a0e5cd3520a2350469a81e1073e072a0f0cd3503c20b4c6998d411f72323c02482d100be3ebc7ca8e4104c6001410f82e59a72099c7c242d185a234d2169c21b1a6907ce13181f31a510b4610f90a4859f098c133847083c3350410d81e083d312443ee834683c33ee41108d47043a34c42718d3d09be2dc469f8c8f1a6605dc0dfcedf1a7505de28a83a5005e371417f86b520f613143b4411b913234a2073c1f1048102f600280f0817710940028bb51ea634da000c1d70cf2012426f80010db60e7c2788d46813734ec01781d701ce1b2c5e240519a52058428e40159a8608a44ab8d39050234a45da83fd02c22d02008c305121500160028d3d0d72026c00a8d31000a34f40288d291e0e02ec6a384e3002234e410f87191a6902ee04d80151a620144694809d045a089c69c8d3302c2099c445409b9e0e001469e80511a520ff46a183f70236351404d8155053634b204dc0151a62001469e809b1a72087c1168d351182351a04dc0511a52005469882670042026c03083aa8137026c69a80151a620144694804b1f5e3e5405d8d47044e34cc857810e817700144608d3c8137005469880051a7a0144694804b0442086c6a38d3309c6017c0df8e40802b05dc0288d29045234e40b080151a5602f405d8b951726399404d4177823635141118d3300be087469a867900a234a402582291a72058436d865117360b4404e801f03c234b417381e902c20fdc242848d091e177c0bb80e105a507860288d29023635140028d3d03c20fdc1fe8d430537127c24241e1843a34d433c80511a5208a469c8161044634cc02f809d003e07a208dc11b1a6208a469c80051a7a02740288d2903c21d0c545811b1a62058c0258f070df60c0a0f0c11b1a62098c0288d2902c6001423480151a5602f400f81d1191a026a08dc11b1a6a001469e81e11a8e138c0028d3d00a234a404e821b043e34cc69c826706821d0a0f0c11b044234d208dcc8f0cf201446948163000a34f420081d70236138c6a381e100be08e61138d3283c3014469481631a6e001469e8401013a18dc7ed80ff176a098c1338d2d1a720bac14d411b8d5a1c541a44015823600540e5c2211a8d046e69a8679002a351c08d8d3100a234a40028d3d045a089c69c8d3304ce1ae41674015823634c40028d3d0396046c69880511a52087c69c82671e0e00520e5c8c11a6900560028d3d07520144694815b00ba012c81786af1736078408d8d3109c6072c00a83448237046c33c82e4823708e41da801f044608a410e8d331a7234d408d82ce876b00148564239845208e2172c21d1a6908e626f8d3909e608e2167c0051a7a0144694805d02b602747ed83fd1a8610046a2804b17360b447c78f6d0f5e0aa43378127059e0b841da8d2c8473001469e8d4707520144694815b00ba012c04e8021043a34d433c82231f1e2e6c8178d331eda1a4435782a906e234fc180851517be0d242a38d4507ee23aa002c0511a5200845ca8b93000a056c1728d2a800b0144694800508fe34c41338d39191e08e429d84df043e089469a8d330cf2075c641447f89ee14ea11cc53b09e2198a073c555001708b46a340059a82323c00282391a690016010834d00163514203805101ce190c7788bb503c2186c23f80051a61002e7dc8021069e137c1a683cf07ee0144694809d172a2e4c0b1839d1fb601740058d2b1a6202ec27d447f8cf21bf44358d3a800b075c60980050389) (ReplayFast.packedGroup 6 0x3e2412cadb1e4e10a4565871d156903e61198a31145228b451c831b077a28d41ac80f9146615246128cd508d22eac78b845681f30c6c07c8a2b0b6e17ba119cc9b104a34544e18825191e08cc6898cb31a292a8e5558aa2846720941198d14991f20946478d15946a28c45148a2d1a270c6c1ac86dd206a2db2412cc9b104a33222f7c359063617ba412c8251386142c4128c8f055e0c6c2da8fd1134517be36e85ef16d9209651a8a31145a28e41ac831b077a2db4412852f19a933ee297871c99cb007c8244cd79fba3dd266aca29124e10a438e8a2a999328a4659c2af132d24de1588936995f32bc5134cb1855a29da657c2ad14e529d61568a7494f70ab453d4c9b944e0abc4ca4c999462323e157899e926724cc15d8994959303245648000936b2ab482b8ada92ff26d44bf4c8d83c622ca641c13702f531b684880251d96315619285e091df23bc07842e785ce326a3a7d05f0e9d312617e831e983b11a42524c179d8a07142f7c4690bdd304e7318d2503aa3a22346c1c30d19300e6d18caf03aa3662600c23712d12fe68298dac97bf33140e98cc297bb04240818d80978b072c6f7810b0202310c0e98cc4976b07546ee41fb992a126408181fa976314a44704bad81c2374a08bc073022d2e6e2949088972f01fc7fc4b9587d2423a308c5af0ba112de22e84a284d7184413544b5896a12da5c9c1d919ed28de0219020938b289c1d78a36915311941fa489b8a9a221616d893a90eb226c454412982522f72438c87510e211dc44249bf8a2a3a4a094cc99026204a46ab49bd937a26fc4e245d98bb2128a5b5c2af12412d661578998969314cc5844b4180be016c0308d6894d70d645354b2b9d960fca1d4c2fd07511a4e1fe83fb1d390ea602783a91f550b560ae82d505521a4c7b6811886bf16741af42e598020b946a9837b1bf92ca622084a2959338e470284dc9573169c62443898712284a54fc03d03752a2e1f480d493ab0fec37249bf93aa11dc4df4a6f96562d62529c46d08d62aea4efc3750a3126e62cd8fee8eab0aec3aa4695873e1a524dac3f7148e2b4c21787cc92ff291c55c495985a214024a1cfcd0b1229ba479c797133a10d44cb48eb875e156a46dc4b32011232e65981031b0923060808ca481b3008400e80d8817f162c2c480ed017d22f61a78c6c9133011426c872c9123061c0c28e688fd70f1c5ba47e18d8e3c7a3cfc79f0fd6031406189b88f3f1f843c080c90f3d222e13c841e90f32a5421a87ba908302dc07b482b908225ec159882a90830af415788408e5f1654397408b82a6022a321c5a10c8521ae2d18fd688f30e7c23c411582ba045233cc45d0cf121a61cd87aa8fe3080c79247dd88c641820e0cf6b03811ebe0448e4c8f3b093c708479b80523cca3b5c52516d51da60a081e08e8f0f1c7a3410d8856043232bc5250cad1d0e12d89de849714941254741873e3d2a393c5211f811c662d18f0e8e2b0b6c8184235809a08d228fc0fd0a3d18ae315907c8e2709647f9430f860a0c3c1f9470d95622b242378abc8727192c1c946fd80823ca2045c08b19f51b960ad8ec68d9700fc1838383066d1ae606780cd097d03e6257842901f11ad618d843316911ab67a885c88c9b10fc185866c8c73149447044b7895e12dc80d45fb8a923af22e3c0e10d31100e2e988e087b71494127834916d503e63268f0a81970eec2ce84330b8e2eb439b87350e7e1b1c36686d907b63c2c20183c5092e00dc0aa80f90196026431c85fa8d330b2c12b88788d2307340cd467988860fba33ac44301e202b405c8e248cdf118478a466781821b92331c64b0a7d197e070842b1b0d129623084a48ca30c6c7da864d981613220c8c19109a627da321c4b30a72139a31bc53318061b4a2abcbf90aad18ae3158431086e2a7a315c7bd08521efa313c7f1206e2a8a2f0c46307d9151e1f482d28a8b010c67241fb83f635246a645418972347229ed04d062114d620f80ad20ed147647d84ff855e2472279c1c301c209c2238c29708e1138e7118ddf01fe33ca23fc4d50a1911c616c8a5c86170f1c53883ed00860cdc010830b060e0c1420f8f5301de37340438814882b095c80143b58e4a1b9c80443ab806a0c7c3158068874b031c4a1435f885a3b5a1a4c1b7037614947f5434188122efa196c2af11790c5651b82af1349000e1cd80028607102407a42e79a2a0ddc68942e5980237e2169c0431f020ce20fdc0631a92375c0fd8dea85a30c441a642cf932a0b1618d89968533233c6fb88ca851b21a414680c501921e6a146c7db018626d2136c3a3176109061a3839b18a908fe0a6803b029508e6020803d029d07ce0598f9083e309b44ac900883c300ec03b41cb8396078466b81d51c4107860ec81d319a9072e70d8cd303ae38620e3c525182d07161d78556837f0c541b7418b8df21a0c60e84ca82ef0c6c264411b865a35f208bc52b043103ae183837081d3117425540e785b2223a05ec021003a034205dcb2908de2cea04dca530136360c0848cc88137040c07e8cb0812f093c17940858a52137202bc2cb04ae0384218874080a311948064015856225fa007c52b211900362c5857d0519002e04b8fae800b0e74047837708a6045c3278f3f04d2189c1af800700d1000600a8d3d191e072c0078d3103ae00040068d2902c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2996011801d037122961e38422912b29bc59c489391260abc15d889491272294158889287df16542c785d707dd070606e81c0946316547658ce8938711942c486b907dd263e06181691b25251e1098a9f0429249e07680d092273cec1f747ed8b3211b478647eb855e299215cc2b9057a263a3e2c743128d1efe1e68c4a8f4f2a8c54847a380da0cda22dc3af152d105602b8f9684df10f43f5405780ae1e8c159841500af288c22d805704de1d2421c87a708722a823a4c7ed145d09be4f08f2b0e6a3b3c137874905961fb451f89c28e9327845188a350962166456c426f84de2792305c2b1122509be4ff8f2b0e6a3b3c4fe8c61056214bc510891280af288c22d892713ba2784137805707ff1094337426f8b3e05e416082cb0eca28c43058a3480af3cac39a86890b3e1d2423484a5087a2acc12b826f0f8a015c3e487bf0f2e12c41ff8c7280af015c5ac47c58f8a015c55a4ab38f4e28ac5e88a3784a625d2493ca2308b627744f0892702f2118451b8425095528de8378b8a924f05e407c892705821d940ba4927924e41bc3a449e181f2303a38cc70d08da11dc559460b923a3b64459414d80e6119c0a6445b88b63e5a263c0e108ee182a22dcfa313ba03e4511845b055e26a44d282cb098e109460e89e11339131e1658c2488b717bc4ee845b01f228c44ba8a3b098e109438c8753946e01cc56e44c798221cfc36c87350d9a28b4263871981821d4c2b244c7898e28bc5f28a2b0e321e9a263c46d16a2125c0b38b891389116e7cb80f91446116c23882af135226944ae82cb098e309679b89a2898f109460e8c2e88b717bc07c8a31145227944ba8a3b0b4a0af41298c11107a1cdc39a8a2d0dbe0ef43008cff098e0c6418d818b144e030422d4927884a249c51d8c1d983a320222dc46708b503fe6fa8d1101fe38ca2aecee90ba61d142ae8f19184d2ebe5d7880c913f0f0c44f4baf857a229a55bc19903d90ab615d891281f32adc22b82ad156e03e42e9863908e12b666468974956f105415680f90ba618e40ba49dd92ba20de15789e487c320dc15e895c855b0f8415982ac87c30f843d1c47110791a9637b86a513b911661e38c4a87c3174c51180f908ca16542ee851307c21ba43d1850d1e5e3ba40db845915ba3d7428e8ab7154a2b5c6218ad915db0bac2a74add88ca0fbc1e58f9888b306dc232838b067a22a41f68e0d0a3a3dc41dc8459156e2b5c56dcc4315b32afc70f81031b9d2b5e0d081a3133d2afe6218cd29563033409247a381f2288c2898443087e2ac222cc7c50f2e1efc3d187c908b21e3a55bc2b111650f8607c8a230a2616b41f0866f08ca2ada530ca610206040466f8cdd06ea3382530ca6101fe345c69083751a3d298671a8a611c6d0f8607c8abf07c203342328ad7024a053256bc0f9157e144c1f080cf1446174c23285950bba2e342e782f887c303e428985ad08ca288c326817907c23ba4175905487c3288c28985ad01f2119455f85d30b2a17741f08a5f0ed216b42e982eb05de3adc78d8227042214b2173c2e718ea0dd41bd8c9c957f03e4511851308ca28dc22185ad156f1934558c2db20a92a963d38aa1855e1e5a44bc897114d28de23283ef07ea0f2c1e48125146d233e24285f2919b0bdc63782f89193233c46488d31596233253ec2af0e71225e0d38896946f28dc19b45e98bd222ca4acc5890b1a256253dc25314eb0af441b4a6781923f5252ac2bd109926e64dc82bd140f0afc47d49b98eaa209a4c6c85b057a269a49cc7052011032606480c50f2d24d64d08857857a215a412c31b10991fb6157899c8f6b14ac77a4753834a22ca0bbc56b02ed1ce615d891c8dd314ac3a246e3886e335a370c1a50ea51b7611382250be1116e0398395029e0d5c22d40f981f217be22b81748bd30abc4534519855e257222bc2b1055e23ea0bac91d057625d207cc1750b2203e42e98d5b08ae11c61578f7688af174c2c88d5b082b20f4156c2bd12e905d66648a2301f20ab457680f914460ab4157899b05660abc15880f9077a23ec413852b00e605d452a899c855b28e451683bd12ea0aec15e891d107a14ac0398a5502ea28ba119c52b00e6085a07ccc9b199203e411984150b5a146423882ad0bd20c6c4fe85071582115c1dd889b156117a618d8d1311a617a450282971e5e0b6421280972086068c49c45e9877a115c2838adc8a332afc5188ad9077a0d642f484690bde12cc28c86e31d7e28022f7c50715ad17a6612856915ae280428cc4b30a31105665784151319146612b85a90dd2227c388901e882b03e482382ad1962344c5d742ad945a344c51a40f9993608cc07c82ad082a143c2a48ebd0a322b0c5508ac720d227f425882570b3e1ad42f48abd07763d8455845198a9214641588a211269146628c85491d7a16d42f78a050b3e1ad45678f61156e288482189390346234a28ccae509620ef418d86d30bde1bdc2cb85b90c02095c5034457895e095c2d485e8882b2afc5528adb077a2b641ac841515ae15246128ebd104a11a450084570dc21ce47664415877a2b6c259859b0a3214bc75e882514021054533451986b21b8c28c84690e2215a4374825714010ab607c8cb101f208cc53d8a750f6a309423482ad0dba29fa3dac31b055a2a0453f8a7d13721fb43da8cfb15970d645b64a7b94f6) (ReplayFast.packedGroup 6 0x167c41489a5164e300447d4829825e288c2e0829d14da087c7d047758a52268c2c9817920fe357412a8775010e1714160873501023b3c4d5835916e626ba40ec8fd056225da333ced30cce3c7a3bac9cb03ce273a3aac1e71351183e290812f1446164c2e085ef0ed6014c2e987290cad005600a8904857f327c4b885c3176e404a097c83b105204bc30982bf1026229c127850303a2170441742bf907620a409782bd0a06184c0e885c10eaa093c417880c825f0f8409782bd1052213c097859f057a21443078774825f04bc41382bf05661704635852911ed04be40e859f104e0c644ca85c50e6e268c36f86c713360ef4769812f07b9207641489968ab7313c2ad47718ee20af415d8bab103921664b3896f12be25ac4d1886312c9210e509876917ed20a62e0883b137220a43ce8223175e093c4174829949229d45248a550b3e171439b86bb137214a4524882910860af442c83af12d317044b44a4992ba20a45d7883b137217042cf85c50e6e1aec52489950a5217044d28b2712d325a4118821900c640a41c04a498f3a093c111882f853a30f2414c593137214a45bb82550b06021450980810cc208623b7c76f086e1dc641788288edf1dc415e82bb0edd1dc63c682bf0ee128762df858f083e09f404349f19426290a4f5caaf086e1f3a45dc5210a2113a62e984e8916f2984172419b8336163a3f7c2371c95066e0cd8eca8faf1fbc1ac87d6916b203c67a81d31a051a963528bd890df08e480b46ef8dde1c8c60b4209807a08220b7c9eb13ce05bc43789f090cb219452448638966218a432ca4b149a1a8c4f446b5916e22ec35a88b48a9f0b6c2a748638a620d641d78d6a87770eec43183c310c91a8e7c386a3209d24e62588b85127121be1ac8a1c87770ef41dd886e819711ac065489f86b211ac44f48838ed212aa0f9c02503e602b420e47b797562bc2273c4af09cd05be77e89ec82d305a43db816f1105212e7f08539170a1d323dbc7b702d2212a572cae515360d645634b05960a042c0808cca960b336c0818dd092ff2eec17380fb05c921561f4897e8f032d24582416d82da1e02412c84f104a21524bfc0d917f1228621288a112fd132e5c184ca8fef1fdc7ad8b1a950f122420d47f7964a2c7c59140bb81762d7a0b4c16b02d22a1a0b6c7f702da1eda5a3cbe7168d2cde0708e0288473d742448422817702ec5a6846b166d2d7e05d8b5e86230c4420f4017802e3012659c1790a2e32c450b827f06b932c60a9815503923d3c31742c39e060b0c83b4c5d87d22c52094c12918b930fe62281d5187d32be2dd8eff0a6932760e1877c8f7f1d9c3df8024977737145dd8dba9937089463f4c979956074c6564c8f80420ce2646c3ed0bb61372574ce0101f63722569cae915360ebc5694c75828a0bda49dcbfb0c651f2e3e587bb075e1f0a094c12903aa24ea637c045066d2b7e56f8c6e98e7345c650837b1a41311e73d81031bbd303610e822905ed2e4e5c98c4719de075c7254b939cde2e4c7214bf980860ce256ace631d46076469249bf937e075c5fc49bf9b4e03ec6f341f79c7e35940fb8e66802f26fc0eb8016937f3a344df8e968e33087411482f28e1b1c643868a5315a92bae6068bd895bf385456f45578a66155a56fcadf15d507360e6829098df37ec57343b5876a0712595ca57213e20523d2cc930656118c2938397007a2cac3d2807498c31be438786d3204a41c225fcba1097e33a2621c0f9135130be1ba837b1ae907a61ce81e8888b111473d4bf789ba16241f84a458ad60f720bbc17719fd156e1d781c509363b142ad8e1702b23cb23bcc4b111f229145ec4515896614e480440179a0e343c28a8cfc8017005c005477785963cda214c77708521de2596c7f5075e1f4a593c9c913392c462308bd095eb033c0668a5695e70af44044ad9856a30ea537c5310389299e0648a67104d29160ce83190729281e2e986388fa31f445798f1115e9210625c8a6e8007024400143e387c62b623eec287108116a61e487dc83e316a40f8431380420c4a326c5b10c99256e281909883d302540f4400582be00121cac23320ea0e523d4c7a9085228aa3d4c7a908622912494ceb91d32155475d433b80860cea47fc58f06120f8c580488f80420d2c4944849909223fc158897890930aec5b54209841201e21e5c0f31c1a0f2c71244a98906223c17584a8904742042c74813940e204c1588822905f0af47e342b9857220bc4244895964e225249dcbf71ab2325c70349118a9a24ea05dc0bb08da2cb23eccb110fb1182e30589110576256a613c02112530f3483b4907925226041588906984b40e40294c1d855e28ca551caa304252f465b18052971724ac4844b598bba2d4614e826493e714ac474492f853a29b2486c92f1219261e4b782af13e5243648682b1130d11662ca845895bb1704841481780a6205a02bc5c100ad29ae0638a6a92530abc15d89289567088c5594ad1807a01040a84629879e286a16ec2dd0a9a18a2518c3291461242648482b1130524ae15d82af12551f7e5688b1308721f7a4d5c9ab13460d644e5492f857624ba56cc0b3211d28c625c833114612ad650d80d0838307040434ab3843a084a50dc5bf14352a8e7df8214954316fc1e383ee953f0cc452b4a6f897622f2429c2bd10a51f663f984330fb1)) (q (ReplayFast.packedGroup 6 0x3348498a5702dd06be03189b90b82093c2948c6b14260a4209fc3c70652286c03ec33106522caa031c033084a164c2e0806300fa119409f852904260864111823f148e29c40a08255057e06ba11fc529047e084a09fc4650066109400585c1027e291c4508a7106620ca40668b2b0baa090a09fc13f035d01f603185c1137214a410c807d1426256a031c0330b82097c03185290432084c2e082a3142631aa031c0330b82018c12fcb17084a285c25282c108d232044f540638ede00ce005803300c6088475e416f833e1442031c03302de018c23285930bde14a42ee8255010e0ba413240638b8205bc029803304620dfc2948c6b06323c241df8a4300c6097c607431d9156268a12fcf2b0e6e1aec363825f17720c721dfc46102f20e06092903e86ff17040b78053006608c4486906b17720df643189a2852314a4521416f93720924019c00b0b2600cc25c85bd02de17bc294821304320214036819b0652088c84f8c2b057e0df4132829086fb0bac0438bb0857f119426f85dd06ba18c404085170c6619040308cb1073231ea11fc225142d066e2de8335060a088c1138500827f11942de84b90b263e840bc8a1704ea09ec11282bf0baa066c5cf813f047d05be01984b9137214a40b78218857f164c2ee824384aa0b320cfc2590d21065e2de8225044607b41138ab7032e3fc4811841312b100ce0cf85c1006606be6128510833f00cc2e085ef00fb067c03e41ab803601da0cfc5290432164c5bb858302df284c04240bf878e29c448980bd1569024e39e860d033e2432019c0330016170428882dd00a5011e842828a8067011c2e0803300fb14440be86568067170428885c1008e113c30981ed05c2154c03d80d5098a12643c880011b3e36ac6d68033030e0234121867d0cf6196c7db84ef035d011e2e0804716221442023c5c1117617040238213044e158c288404782de002c26e84bd03da0354023801900fa024c09080be808f05bc06a84dd097612f403d8047004905be28d85c1162214844f88c07162a05bc80781ed01270b842e0844b012505be00585c101ce014c509876b0b82002c0738053063241ac79587370d8e1dc4409409389321e446d68cbb1b3e36ac04981d903560abc2a1412f85b216e452e400b825e1704005837d0a5211942c98b588017002c09785c1144620a4307837d057e261c1bf8859055e05bc4f7437f8ba614a42c985b512b638c4521806d06690afe00588290b82340400588290c1e25b44c3837d0a5204bc51182e1024e170481485c90e6e1cf439f86c70c1a1b6415f82af13d21d844f389ed0ec6156a15fc95f057e259a1bec60b0017002c2f4431d93460c741578a40863b154c1c08ae3159d097e3ef87b706fe0e0412f83591e6a2cfa12fcae316c1067e0cf82af057636e4495892d14de247a0cfc9a3002a207453789088017167c0978775001620a40cf831d0a5209542e287350d12097a18ec2bb1b7210e43c7419f905204bc00587150eea167c2e187350d12067c294825504bf23f45d8419f8b3e170c39f86d90e7a183415d890d173236e4351819f120a353a0cfc59f0b861cf430688a712821ddc48f400b8eea167c0978593086614a412a800b0b8a1cd434488fd20fe188a005c4330e2a1dd41ec80850972002c15788648017167c2e187370eea094c21983d9010a12b480184b90b2614a412a812f0e6a1a2447e866720fe0ef41ef800b15f21a8c57b400b87820efc2cf82530b861cd43448e130e7e1b6439e860d0e6e1b1c35d86830b82097c18e83d504c2067c24d88eb038a3b141be81591c2e002a1efcb3d0d462cea12fc3df04be0a7472743d98cce04bc21985290b261dd412a859f0b861cd434488fd20fe1cdc35d871507b20abc2b58a3c87b3288c1ec83190cce167c2e187370d8e2eac36f8af90d46153c57b46df8632167c2e187370d8e2eac1ec8667025e10cc29485930eea095439a868911fa41fc39f86d90e7a183436f85b5182e2af236fc7150a350f66333812f086614a42c9877504aa167c2e187350d1223f483f87150b861cdc35d852907b22a442b5c7a712d1146e2e0851087b30c642e187370e1e1b1c29483d9175615ac36f8af915fa2ee47de851a8dbf0c642e187370d8e2eac35d852912d2401c55e4667825e288c21985290b261dd412a859f0b861cd434488fd20fe1cdc36387150dbe199c18c80850afa1b7412482128dbf167c2e1873704a61b7c18c8085095a12e43f690028dbf167c2e187370d8e1b7c3db47ed8b3e170c39e86b312420ef459287ed15e124865a98b4f0a2a2d2a3dbc7b715f51b7e2cf85c30e6e1b1c36f87ed17562b123f6cb13161e2aac3f648fd810e0b046e5826517f6306c1ae4667855e199a36fcb5317562c92333ca5917562932219c7750cce1b7c15782bb1b72248421988fc8dbf1c544864667825e288c3ba82bb02f211841ff859f0b861cdc36386df17322dac6a78667124b0abc49248fd8b3e2e6435185c30e7a1cfc30686d911fa353c6dc8905925616d460b48fd8b3e170c6a7873d0c1a36e4453d01320d51c5609785c1184a04bc2e088a71622288c3ce871500a5229e2818775114e094c15d82af125624947d98920914f1dd4431c2bb173120be2e08b108eeb26542cf860f025e288c4178775134a171439b86bb0a522c9c4b4482f8c1e) (ReplayFast.packedGroup 6 0x3de31982650b0615ec2e9802108422b7c26f8501067e0d2c186865d010e037416f8225024a0bac07b835d00aa1e2411a42a78f1e174c01080230a36105428381d10c661ec41538a01116228145048a030a721684210855f044e0d74092805503a607241558b7f15d611544fe42a78046074431987b10ba600843db8ae10596038c112812500aa0a9c0e447b78f62174c0e188d311ae14e41658c69045a038a3d8c9e51166070c519451b8bae14245638bd110b6146c72f478f8b822d423c6cf9d13451e162c985d31fed1e0e2e885af0a191dde232864c8e5f0f1c21f85b1067a419c1948713869e14d233bc7291dc104be14b812e8a9726641578a2a87ff141407c41af835e09bc4f542c78b8a30442cd8ae083670b1c4c541b1836606c401243a9953a27e41658a26839f30744d0405f80be0ea20dcc1d3190d065e2c784d31cd901be1df85bd001d0056022803f1511003e2a584c5001e288c00a8a21036d003e1ff806f14b613141df81970e5e073c00781b901ba0b320e7c1cf1e06131428082270abe0dc46048a650c62067e3078896832f1654011871306e2021c0078225033d01be2ca84c50b0a16341df86770a4601bc76585850b2a003c0cb819f836e067a349c693112a2cca216c42d1d911dd6325907307190f5622f852307aa158a352c5930d491dce3b0906d103d1dc63a58ba28edf13c41a94763a10e2ea23b0c39906ea1c220c7cce5031d1c56398886e8d2722545a343f99d461a4c6f883f91bd91a8e35187150ec2074c45a83fd19891d8667583fd19851c5640781d903ae31321c8c1090722040c6bf451f9b2a35ec38a851f020e330238acd7b118232a2351c6a307fa37645da8cc681ff2c1407f46df978a2e4a364c0f3205a0064010855a8d7732743b946b78fce232c08480fd19951ad6111821d04211ab600c8c8e8d4b149c76a46a3916a392234ec22904563c6a348c1c301c235fa2d9c5b30ba119f6540885b0f9a263c4d340478b720b64023402d992600b22b2c57f0ac919ee73a83a71cf9199e2948a888cb70bb4551425f8b7e427c12f8024866314a40d9833118d5196629484bd0362137232bc0bd186118a62368f211e3d15ae2df856a892f125c5be8f5e80c72a7c0314623929e40fa0fec1fd0c61184e5f1800f06320d5c364460f834a068c47d459f890e19220d3c1a70f0606943c64577822227322b5c25b12950a2e845828a8acb16242c687c48ab71d7419b83f08a932a5c18d8aa68a8730e41f6451b822228e20d3c1a70f0913be34e8c48894b113c58b8c5689332fbc838443987be1bf2219c22518110ffe291857685eb170417a43df804628920a5cfe91016052a1ecc19d1f250f562978c6087830a7404b43bf898a015a1bfc1e115110d7e18d83dc865b25544d9431d802a20ea15fc87f057a2742151c0210c51067e260819e84ab0f2462a42439e0603720eec5b514bd06b601d8c6c82df0a7452f4015848605bc16e816f002a05de292824f1ba900560d6803302de05dc44d801505760abc6dc892d1eca077200ac963134612c4305881d002a224c76c88f71202240c12b889e83bb0d7c49141ad82de06b42a68ebc835b06b42e08179053a418a0e2cb5516ce071458141ad835a090a0e6c2bf130906b60b782dd175e26e43ce81dd035a07340d28a210a5e1a9441941cd86fe06b6019816f1372093c4c28525033614bc2a489a30d6e1cf42e28fcf2039066e51089b882df06b4019816f03361fac46381a5055e0c7453184b1191610e43d8419b82de06b446381cd035a066c0b781a5055e0c743d884b10aca322c0608be5086229420e6c3d5033605bc0d68945055e293c18d83ff0d59066e0b781ad00661faa0b7c24307aa066c292824f02de18e41b680870582271a0b7c1cd07aa066c0d6825518221cdc37c859902de0efc1e0416f98221cdc2cc816f055e1ad47988a4a839b066c0d683d500660734151832c839b066c1ea81ad04aa1e7412780330b821f64196822303990f567cf81ac87830abc35a43bf855e06945ec8a4082df1be40b7437f80660afe15782bd10890a8e127879d054618e20d6c1ad13510a8e111893b06b906b60d6824380663a020d6c19b035a090c4d14255849e285c160906f1901090e608873d0a4a093c7e586b6847f260c1598830839b113c5c941ad8066267a0cdd06b02ee066c44982bb18221cdc37c82af034a2f64496419b82ee23ec4498c110e6e1be45ed89a282ef00cc483416f863605da087c29d05e502162e0850e806717040058033005a095425c8085021e36dc194909f0b7a12e41508265039a28c2087c02d097209540428529001616f4544803f03360cd410983050442073c280402d8a36002c11f824302de00cc2e082550ba618e458b85d30c7207bc29085b904c61314559844f0542342c84b8e531cf600b436e88911d2206b432c810e84bf03b4147425580660ada121c51b105e05ba11fc16f0b82014c28841af957610c43e7416f806620ea031c58915ea3ce2019c00b0b8200cc21280630ba605bc3378b17148e11944508a71019a01f20b7c00b00c63af411085c1001600cc03182d902de2c5c21289b90a52086442182f682df002c03185d30066164c2e080e7137214a45bb862a80c700cc2128063035e1704029866f0016086c84e8465148e228453883310652))) (q (q (ReplayFast.packedGroup 6 0x7d60b080d31ce607d473b8307008a13640db83371df230220fac161024e35940698e7319e600a4735808f06ee0e645d980df0c4a154c2aa8fa91cfe1364008850d1cea137c825416181a639cc6798d6502c2154c0fa82471bbe03ec6d28c5d10aa0dcc26c806a848f09b47118c2302fa091c6d281e9087a19d407a80f10a26144400f8a30848f02b45ca41f583ea33ca0b0c0d31ce633cc0b081f59cf6311c0848f4d1b4905860698e7304da388c6108c2302c230f418a84d902fa128463e81b682c309b4711847d1cfa0e746798e6b1aca00a40478347101a187430f867f0d2e0ecc1db848f00ca0604170824681bf023c4db806881a73594069821f1ce20a4c6798049011e016c06f8127054a188436d816102ba377c7a78e0a81bf09b4711821f1ce20a4c679804906f6023c02d80df0d7a1b6c0b0815d1bbe254470540df8e12123c0be40d399e6359473580df0d4233cc7358d6501a6037e1bd86250d821bd423c81f5065e39fa069ce6b19e601241bd80350632016c7d486190f3630f40ec82d51b4a010419380d31cea037c5ae8413081a30d206fc0491842308c6ef8c4701be1a5473f890b0ede0bec1e6840b0642131421c40df82c6037c73e84070a95034e6d2826d1c460bf41cd8345189221a419085a707a60fdc25780d316ba2e0409b8ddf0e0a382c0ad869509cd0c9e6d280490042027405680af1bbe382c0ad86951cfe242c73a82fd07360d1443483210b4e12d426584e685ab3084611810901f639ec6ef82d51cea1f3420680f1004202e485842d585fa21a419083f7098a39b407842a981e2377a149c39f044239fa143c37b075509b66798167020a042c2718da51cf602b43e2829302ce042c73d832704da04146d284e3015a308461180f1080a42841438d650076312c52b903d1ef6143a143ce0b0cf639d409580ad01e20fdc143429382ce042c73d83270cf604146d284e3015a048c6b287171cea2efc1fb80ad050f2e5473987ab0d4e3f241528e7884db059c0858e7b064e39f40ac81051b4a138c05680910092308461185810b160a1c6b2805b00522e54739826d1cea19ec4778faf07ee3ea43d541198232399a136c40d177e382c095826d06d10a1e0b3810b1cf60c9c73e8159020a36940488049050d0466154805d08ea0aa402e811905aa3cfc23d42878076162c2c0832709c63084611829311de0a1c02a83f7081a048c17d8e750cf6382c02e860906851f3605b87c5881a03c23dbc37b20b60a923d8c15702aa39c43ee8dde80070ff40014789873239da3a0cc2118461772035ce6b1c7e1154771806a8d6330ac73b465987ee31e2193ce23064e33ca301c373185511566798c3d0d6238fa1cbc1091b490e360248cf286d3192c73b435786e60ddc1b48e7686832f2c0fa832f844e399a193c4e3020a10245ae8da485e7382c1a08dde8527388c67984e3020a3d746d24277873602541d886c11f5218647a0420180e630520e9c5931fed06267b482f28227173c3138b928157403c32c405f80da086202ad09f052501362eb852900aa013426c8203072d013602a85d902421d7c2c385830af616142948455064e397c318804d0c060862026c2230c6601340f78c2d0402021c320835d03a6020c29785550e82158c46f8113118501562c1832f0bb214a402a8217173a15d461680dc80ab175c29484d9072e17644c885290bae13640f7838d00be09dc7818fa706ae397c02a835d0c8219747bc863308420e6c0c4822d01c60aa40ae8cce80bf175c26c8529071a0d5c2ec89910a5e158c05582290c76397c02a835d01c6190432e8f790552057402f40ab8bae1364294838d1e060d5c2ec899106e614bc2bd85830a023e9c090875f1cbe0d74320865d0c6602ac3c442778456108202fc27700bd1e3e65885168f131a54320471b86e20e322ecc5d909b22f8a311c50900a5176623380730a52164c54685dc8b4713343618a448a372de451f44b78b4614cc7fd44558b2613742ea858e882b39b4568862303750a6620c841b079e03ba0d4ce851d3e075c69040c9894611847ec81a9063a3efc064829908aa000425b8dbf1b8e0dec20a44b788aa0a640648fd9094611840d4831d1f7e12dc1b68bbb152210dc3dd44558946118425b80d4882b29544ca42999fb2128c23081a9063a12dc14240c9896e128c23080c908c220fc2308a668353128c23084b7035207a60f480c9904e03244cb41e994ce213c06187bc835306a420a8fd9096e128c2ed846103d2265415e81e910990a1626c833283d314242af83331cda0f7c0db8aa31c721fc41b58bba8353128c2308455050a06a444382bd13ad06a67ec84b708aa0a144da852f035227344d68acb134506a67ec84b708aa0a144da83330946118425b855301aa1e7c6cd8dc11b7a36fc65a81a5035207a2142c4a308c2175c2ec82850532152c7be841b079e146c077429987ee157c2ec84a30bae0a147ec84b708c21c6c297829904561a8e3518b9285330a64464471b81ea146e797883a850b1dbc4858bc90b6200841e6841d050a03ba22ac509082b128c230898c861b11bc38d886a84db0bfc1bc826d20b201a2155c01b1da10a9e50f83bf142908d60678eca81ef0a9c18a80f704560874210835d0aaa190207bc0210c6603dc116822701c6015409281c9055203bc4f282670c5d) (ReplayFast.packedGroup 6 0x377c5ae8e79054a01fc1b9837706de39da02dc0a702b633cc044804900b6001473c80d31eb202cc072839b07320fdc1b48e7481a733cc00286150f5d02ce0ad86da8153049c0028cf30e0e39e203fc7af01122042034c3f70151017604c800500521ebc30b8fc900d22ecc1b986b080270dcc1bd81e11ac9000e0018005002639cc03f8cf300ba388c22383f71cf220d430a8f671eb221a473a840d1bbe1b94705813702f9017602e800301a9017667980b3002639cc00281271cf201743838d6480bb049c0b38c23027a051c70580d300ba054c18a8099000a33cc02488350c2a186c32a8173075a1b6a069c1c70e8902ce03f8003089d01fe73d8003162e2f2473d80030c4d004e0098003211d004e0098e75000a02b40578ddf1c1601fc1fb86e51de233cc0028b871cf101fe00180ad1bbe004c73a807f088e39ea03fc3fd0a95004e02180031842308c39680131c0a02c476f84b90ece421c2d78b0d088901ae60287c88027000c021872d060a0cd42938c2118463b6a001c0050f86000c73a807f060a39e467980131cf601ac6ef8005092a388c1a683f71236382c3728ef10c361ebc6b2814102f901fe6798e79002639ec0018e7500d6377c1e980051ce620d430a8f5900fe12540698e2307ee058203fc005106a187c34b861b0ce610ec3b083f706d101ae0098e7b1cf2000c73a8ef71cfa12440ae4003802639ec73c83d3000a04641fb83c7000602b40ae84950922388c73e80db1eba105c6798d6502fa02cc014807f024e39cc0fa8e77048e01aa001c11907ee004c73d8e791bbe33cc0028b8700063bc471181618dca246c705415d800a1f0a08cc01301e339ec054854a81a712442428e7c816721a401a837b09dd02a61fe8b5d1bbd004e73c800500260dcc05487ca802739e41f48e7307a600143e18cf3005e20d430a86171eb219c4624831f064639d400982ff098a39dc07c864b200a1f3c1fb840d1cfa11cc0728dde81530fa4739800506f635943b4803b00f231643d940a1800a121c3f28e7c80ff0d6c3d74005800a39e202ac0d501a202cc1f6400599e60154050800504da388c0be84a108be39ec0f0839680ab028402a8e75073600141368e2301a6123c0bd80a919e601fc07880a104da388c0bd80a900fe0b846118c21000a07bc2ee8731041a39ac61e8e8f08a902a6069848f0142015473a839b000a09b47118cf3012a02a4078cf7100f601d46d28373003200fc07d83b11ce6377c36082fd01e23ea41fb83428153308c610800519e6025417080551cea0e6c02787310bba38fc103820d0151034e1368e2302fa028602a8e750736013c002826d1c4630846118141027205146d28e0b19e6025407d81091bbe39ec050817f0232034c73982fd02ba39f40b0816506860fdc07a856505160fcc224416580ba18220b0c14500561774476816107ee103c2028241187a00f426b87310379058607a80470e1905762048303008e121a08cc26d1c4605fc0af815d1cfa39c4204830305b2121a069c2e119e602546108c230bba00fc38f838b1c7e2f1c5c68207015339ac61e8e291ccd0286002826d1c4605046d28cf3021239ec04a81391c16051402a8e750736013c6108c23093e39f42ee815f014239cc01f871f07162e3403c8455040e186437d8e66814300141368e230272382c0a08da519e6042473d849f1cfa057c247802b00aa017473a80a9014239dc22987728143308c1368e23000a051461085dd19e602540a08da50272382c050812700aa39d41cd804f070e3bac38a8e67187a22e410f8e70815302541cd8ce280ab00141368e231842308c6798055015236943b48f710a56034c06dc03b1fcd034e6238fad1ee200ec0a0876906ce14fa054ccf301f604246ef8e7b081a1db202ac00504da388c6108c2300aa369407d81091bbe058473d405598ca1da2002c00500aa311c6794055815200146ef804b1aca023c1368e2319e603ec6d2821f1ce201540bd817f1906049c24f8e0b1cfa029c08c405581a639cc05480051bbe33cc07d8da5043e0fa4021805514da036a02ac0a904da388c0028ddf01a639cc67980fb1b4a087c738804b1aca023c0be8127026e382c05380551cfa04661ce816480ab023c7728e7507360592002c0a901a639cc6b2808f04da388c6108c2300aa2d7407a80f1177e36941318e0b025a001473a804f19e604242a58e7b03ee112c226845d093e39f40af82d5051239c410d811885ab4214176814f02f507de0788021003203d42e5828b0e8623b426886750671001602a8b5d1b4a35945df8e0b025a03c404e80d31ce624643258e7d000a39da02ac0551eba36940fb840d1cf6042467941f79aca01540548293011e39d40278f5d1b4a2f84705812d01de027410f8e7102cb22e418940559aca034c73980a905aa0c9c0938da500620fdc047805b19e601240848e7b081a102473a8e7d0cf621b473b83070436087c738805502ca011436d81f7174d0c9e6d2856b04c609b4711817b05c20bb4738811d1c1604b47f283138436399a16ac0a901a639cc6b28247054b33cc014804307ee0c1c1828e771cea238c78042478086087c02a41f587ee0c4c1828e7710da39d2035cc2118461bf4301806a82c30c143e6840d06a203d42b284f4815305840938d6519e600a473581f51c7e30f40548ee3068d)) (q (ReplayFast.packedGroup 6 0x1404a883500260dd462d86150c2e123c262869b015e03e440f8a531cf90046024830505c6001c6d28cf30092022c73b80051cf2152c01880171cf2001473d80111cfa12443e140119cf200442a5801700920c1401b8e23011639dc003800508221eec0be9067005100466798e79012a022c02480111cfe001c6d2802b000a0dcc7fc861f0d2e11e4735821b00d500c6772840d1cfa377c04f81631749005e0248017009e022c0038da517ca016c6b28dc300621354093812d0d5a0474705405b800e2f94027845f009200dc7118c21184600fc1c5872d0e52308c5a18074809f39e402480111cfe0c140458e77000e0d3476f8be517fa1c740148899066600cc2818781160d01260248e75011639dc0038da5000a39e4679802b012a01fa024c0371c46013c0be805b009e0fdc0248c21184603d42b280071c4a39ec01b8e231b4a00140bd80f5177e3cbc705879f085241e408887a880b7013c1fb80371c4601240458e77000a2efc23e8e0b1cfa114c3e0404f87ee00dc7118049011639dc0038da5000a049c679802b00b602745df80f51c16013c24f8e7d1cf2057c22980950505013e01b8e23009e05fa02dce7b07ee01240038c21184603d42b285b320ce18aa027c047014101266ef8e75011639dc0038da5000a33cc015804f009231e2027cddf1cea0fdc20083fd1cfa39ec01b829b1c45012635586af1de2187c5cb8bbc806f0e3401b8e79092602640458e770746056403080071b4a0014099873a806f022c73b8037073239e201bc04f1ce2055c01b8e7b011639dc03080071b4a33cc024802b01223d24851404f806e39ec0458e77000e36940028e790112026424a8d65045a39fc679802b0026428c6c58e730c2a187c2aa803f0bfe1a5c735805b00f22f0410481ef1cce38fc0c381e4806f00140038da51cfa33cc01580911ff218540458e7700d239d41d0804f00c200dc6ef81550db500de73e80370112359401f80ad0a9601a473a808b1cee0e841808005000e3694679802b01223fe430a8f67068a169c027842500c2308461180b102a61ec40ab8e0b1ce202d45c8822d051239fc18484e1004a060c2fc80a3014a15c41e240b1811639dc1d0804f00c21b6a01bc08b1cee01a473a83a1060202b473980b1006e013c0308e7901323e3c0a9815505e502c6739808b1cee00142478e79002633ca01bc0071b4a00dc0458e771cf202be33883750642131407c8486815b01a473a808b1cee001c6d283f7081231e40568dde80d3101c00b8069171e39e40578407089902be00285070f9501a6203834d000e16a403440ad9de6254a04ec0071b4a027404f82a881170db40458d65070e0e143a040a9906a39e2045c0071b4a04d40184089800e3694098803080ff0d6c7fc4069802e111a02ec39b06f6037a018ce79000e3694018800519e61c1c739807f06e60ddc3584059800e369400283f7081a25246ef40179432005a014c37306ee0cd401f8d64802f39cc2478e79000a33cc1b48013906a40543b04007800600a40038e7300b2377c0568e79002601746798017016101761378b5c80b339e46798069015e382c02c8e75000e39cc0028c211846017441a839f0c2a39fc7ac84f907ee1b92034c0891c1602cc6798e23000e39cc0548e7b0052000c247800500d2186c32a808b09023592059c0071ce602a401480031842308c0598e7d093a39e40098cf3002e01746b2839f1e86078473f8731044e42542a181ac8167022470580a91cf6000c247800507f627543228ef10d3e186c21d83d319e600a400287af016342446b24089800e02a40148003023e2dd406a4069805e428a02cce79000e39cc1cd805d19e5001e73c80071cea00a400280590d8218640348e77011202c46b240898706078202cc0071cea0164044839b0006123c679809507620dcc580408980520362034c0a91cf63ea40348c7880b339d4054839b0052000c2478059060e095473b8a131aca023c1bb83b10d8202247d4865880b30164044ce75015203c202cc3d31cea02a473d839b0006123c00283f708761b5436b8f670d8231e473b836b185a0dcc6b2808f0761001e6798e79000e35941ab8017800a1ebc30f86970112000c24783b1073e39fc1a082931cd5001e01480051e8607841c183731cf239dc1cc8cf3012a02cc36086bf0c3218d47918ff900b238fc003899104060d840088016816700a473c81e10006123c04a805a81631ebc67940a98052000c6108c23015202cc0698e7300860fa41828e050e5a2c04058845f0a4e0e4c83284b90ecd034e73c80a919e601741ce83991cfa401473b40b3800600a40f0845f1e8602a4059843d07d2198a059c02901a902a60018cf3091e00146118e751cf20e6c04a805d1ce60fa4054837304ee0ec426f86c10c321ebc7918d651c7e0e2c22f84d90e8a143a054c05d1ce602540148003091e00145098b011aca0c1c3d78e770c3e0ddc753405d8052000c2478005002620d480a87088053000c2478005024e00a46b28141027a388c705815300ba39cc73c809902e6194c30c883519e5017667980291aca0504711813d1c16054c001848f000a049c73c809902e6194c30c8c2118463c8c71f871f20fd016e1b983830f120ec2014c127015239cc67980291c46017473c402999e600a40548e73024e001409b8e0b00b6) (ReplayFast.packedGroup 6 0xbac1748b931cda2ea47a9851e809f137c2a580071e5e013c28686cf133a174c26f81d30e5e23cc18a89c91d0a016e0e1895c809f268c26f800700061e5c2a880b9009e0b0417582e90142069c0e188db1c4e1c2c080826a809f02e426f8551000e3cbc02782f7046202ec745805b038625c433780a9133a1c847678f5f08da259205dc04f05ee08c4797866f01721e5c4ce843513520c5425985590e4a1c843738ecf09ca14547af833f1f362582027c0030172137c2a880071e5e0bbc0bc804f014102e626f853113c502867458ea503ae349a027c99d09661e5c26f8435009e03bc05c8f5d20ce25e43fb89bb12c20b2c0f8404f933a10d426f855101421fdc4b081c31bd2040c02740a18b620f1c820404f89be15443fb8961038633e2003cf2f0d3a0744114821d003e008c50b80ef09120d3c20d40038bd21c6400380031e5e013c4ae409b859625d204bce6d1751001e0d681e1000718440de8acd1e5e2f24774861101360554001800715c217442be857f1406152c04b82cb1465025e2f38b7b0e9a2a9c34183d91919001e0aa82af000e184445f400782aa18447978007037a055406281550176069404d8f930d0a1aa45ec86111dd207940fa842f100a055405d81a50136062c3a68f930d0a1aa45ec81f5037a17442f3886b0582025c0db8eed0141025e2c880971dcd07d63088bc9166907967298e6d013636cc02080030ba215fc61a40bb837a17443088ee917922d545978b6908de02ec7768eb481772cbc024cb55085e1fea001c00302aa184449540038ba215ec2c881f5000601247c0833b1ab60352024c1bd013618447748bc903c9000e3088719037a026c7748bc909b22344001848701760122001c4870176000a0fac611037a026c2e8857b1dd22f240fb81f5168507de3c18525012e093c7d84003800639540ea8d0c83eb0fac0f2c487017636d20dec66f02aa184442b41558c22268204dc611013607944d0409b813607942e8857b0c22164414681551ab624aa0aac09b03ca18440aa8aef018e1f4a0aac09b03ca1844146866f03ea2f240aa81bd0fb6200c3fa8b2d084e3ac20dec0c7163a26c41d7842f1d610556284862706661f1c0638b190a923aaa04dc1e50ba203042bf861117923cbc833875d07e205542848e3b01e6026c3cb82bd0ef905560f28611018217442bf9067047e03042e8857f03ca18447748679179202ec3ae906703ea06f40aa80c305661eb20aac88110be21dc444877d075e0f0c0aa41f583ca1744060857f0c222f244e081f51616419c15e887283eb2f2430881e51382031c3f441e5837a078638c8005038617a20e3c0c7154906f6797895d035b3cbc41b41a79e5e2572059cf2f0a0e093c0598b928337191c0f7859106e61f940c78d25004a2f2c01e8d76830714941278c5903121da413288e882f72a94218854a82e711ac43e415d82ba3104682415d97ba26fa07ec1650722057407e8bde82cb300c64b81d903ae365a0b0ce9f185e3a620afc2e502060b9a0aec3911881056e1e3853482b3387c66981091b1d055e63387711509055621786ec82a72f644d1405586561e944a1804100a904f623088dc80ab01541fa4135852e0992099c225052904c611d9026825b0b2c78240fb9a4237fc07d80ac823b010c05e80d1047a134484340d381a62ff208cc59d0859044e4ab86b4812302dc048411182b63aba078ccb31f4103961e6831080bb00d402e40df88c2110478a40d981ee1caa069c4410951032614b866c818b0abc51740b589662f52059c95704461e72058c59318a502be0d284cf17d60982056cdb10b9e371a054c9db0ab102960bc89b8814714cc186409d9dd20bac78e40478456011a04cc5691075025629c85150ea23e2a048c27901e50196446887b06b22182029c7d7100d002e511824d001614847d882f6801b117421e84aa801714842c9800b0a12003422f85dd17a20134048400d94460034250849d019211840cd400d801600340bc8fbf17e60db40e0400d8a121484006856300ca089c5b180531545019629085931dea142440b400d97e60db406e400b8a1202547c4800b162205ea005c00b09a2025412781790a42164c13285dd0d4a239c018838900c9002e04a82ed0b261484127817909ba08742c1857d0976157c00686a511ce3b842fb836f00f6002c06a879f177636bc58440958a42164c04c8095013a00c464240958a420bac2b1809517e6160c04384dd18560e0c508409d8a4202742b140a18fc6395204ec22b11a9026629085630a4202642e98593012a177204cc05302f5019654d893d10b60194556852101322b244d34099803200840ef8726812b128424e80c88127164c2a0409189b23eec82e408b9fc21d443214089914623944a681a113b100de0d3803680ff08e41a4406b88ce14ac1004069818a030c4b0405b92de070c456405991f2268a027c1c3000901266d08da903aa32f201bc7930f3206843c3403188be118418e402b85b62272014c1131879005e3c280f880270d5482690448023166c04985c4800f0abc4f74005805239f400980111ce633cc0248005000e0164778861b0151001e00980111ce6001c6d280051cf62a1400b4029802600447398049000e36940028407082239ec1f8801787ae1ef2009ce79011639dc0088e7305fe001c6d28cf30056)))) (q (q (q (ReplayFast.packedGroup 6 0x10645f084d1025200ac3168f7f09121a945dd884c81bf41dc077811f0a3e04a435d40b99e5e000c17785b1011a164405d84d3017203161e78822817706dc127850c815b3cbc2d8808d0c5a059405480ad0b6202a4797808d06c6077c05cc0ef01e102b62d88f2f0b223b8414c40a989ae2dbc0db40a1832e41da000c007000202f41a7400180023cbc29d80ee800318b42a580071dbe2a1402780031e5e1644050851f05d60bbc35b816502ba075c65d8ca504ce000401e80751f7e1cc4107845f1dc223cc04e8853197900065b88cb7196a00041bc838f13f10286003804f1e5e1e5c15e86ba80f30bbc078404f8a9616c40038f2f009e2a9403c808d82b6035203cc6330b62000c7978591195a369c08581031b2235fc177829901de059477084d71cd9013e552834f004202f46568da7020603bc6bf4035834a0c6c13086850d0e1aa42d14007806a141c00381ce806b001c001854b009e00d403c808d05d210cc2c880030b62141423382eb05d2052c0548f2f036e07f43a280a1015a329c83b40ad80060bac282846705d2052c0db84f70dbe2a92054c467079e39b461b8bed022e07f427a408d8b6201e40468a7c8143119c81f8bcd07160cf203cc5b10a0a3cbc2c887770666031403c80a1003e00640108bed1cda0dc427580a901b2037c3df8c37015a02ea054c021000616c42c88bed09d60dc42828e6d05d2089463f908701e1028603c80c50b6214143bb83331e5e02b407f80a9036e028409280bb207d02a628280c501fa01e40018777015240f407840a985d202e45d480a881ff1ddc230838081fb02b479780df00f203142d885050eee0ccc07e80ff014202ea07fcf2f0a0a031417b80d90e8a092429640fd8a0a1ddc0628079175203c205dcaa50a3e31140a380ba815b141407e4079818a000c2c880ad00f203fc17b407982963d4c2eb807881ff000c79780ad0b220ba406c807e81fb069464c40ad818a16c42828f2f0b22162425685830b1613ac2768caf20ee19bc7368aa51932069476181590e0219ac15780fd0462076c082810b145e271405640fd9726041c0b240c58a0a1ddc0018f2f0b220bac177817901b203140778f5d00fe39b42768b9302ca2a9464c80c7021206943d38cec818b000c57681790b6241040018aed02f203142788a86818b000c1758aed02f20bbc062822f09ee2a1a06bccf119da155467340c5879a0dac0bc8f2f00060bac06c82ef0a0a1ddc1998223018a1d142968205040e2e4c05d8aa4818b000c1758aed0a0a1ddc0a181451e5e0f341b5850506662a9435b897f075102ee0af8879152101fe0778079816e1d9a02fc0fd172500d618a80070a963cbc286872f006a013c3378acd00be116c3e38aa7018e10d457086291581017e79785b10a1a1cbc01a804f0f8e2a9c0638a97086a1bbc3638bd3158100d628680350b0a074a027c9a1062a141464c804f00be19bc2828777066623cc59382c51d71017e4ca804f8cde268c2828591009e23cc3238d5b188607e447d404f934612c47978505067a0c6426486f71d9e257462189750a6604b2003c54b009e001c26f8f2f0b621434397805f09fe02ec01a80791f021c4a01ac1d308ce00d203cc5911e5e137c2d880c50a1a01e406b8f2f00fd01e600185911e5e137c2d880c5032a14341778aa501fe03bc00c81df00f205945c98ab70212325207fc0c50b623cbc2c880d79082107c2c7904d069d02ee003804f00be13fc79784df0006143439785850b120f3c0e980bb01fe0bbc09280d702aa07444ab801b201e40620aacaa502ba08dc18a40d78b6216443b180d7207a006c0f6813b83f62a9207fc4df0b6214342c281d3079e16342c48f2f0e5e164407f876311fe40f426e8101824a2f3207fc0bb01e3147c55240bb879e02ae79780ee80bf092426f850d0bb23cbc39780ab017614a41e683cf0362017c01240bb89be16c428680c516863cbc39785d9015607445528591017610742948f5d01de02dc2c784d304322e4c0b28145020e072a05dc4df0b6214340628b430176122436e8be905b631d2062c5850bae00d205dcb9b049203c205cc2eb05d205441128be88153089410840a1a0660b0a046cf2f0b22356c76e82c3010d016e37780c70fc1013e26f804f0a96016c04680670bdd023604684df0b62028420f8585207617ba050c5910a1216c479780ef079e02dc78980350b1d023604680a10152093c2f740a99e5e000c23085db0b6203bc1e78419017602a2050c08d0006118402d85090eee0ccc20d836b014202e405dc2eb1222122205cc4610bb602a617b85ed0ac502860018f2f05de0ba41108aa51e36147c07f83a9028e22da046c4df00b60d3a03fcbe11eba02a2033c90b1441016e2d88f2f0b2203dc29e8c26809f148c7fa84670af2152c01ac0031e5e03dc2bd82c3010e0bac0a5900a800f137c797854b000e013c01a8ff500b618ca01ac7970a96013c337850909be001c797877711e6028401a80670eca06dc7ae8c3f157e33dc0e1891680cf000c1778143026e050403f8b92806b000c3cb84df0a96001c02785090eee19bc47980a10c8e0ccc0938f2f0b2202e41778b931cda06dc07781ef0a4a40ec0ae89bf199a1ca409d8cf71a2e328466881c3006a0234196806681731e5c79787650a3e2f84054c14900f2006407740a18006) (ReplayFast.packedGroup 6 0xfdc0018f2f01fe03d403c8797133a10bc05585e90b22191c003851f002e1d1429381b700be1a7424540178bb6119c7704007800e119c23180d4800f000403c8797133a10bc00b800700aa035200bc017015606dc00083f71e5e03d403c899d0f2e04242f4401780f2267400083f71e5e03d400b80ab00f21e5c0008f2f011223dc47a85c7121d022605581b7000201e43cb842f0bd23cbc0968adb122e02240d180e10d322602096c0ab000601e43cb85e905de3dc45c9822303f503fe055800100f21e5c4ce842f01fe001c0db8f2f07ee03d42f4811f15b6245c0708e0101f226f208fc00100061e5c4ce842f0bd20fdc177809d137a2b5207fc00100f21e5c4ce80ab0bd20fdc79780ff1c1a035415586eb128604260be842f15b6202448b816b175903fe000800300f21e5c4ce842f015617a41fb8f2f01ea042428f82551b1a0bbc04e834d065626f41fc81b71a4a076473140ab80f200041fb8f2f01fe047c2338463015603d4084c0d500021e5c4ce842f07ee3cbc28f809d137a2ba408440ab823e119c23180d50bae14ac03c879700020fdc797859101ea02aa08fc00100f21e5c07f899d085e0fdc2c887b50dd226f42438c8881ff14ac2c8845f1aa2047a03cc59100f2117c07f87b5023f00041fb848d094504566148aa50186206207fc9b90cde01e206bc45f00020fdc79781b703be141429380f301731dd435280ad8c8e18bc1fe863e80f302b406b80ff017217a400083f70c4e01e408a811f03d2367a08fc1a10f2236b40ec8cba822b03fc05680030172035c03c85e9043a0414089c05f154904167978fc5000101e600083f700063cbc0ef80f300f200041fb81b70a0a3cbc4ab81df01e604542f440ad81fe041405685d701ae02e400083f700063cbc2c885cd022614142698957023e0bbc552851f025340b4048858e823f00041fb86270bd23cbc07a8106822b189c083411381f202e407f80d7015a14ac082800107ee000c1ef85d70b2217340c781bb007a3cbc73680f30c4e17a4243811305de147c0cd4113842a088c083410987ee121c6928cbb199a1f940708068820f2a940f489bf197502b629581050bae035c07f80b900020fdc7978591020e03d4056410780020fdc08385050c4e042455985e900020fdc085c70d182504262f4800107ee000c79780f51e3a0d4c34e82e90d45041e2f4800100063cbc0848f1d1fa60ba4115810702c904262f4800107ee3cbc0838109034a1a4c3138dc8821300041fb8da11b3e1f94215842f1361041e1fb877b00d21dfc0d285ab04a612c45ec82bd0dee0eec300410581ae03fc05c85e900020fdc79785910f6a1ba4243804d020a18b431881a50ef504161fb8e6d01e6040e324864707f618ba06bc0ff0172000c233810301ae2e2403982ef1f3239b408b40d7954a000c2f480b902063cbc00080ff07ee03d406b8105036e031c4d8842f0c8e376c4628ff501c20bbc48a87ef141d04160d081a5074a00da06bc1b707ee035c3138d9e81ff02e406a810301fe119c00083f70bd2189c16986470dd203f4017410380020fdc313800681ff03545d481df0bb239b207ec1a10a3902e62318f2f00020fdc07a80b9154a038431786e914f902e60008f2f01be02e430540df954a10bc4ff40498b56094c7c986850d021aa4344860101be01245ec8b5b085e200206fc2530b56070c55c84b304e203843fe40d7834a241a017ce59000600041fb8f2f1c1a376c09385e905c233bc01781711c3e0bac1778141026e395c5c98e4b1ac2382411181151c8903160708c3f199902e632389f2816f083c39440a1844a086c17b40078c8e074a000c5e9000e000460f4027862a08dc47d40018002009c046c505193101fe06890871e06090c64d90a8804f3cbc00085af011a1414003802700fe02840f480070002023403f85af034a009c79785050142035465581b71cda02dc29580b91e5e16bc282802700fe028406a81a5031619a40ed84f1197e155465c40b7804e3cbc2d7850500fe028406a888f034a32ac7f180c5196902860d280a10182056c381818b09e219a40ed823101ad02861e3888f18ce2a142ad83191c760114267907719da1c04278866b19e215540ed407f8a0e0c52013c0271e5e000c2d785050b222a9405b80a1078e319c54281571c7641dc27b84eb00fe017a050c1a51e5e07a453d80a0815f069406284cf015e1bfc2b782530d860f744fd40c5857a209205bc1a5111e030406a815b078e3bbc12880a184c21a143548b21108d0236003882a80bf147c177805e80eb059411181d1022615d40d5402b85961a32000c0070a960004060802b011a01d426c8045036e0f6c286408d8056030401e808d09b20f7c723408d818201d654281e880d31e540348839018e2082015c02b018207a47e18389150900ae4dc876b05221432000c0071e5e000411181d112ae087400d802b009f044c4dc402b80ea15d403b40018a9616c40038f2f0b22013c000808d0c5a00ac05480c520ee107c05b80a0818b0f3c05ccf2f01de3cbc2d8808d0c5a164420d80ad954a02ae770851e805700ac79780030b6202340b282ef015a02ac07840ad8032092403a402b9e5e000c2d8808d0c5a309c2c880ad05de02e401580df003e130c062402b9e5e000c2d8808d0c5a02b405c82ef0b22037c1e78bed018a)) (q (ReplayFast.packedGroup 6 0xa600083f7004e002400986270a0a001c2f480d50c8e025c0148141028e00ec3a28b8d181a2e4a014c02f00522a92017c0090026141404b800107ee009c31380d5000e0ccc2f48223193200bc3078249042100a600180090026141404b800107ee3cbc7068007004e0ccc31385e900520bbc61f80c518e627e2009c009004e001c2f480011e5e004c024804f13622a945e786c50d1227fc56685ab04a613ca027c013062a013c79780010bd2001c0138009002601241fb8627154a094c2d583f701c201540e182710d161a3c6f986b3209e2aa202ac45b154e37fc0638e0d1b8d013e7978001000e009c0048013035a01261fb8627133a25743cb80e1062a0fdc4e480f51bfd00de2f480030a3e0bbc4df4017834a35e2009c5090012001c199800107ee3cbc07a800107ee009c00486270bd23cbc0098797002e255c73680bb175226fc01b8ccc802f1e5c00083f7004e002431385e91e5e02cc00b8ddb006f03844ae401380020fdc01380090c4e191c2a985e91e5e164400989571cda06dc1ef80bb1752019c0d48aa5020e147c4df8127016e328468d805d1a2d004e00083f7004e002431385e91e5e02cc1fb8627154a32643078ddb01c20ab2004c0270bd200041fb80031e5e004c0048037186622a41dc85850182013c02a82eb20aa121c08f805f00d218e407e802f0092037a034c05f009e143202fc0070a0e00dc0018055002622a40678d6d0ed20bbc0278c330b0a2384004852d03d6084202ac009002600dc61988a9019e01546b6404f802600dc45480cf186600246b6804f00ab30340508c38809f00dc0098c330b0a2ec400083f7000e000c1e485e90a120c5449988a90a3a08dc552836f1e5e03d4177876902be058201bc0131e5e00041fb80f5006e141426a9073015a238201bcf2f006e001c10e82230012004c3a581d10452303428380d911c214b4108806d02823b2c833403780060024797800107ee03d42f4803705de01d201bc013009e001c28289c3000617340048f2f00020fdc07a80270bd2164401b88e10806121c08140379c761d2c12e85d500aa23fc3a98036809f00240098f2f00020fdc07a85e920e602b435188e10ac211fa01bc91710ea00dc21780c48013004c2328009009e13641f6404f8012004c2c284d711c1002600984650b2239b40db83df009e30cc4548585046a3dbc4708731031a082c003801306de2d04619858511c207bc013800107ee017c07c8487069a002427e839907423b0202fc01308d2017c04e810080bf009c00083f70e19002600988a91e5e000c00083f701ea0f4c2f4806900f200246918e8703ae3a82004c12700be023c47882eb026e0a1c31089f500121b6a03ccd671946075c6b740699a323a0c0eb8e9a80bf023c3db828705fe2f0a027c3df000e31ba009c013000e013c02284d90eb1013e009804f00020fdc0018f2f0b22173402f84d300d238348008103210d01a600083f7004e3cbc55283f1205a05f428f405f9e5e00041fb8007004e004c5528657009e164438183f507e21b242eb858d0a3e02747df836b05a225fc3868d89132a030c4264013954a01a40098003009e009c00385e900020fdc79780a907ea0fc42ed85d70b1240b426e809100be147c111808905de2a8c579807b1852030c03c8e611cba398c6b18a691cb502a6027801300020fdc7978e0d0122009c2f480a915b6069404680ab0a1215443868adf166e20da055c0a900020fdc7978e0d0bd2013c009809115b630340d280270d26304c21782be8153009c0be4091804e00041fb8f2f133a26f42178e0101c220840b5811f1c7901e61fb887108de05ca034cf2f000601e410e800107ee02a404885cd00d102a67978007000601e417480d90b2202f41f58c63047902462f48113000501e6001804f004e001c00083f70b22041403c8103044602242e680910a0a04740be8a130a3e08443cb803702760452048cf2f0002040c0138591032a0f8c0be80f08113164427b819280f317a40008f2f07ee03d403aca190d4501a68168e0d01221b2426883ee8027013c2f4800107ee000c79785910b5a3c747e980f505d208ac35185d309e2004a027c00107ee1214013c04f08ba128c001804f08ba00041fb8f2f0796001c2f4806905d60bbc06c8745004e14141a9807501521a8a03ac69d0919009e027845d1e5e001c001806900020fdc2c88075004e123203ac2eb01b231f4286854f091901a6074804f8cde00041fb8f2f01ea07a479780010bd2001c0278505154a035464c80af12ba197c4cb404f80020fdc1a989350006035400385e91e5e013c55281e90a3e0bbc7df807500f5013e06a80071e5e013c80781d1154a000c00385e9050a017a027c00301aa17a47978aa5009e000c06a85e900023cbc4ab851f00d21a4417789fb0856041a027c04f00bd01a6034828d038603846f38de31bc2352c5348de480ab2b6c5524027800e16442ae852d1de9001e797800107ee001c22f80f5004e141429380b8804f015400180790f2e3cbc00083f7000e03d428f82ef0bd202ac06b8591002e18c401340558156001c06b800300aa03544a18f2f00020fdc07a80790f2e17a42c8801715b618c417780278faa257407080271bb10156797800107ee001c07a80ab01ae01e43cb85e902f22d9456d86a5002f2b5c47d40078002) (ReplayFast.packedGroup 6 0x16541b8803f087a2874132403f8ba616fc1b88489151e00de02a88a4805b175c2e98263078e0fdc19f834b1e0642a4016826f07e60fb4244878b081a1d7c7c1862f0cba099432481c90746029c0e080dd0e660d747a28fda805b0f1c00685d717ea007c19b90a91e060cfc2e9826307ee00b424480370a8e1034317865d0c5a192404f806102c60e8c06e835d1ef23f6a01bc3c70b7e1074076805c805b0f1c00685d717ea2f94024821f08650036006801f002a098c1e3802d0bae0fcc84d85d503de0b8402182130432088c36586330c6209941ae808703720bac5fd8f450c0900b600f801518ee00b401783c70b2a2e84006801f002a00dc10b8213008627cc01f804b8f463ce2021c24f0a2500de016802f102a13b402184590436005410c806d00e200da021c5bf01da04ca016c01f004b0054287400d801a149400f80150a250036016804d008600340258025019a0dfc231871a8097010c017804b102a01342ca84c107ce22f2026c02f0096010c2df859507ce0392025c043001a007c00a826307ee18c431d862f0072012c02682fb1512048c3af81c91366029c31e85fd030a061c1228632809b0dc4043822d01ba158c289400d805e16fc1e383e9083e0c141a7800d04861d6c854400d878e165440a84bf0d720032021c01f005e16fc1e3859501da0134021805d06120cdc01281990466012202ec0eb00ab09947a98086809b0134067801500ba0154150824f18d50156076804d019e0f1c619840d081201747a98281003e005401781ef0432036c09180550ebe18fc32486331f4e038c1ae85170f1e0e9c7bc8bfb06c901562ca805480bb03b400f8015005e0f1c2ca826500ab12fc287404d805a249a01fc31d132500b601d8a88803f00bc01f8815005a14a402680ed00fa12ec595874700c6007c7a9801502fa0a843b28c6a809b00bc01f8815108201341f28b42809b00bc0168529003e00542df82a1156631ac099879c805b00bc01f84d31029007e017803f102a12ec25e8529002a16fc14780ed009a11742318465037e097c03e81b106622acc016803b0306007a016c02f007e205425e83c70126005425d85bf051e03b4026845d04be0cc40d88465005a05f462c867c809b2d0c01fc265007e10f400a83f700ba021c0268055038203743b4835d0f1e09fa02ec04d06d901561328087010219841ae827d0c5e01842e982630c5a027c15082eb0f1e3d147ed83a30912192201fc5d70b0601342e9802f078e165455083ed1856021c1328a1d04fa206c121848911063daa00ac02f078e165421f803f002a0cac19480550b0619b42828c2b069e287202ac015007e10fc01783c7012604fa00ac0151f8610fc1e38913007e012402a866d00ba0c94039837103fd01762df830a80ab00547e1803f087e0f1c489802f009216fc2ca83091d6e424c0cc82330479012600680d0802b00fc21f802f0b7e0f1c2ca85db0bae0fac18480150ab500fe21f802f078e3ffc19e85e1150a176c2eb881503220dfa017c58b04b600fc02e8db7005e0cf421f80d1150900be2c5803f00ba36dc024825b0b0e01542888b2b06960db4017405580ba015402f8c5904ea1d9202fc2dd0c4620ea02ec05f009200fc12d83c7087e017461a8a8480bf012402f858700cd017e12c8037033a06ec02e842500ea2632027c12b00c9012601f805504b601a464880d1009e053201fc03f04b2096c0128305009200fc12c825b00be00942c3807d064a144c31c807680cf18e4289405f8b7e017c1e3803f04b2096c0128305083e09e403380790cda144a03cc52909b22a22033c24b09b20964125803f0375017e2ca858707ca00fc21f805507d2054402f80670bb901d60e686d11065019e12c8bd680bf2a242958036807f01540348043008a00fc00a805d0bb610fc0a8803680ab017c02a87470a4a019a02fc05500be01a61e3852b00e2046c0208a8880bf015402e843f0b1636dc289405d878e244c2ed8465002a2a14332837e80ab096c12c802500aa2f9405e8179144501560bf858700be149402e805480cf161c02fc8e102f901762c38bb102f901560648512809f096c09240498b7e0f1c21f888b0cd900de18e898c803f0c740c082a1003e00147158e1d19b238b46af81d506f2236200fc16902d900365458037054616fc0108019003e07cc0768bed0ff2013c06a8049044a0b6473681df09b60cac32d800d0911013e1e7825b004216fc85480931d6d012601b80ed0b7e2fb415180190ff201247368505054100de0768021003e16fc01b8bf91c7615145f6804f0baa090c8548371044a251c166404f8b2a03b42df8bed08c602fc1e7825b09e901261e7825b0ad6099427d40378b26006407680210b7e2a2c5f6884100fd00be25d8316805309840e38848804f15a42e98593049214a410a867705ed004e1df87d8800f051417c4003802616bc01784ed1e5e000c11580290a0e001c013850500120ccc00083f70c4e164432380f9154a0c5464c81290a3e03ec17582ef0f4e1adc494831b075100be0098007004e00041fb80090c4e14142d78591005e06dc3238037041e08247ef818f128d00de552800107ee3cbc0098505005e39b40798029000e009c00483330c4e00dc6668c731976038450580c712bd00be00485e9004e00041fb80130a0a189c07c84870215))) (q (q (ReplayFast.packedGroup 6 0x2c59082af0dfe28a400c8a26801700040018425132a19444cb4001801600047d1400b9f2e002c1df800d0e6e1be426280f918862b9c0178bd8800300440058f97077e003439b86f90f1a2f6436980390632166439e860d0e1e17bc3bc8995059e35cc000800f062a01442c286388023002c7cb878d096216640f185e880171e347d18f97001617bc64c85d91446004401b8315181e304439e860d2022005601882af001300244ce400b99323e5c0058315004e268c00f82b71372004400a401f9f2e268c00583150b2614a47d18d5d0bd226a4098801f1315009e64c800b062a0abc51a802705763e5c49889b9002205e40f3893e804f3e8c29482af146a002c18a85931446007e6ae8f9702f2079c607400f801a1cdc37c86d306321cd4767873d0c1a1c3c1e9826f0a96007c0078314803f1b4c2999011096e126200ac1790ea9003e0078aa48027342474a401185b6004c2e0810f04920042009c2d90026004401385b90db90046009803d05b6005400885f1044200ea00ac9b9002600cc00885d31e7a077c00a82d90ad211a4092801f08ca233c11c8b2a803f004c01985c11752007c0b388cd0412052200ac0130066134c0098033002a135c2014015802600cc0ef819d0022164c2e980151136063c01f8bfe802b42742e487370e7a1cfc30686d9005200544d240298d0600a4129860a803f42743788748802326e40208013003e00cc008859308c2357456881b5171a129c2f58a1680830294008401f80263554008c9b90b6e004c00880430b7216d417081270f0a182c5c587b91092007c4d1881d00820ac44bd80cb12f90106481890106b2046200fc01f055e094c15d83bd18e224b2008c5b51716004c4dc87850021004e02283bf120e011c02283bf00820b6c0248167002617d402585f3119e11a411380010de2013444e8c08809b267459c8aff0fe62d5c53589b08097011c16d85f50a5e010402280490026059c1df85c10ba615cc2cb85b70b6a356c2e187370e7a1cd439f870f0c1a1b3436c8177038a012c59c8aff016a2d5a025c04b054e1ffc5a28f111661012e24d87d11419012616d804505e9004e0bd80010025011e16d85c10082011449740418082011604285c10bf6144a020c3bf039900de02280410c46002c16b8036808b14a412785630a1208b41e0404180160102021c521080626e2020c2db0a9a17d201fcf3d03be0f4201ec785137100ee50b89b8802b267460b881c801b005401d800d0bdd00ee2e4803b15ba00f424185c9084a04f404c403d982200ec2e4803d086e1e8201ecc1113763044541803b807642742e4403b9822039c4f585c8806b026c4d44031938a28ba007c00f006a131407c8031007626a44d18c110b321cdc02c8319033e00f418e806f059d00f638784b107aa0e5412789728063003c01a8031007a00bc26280f9058e1cdc4d48997134626843718539132a148c630403d898a03e416387351d9e1cdc37c803b1352268c4d086d31fc20c64137854b08ee266a01dc00f005f06942f4400f898a03e4017800f0e6e0b1a01ac035098a021201ac19d001f16f426280f9005e1cdc60885c902f627ac0d7800f17ca1d1c024402f8df2054c5ec8f9c801327244d24007849e316400382650e5240ec004402d8636069401a856d0ade1334605835e804b255c55940238d3a00160e185cf000900862e78002803f0aec492401d9d7a0a5c023401b855e28b200cc6c31f6900560bd85c880131654252400188ca1654000801b0032119400a801f0b76053c03983c71e722f94004800d009638ec18780ef09122292000c0010039007e000800d053a11942ca801b0002099431c850a802b00540008639003e14a4289401f91c2005600c8009001a0f1c00a843d07d200542bd84230c760724093833f081a101c781865d0c5e1bcc088864f0c8209a440f40158af60b0c0438f5d05be1074337848880031194004800d078e0fdc21f85b11f86000429a801505be3c0c043401588ca005200ec00d05390066558860714460f1c79c84651f86003400c801d003e0cdc26c85291ffa084c09c822505e1007e0068a23003a0f1c2328fc300da2fd41088225021d00762328fc3001a1654021829d003709946284019944611947e185d900860f1c52d80730bb214ac7f68116802b27cc5a1864c8013003400a843f001209ca00ac00d0b6e174c51189f3002a0a7436e802103ba144200ac00d002a174c5d88056802b00545038867001a006414f801b15a60db45728eac803714ac0398bf117c60c941b84019801a16dc0b74015801a0f1c2db85d3132627cc1b680150036006412e81250b2a1b74433801d053a00845698e0f1d5a36c4032801f00a500767d2801d0036010401d8667098613a44424015801a0a742e9899313e6219c2db86dd02420db4010817d15a601dc7078ead002a013c6b840218a4a093c551401f818615dc4c4401595a638ba006c01f004a00340ce801f002a00bc1e38021102a008c3a3804500822fd401e8a851e72176c0168513049e3da401bc17d0ec900b621284ad1326322c15c4023878e1654010801f0b7e1d5c0064021801a0f1c2eb801f04ca00847b7827b1eae0fca010c00d078e175c016802f003e00fc01080230b06174c2ea85bf0a02088411389f7042a2f941f986cb091200da01fc3c70b06) (ReplayFast.packedGroup 5 0xa5c5114005801e137c00285ef0026000418a855115be17a400a829700220ad4007800109be17bc00980050aa22b7c18a8015052e002c210908914fe005c00f40158002002c21090890a1a176400a8eb2801f001426f80190aa22b7c210800b00023e34000800b2112007400c83150026003c00f88e100462a645498a95132a2a44259846d077a1d3c7af40238002000c212800509be2b7c18a801300462b0c567846d15c6125a011c3150966008c55e83b50bd1008e2598567016a26744d88711077a417a00fca7f14ee29e42b38a72801f003c009401d800a137c00c8adf062a004c0058001140a005c4fc801d211227fc2b389fc803b020c06c40198026000400e89fd003211a4236847713fe152c2308b288033000400585ef003a27f400980190a72142464c84af0b42306442583590cc23fd44fc401d8026006429c800109be17bc2f485091932002c01281c312720254319808b049e29dc844846d14f1006600084df0bde17a42848c99001600945028ac3038618cc31c8aa9077a1b844d14017862a004c2f785d900d63262009cc0f000b288c00085d30016164400185e90026034c83f801d0d3a00141f040138026002c2018fa2802700047d1812f13a603e43c280010bd2000c55280230002000c21280f90a120c542d6895d13fe27ec02d89f88023262c0d98536801f0b2434685e88017288c000800300160044294852b13462a6464c85e90026110c554800f1549004e00085d50bb6004481d83150a523264005852b0bd2268c0d28a9900062b3c1d785cf1ca2082c38c80128023002c1be400f818e00b2005c5db0baa0004008800b062a40ec22b400b8022176c00580f90162115a005c011001e176c2ea8001001632644ee8b430a0a24dc00885e90056005a005c011001e14642a98011003214ac2f482af135200d42d285570016002200cc457002300040018011062a17a42ed85d5207614240db85cf0e32158461e40118bb617540088b4302e9005e2ea85db168641aa008c01101f228ea008c975002232642ea85db16861ce2008c00f13ca17a425885330b4a005c00882c10bca22bc2ab874d034a1be4387899513be1b4a00bc5330a56183c5ec86f90e4640ac48e40118bd228dc0008011002e12c4299800316da35ac1678443164d005e4ca8359133500462d284b10a66154c0d28b211af22bac2f186f70df20af4300872308a2156411888511e6a285c55e400f8bd217bc2948c9901f200042ea85db207614ac005878d062a00040018425001a0abc4d48009133a18dc05182cf0192152a006c31512ea28ec01880168017000400184250882110c2a5878d0962)) (q (ReplayFast.packedGroup 4 0x244ae85df006a25d45528257098e266a004c001000e002c56c898b12ea11c409a9088800f001c0008009026a288a004c009001623847d140098e920024006c01313c100266648009003600242f78013193203e4000800f055e3e8c0088003084a28d42f48613001900460078315001217bc0098c99056a004400f400f801e141c00040098bde30ec0078013193200044c580030a0e10944ba831500120acc413806b1345004e00281cf0a0a0002004c3330011001e000800f011a3e8c0008a230006001c21f85e900260694262800b002a005c07b863101b23f8c5f181b6802b288c0008003000e10fc2f48013034a131400c85d704ca005431840198002288c0018013000e10fc00580178e8a119c0008a230bd206940018425055e28a45169043144d00561758414800f00045118013154a000c003800b0a96111c00a88e10e1a167a00ac007105a20dc15e80e110ba1a6441e4013954a288c0008003000e26a44ce895d002610fc2a585c712e9002616780091d51004e0008007144626744ae8013132e26a40018425006a00544cd851b059e184c2f74015933a2a9441381e901aa05ac0be8d9280270084000401180d629fa003c007001f00140e7400787fe0002002cfa3000a003c2f7800b0022288c62c824f02f2001c0c440118002) (q (ReplayFast.packedGroup 1 0x11042a58aa508860034005859108c241fc0bc8a29145a04d423b810d13c900160008005134200242828c428013001c00080090a9611040018c5e8013) (ReplayFast.packedGroup 0 0x282af1f46001c0008a230006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29840 : (runProg 6 (evenMask 217) (s29840,get4 s29840 0) p29840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h68 h76 h84 h87 h90 h93 h100 h104 h109 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s29840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4894 u76 76) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R (R Z5448 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2207,Z6316,Z2207,Z2207⟩,⟨Z3321,Z7287,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z308 7),Z5037,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1375,(R (R Z5596 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2427,Z6672,Z2427,Z2427⟩,⟨Z3563,Z7601,Z3563,Z3563⟩⟩,⟨⟨Z553,(R Z5199 u90 90),Z553,Z553⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R (R Z6829 u28 28) u68 68),Z2665,Z2665⟩,Z3783⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5334 u90 90) u93 93),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5992 u28 28) u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z7042,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4937 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5507,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2240,(R Z6410 u28 28),Z2240,Z2240⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R Z5071 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5664 u36 36) u100 100) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2493,(R Z6727 u68 68),Z2493,Z2493⟩,⟨Z3635,(R Z7724 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5225 u93 93),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R Z1735 u36 36),(R Z5783 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2809 126),(R (R Z6874 u68 68) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3826⟩,⟨⟨Z875,(R (R (R Z5358 u36 36) u90 90) u100 100),Z875,Z875⟩,⟨(R u7 Z1990 7),Z6060,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z7092,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4970 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1205 u23 23),(R (R Z5538 u93 93) u117 117),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2274,Z6484,Z2274,Z2274⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩,⟨⟨Z440,(R (R (R Z5111 u84 84) u93 93) u117 117),Z440,Z440⟩,⟨Z1553,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z6749 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7824 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z689,Z5267,Z689,Z689⟩,⟨Z1779,(R Z5821 u109 109),Z1779,Z1779⟩,⟨(R Z2848 u23 23),(R Z6896 u104 104),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3864⟩,⟨⟨Z917,(R Z5385 u90 90),Z917,Z917⟩,⟨(R u57 Z2093 57),Z6168,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,Z7149,Z3071,Z3071⟩,(R (R (R (R Z4841 u36 36) u76 76) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5010,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5570 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2390 126),Z6580,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z7558 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z503,(R (R Z5171 u84 84) u109 109),Z503,Z503⟩,⟨Z1606,(R (R Z5701 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2625,(R (R Z6788 u68 68) u104 104),Z2625,Z2625⟩,Z3737⟩,⟨⟨(R u7 Z722 7),(R Z5317 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R Z5847 u117 117),Z1894,Z1894⟩,⟨(R u116 Z2917 116),Z6955,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4313 u93 93)⟩,⟨⟨Z1041,(R (R Z5414 u90 90) u117 117),Z1041,Z1041⟩,⟨Z2166,Z6244,Z2166,Z2166⟩,⟨Z3231,Z7219,Z3231,Z3231⟩,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4904 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,(R (R Z5453 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2222,Z6336,Z2222,Z2222⟩,⟨Z3328,Z7316,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),Z5048,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5644,Z1386,Z1386⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),Z6692,(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩,⟨⟨Z561,(R Z5203 u90 90),Z561,Z561⟩,⟨(R u65 Z1694 65),Z5752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2703 116),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3789⟩,⟨⟨(R u1 Z823 1),(R (R Z5338 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R Z6008 u68 68),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z7050,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4942 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2245,Z6428,Z2245,Z2245⟩,⟨Z3378,Z7430,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5081 u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1461,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1461,Z1461⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6733 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3645,(R (R Z7743 u28 28) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z653,(R Z5229 u93 93),Z653,Z653⟩,⟨Z1746,(R Z5791 u109 109),Z1746,Z1746⟩,⟨(R u126 Z2816 126),Z6884,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩,⟨⟨Z884,(R (R (R Z5362 u36 36) u90 90) u100 100),Z884,Z884⟩,⟨(R u7 Z1996 7),Z6104,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z7104,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1210 87),(R Z5546 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2291 u76 76),Z6508,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3445,Z7515,Z3445,Z3445⟩⟩,⟨⟨Z459,(R (R (R Z5127 u36 36) u84 84) u100 100),Z459,Z459⟩,⟨Z1560,(R (R (R Z5686 u36 36) u100 100) u109 109),Z1560,Z1560⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6754 u28 28) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3710⟩,⟨⟨(R Z699 u94 94),Z5292,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1791,(R (R Z5828 u109 109) u117 117),Z1791,Z1791⟩,⟨Z2856,Z6903,Z2856,Z2856⟩,Z3880⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7167,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R (R Z4845 u36 36) u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨Z269,Z5016,Z269,Z269⟩,⟨Z1359,(R Z5578 u93 93),Z1359,Z1359⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨Z3509,Z7574,Z3509,Z3509⟩⟩,⟨⟨Z518,(R Z5184 u84 84),Z518,Z518⟩,⟨Z1637,(R (R Z5705 u36 36) u100 100),Z1637,Z1637⟩,⟨(R u116 Z2640 116),(R (R Z6796 u28 28) u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3756⟩,⟨⟨Z770,(R Z5321 u90 90),Z770,Z770⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5856,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4645 u109 109)⟩,⟨⟨(R Z1049 u23 23),(R Z5421 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2177,Z6260,Z2177,Z2177⟩,⟨(R (R Z3235 u61 61) u64 64),Z7226,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4871 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4917 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1123 u94 94),(R (R Z5484 u109 109) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2226,Z6356,Z2226,Z2226⟩,⟨Z3339,(R Z7358 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),Z5055,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R (R Z5653 u36 36) u100 100),Z1391,Z1391⟩,⟨Z2459,(R Z6715 u68 68),Z2459,Z2459⟩,⟨Z3579,(R Z7648 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z609,(R Z5208 u93 93),Z609,Z609⟩,⟨(R u65 Z1701 65),Z5768,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6852 u68 68),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3805⟩,⟨⟨(R u65 Z847 65),(R (R Z5348 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1973 u104 104),(R Z6028 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7069,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4947 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R (R (R Z5526 u36 36) u93 93) u100 100),Z1182,Z1182⟩,⟨Z2252,Z6448,Z2252,Z2252⟩,⟨Z3385,(R Z7449 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2512 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R (R Z7759 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z663,(R (R Z5235 u36 36) u100 100),Z663,Z663⟩,⟨Z1758,Z5804,Z1758,Z1758⟩,⟨Z2826,Z6888,Z2826,Z2826⟩,Z3840⟩,⟨⟨Z897,(R Z5375 u90 90),Z897,Z897⟩,⟨(R Z2052 u36 36),Z6120,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3047 121),(R (R Z7132 u28 28) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4825 u76 76) u93 93)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4994 u36 36) u100 100) u109 109),Z158,Z158⟩,⟨Z1235,(R Z5558 u93 93),Z1235,Z1235⟩,⟨Z2306,Z6524,Z2306,Z2306⟩,⟨Z3469,(R (R Z7526 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5133 u36 36) u84 84) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1577 u23 23),(R (R Z5690 u36 36) u100 100),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u116 Z2589 116),(R Z6775 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3719⟩,⟨⟨(R Z704 u94 94),Z5304,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5834 u109 109) u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6909,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,Z3884⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5397 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2131 u109 109),Z6208,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3120 u128 128),Z7193,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨Z292,Z5022,Z292,Z292⟩,⟨(R Z1365 u28 28),(R Z5585 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2408,Z6628,Z2408,Z2408⟩,⟨Z3521,(R Z7588 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z5189 u84 84) u117 117),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1653 u94 94),Z5714,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2645 116),(R Z6805 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3760⟩,⟨⟨Z779,(R Z5326 u90 90),Z779,Z779⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5960 u68 68),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6996 u28 28) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z1077,(R (R Z5427 u93 93) u117 117),Z1077,Z1077⟩,⟨Z2186,(R Z6276 u104 104),Z2186,Z2186⟩,⟨(R Z3259 u128 128),Z7245,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R Z4882 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4925 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),Z5502,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2236,Z6392,Z2236,Z2236⟩,⟨Z3353,Z7398,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5065 u84 84) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5659 u36 36) u100 100) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6720 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3613,Z7708,Z3613,Z3613⟩⟩,⟨⟨Z623,Z5221,Z623,Z623⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6860 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3822⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5354 u36 36) u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z6040,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7084,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4956,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1198,Z1198⟩,⟨Z2261,Z6468,Z2261,Z2261⟩,⟨Z3415,Z7476,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5678 u36 36) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2535 121),(R (R Z6743 u68 68) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,(R Z7808 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z680,(R (R (R Z5254 u36 36) u100 100) u117 117),Z680,Z680⟩,⟨(R Z1762 u100 100),(R Z5817 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2836,Z6892,Z2836,Z2836⟩,Z3860⟩,⟨⟨(R Z913 u84 84),(R Z5380 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2083,Z6144,Z2083,Z2083⟩,⟨(R u121 Z3057 121),Z7141,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4999 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u121 Z1276 121),(R (R Z5563 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6560 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,Z7542,Z3489,Z3489⟩⟩,⟨⟨(R Z491 u90 90),(R Z5146 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1586,(R (R (R Z5694 u36 36) u100 100) u117 117),Z1586,Z1586⟩,⟨(R u116 Z2602 116),(R (R Z6783 u28 28) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3729⟩,⟨⟨(R u7 Z714 7),Z5311,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,Z5842,Z1879,Z1879⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6919,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4121 u84 84)⟩,⟨⟨Z982,(R Z5407 u90 90),Z982,Z982⟩,⟨(R (R Z2157 u46 46) u58 58),Z6224,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7204,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5032 u109 109) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1370,(R (R Z5591 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2417,Z6652,Z2417,Z2417⟩,⟨Z3545,(R (R Z7592 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z547,(R Z5195 u90 90),Z547,Z547⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5728 u109 109) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2651,(R Z6817 u68 68),Z2651,Z2651⟩,Z3776⟩,⟨⟨Z800,(R (R Z5330 u90 90) u93 93),Z800,Z800⟩,⟨Z1931,(R Z5976 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z7033,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4742 u76 76)⟩,⟨⟨(R u30 Z1087 30),(R (R Z5443 u36 36) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2194,Z6296,Z2194,Z2194⟩,⟨Z3317,Z7266,Z3317,Z3317⟩,(R Z4888 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4895 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R (R Z5449 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2212,Z6324,Z2212,Z2212⟩,⟨Z3322,Z7291,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z311 7),Z5040,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1376,Z5616,Z1376,Z1376⟩,⟨Z2433,(R Z6676 u104 104),Z2433,Z2433⟩,⟨Z3564,Z7609,Z3564,Z3564⟩⟩,⟨⟨Z555,(R (R Z5200 u90 90) u109 109),Z555,Z555⟩,⟨(R u1 Z1675 1),Z5738,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2693 116),(R Z6832 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3784⟩,⟨⟨Z811,(R (R Z5335 u90 90) u93 93),Z811,Z811⟩,⟨Z1957,(R Z5996 u68 68),Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z7043 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4938 u90 90) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2241,(R Z6412 u28 28),Z2241,Z2241⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z395 1),(R Z5072 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u30 Z1449 30),(R (R Z5665 u36 36) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6728 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3641,Z7727,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5226 u93 93),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R Z1738 u36 36),(R Z5785 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2812 126),(R (R Z6875 u68 68) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3827⟩,⟨⟨Z877,(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),Z877,Z877⟩,⟨(R u7 Z1992 7),Z6068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z7096,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4801 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4972 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1206 u23 23),(R Z5541 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2280,Z6492,Z2280,Z2280⟩,⟨Z3428,Z7497,Z3428,Z3428⟩⟩,⟨⟨Z452,(R (R Z5112 u84 84) u93 93),Z452,Z452⟩,⟨Z1554,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z1554,Z1554⟩,⟨(R Z2556 u117 117),(R Z6750 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,(R Z7834 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z691,Z5271,Z691,Z691⟩,⟨(R Z1787 u36 36),(R Z5822 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2849 u23 23),Z6897,(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z3866⟩,⟨⟨Z926,(R Z5389 u90 90),Z926,Z926⟩,⟨(R u57 Z2095 57),Z6172,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7155,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R (R Z4842 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,Z5012,Z247,Z247⟩,⟨Z1341,(R Z5571 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2391 126),(R Z6584 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z7561,Z3503,Z3503⟩⟩,⟨⟨Z514,(R Z5172 u84 84),Z514,Z514⟩,⟨(R u30 Z1608 30),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2632,(R Z6789 u68 68),Z2632,Z2632⟩,Z3738⟩,⟨⟨(R u7 Z723 7),(R Z5318 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,(R Z5848 u117 117),Z1895,Z1895⟩,⟨(R (R Z2928 u104 104) u128 128),Z6956,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z1044 u23 23),(R Z5416 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2171,Z6248,Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),Z7220,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4867 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4905 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1115,Z5454,Z1115,Z1115⟩,⟨Z2223,Z6340,Z2223,Z2223⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),Z5050,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z5647 u117 117),Z1388,Z1388⟩,⟨(R (R Z2452 u79 79) u103 103),Z6700,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3574,Z7629,Z3574,Z3574⟩⟩,⟨⟨Z564,(R (R Z5204 u90 90) u117 117),Z564,Z564⟩,⟨(R u65 Z1695 65),Z5756,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z6844 u28 28) u68 68),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3792⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1969,(R (R Z6012 u68 68) u104 104),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z7054,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4767 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4943 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2246,(R Z6432 u104 104),Z2246,Z2246⟩,⟨Z3380,(R Z7445 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,(R (R Z5669 u36 36) u100 100),Z1464,Z1464⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6734 u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3647,(R Z7744 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z654,(R Z5230 u93 93),Z654,Z654⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3833⟩,⟨⟨Z885,(R Z5370 u90 90),Z885,Z885⟩,⟨(R u7 Z1997 7),Z6108,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z7114,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4818 u76 76) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1212 87),(R (R Z5547 u93 93) u117 117),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6512,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩,⟨⟨Z461,(R (R (R Z5128 u36 36) u84 84) u100 100),Z461,Z461⟩,⟨Z1566,(R (R Z5687 u36 36) u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6755 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3713⟩,⟨⟨(R Z701 u94 94),Z5296,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1805,(R Z5829 u109 109),Z1805,Z1805⟩,⟨(R u87 Z2858 87),Z6904,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z3881⟩,⟨⟨(R Z943 u23 23),(R (R Z5394 u90 90) u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u121 Z2119 121),Z6188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3105 116),Z7179,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R (R Z4846 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z270,(R Z5017 u117 117),Z270,Z270⟩,⟨(R Z1362 u28 28),(R Z5580 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2402,Z6604,Z2402,Z2402⟩,⟨Z3515,(R Z7578 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z519,(R Z5186 u84 84),Z519,Z519⟩,⟨Z1638,(R (R Z5706 u36 36) u100 100),Z1638,Z1638⟩,⟨(R u116 Z2642 116),(R Z6799 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3757⟩,⟨⟨Z771,(R Z5322 u90 90),Z771,Z771⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5863 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2945 57),Z6978,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4707⟩,⟨⟨(R u87 Z1050 87),(R (R Z5423 u93 93) u109 109),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2180,Z6264,Z2180,Z2180⟩,⟨Z3256,Z7227,Z3256,Z3256⟩,(R Z4875 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4921 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1124 u94 94),(R Z5487 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2230,(R Z6364 u28 28),Z2230,Z2230⟩,⟨Z3341,Z7366,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5057 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1392,Z1392⟩,⟨Z2463,(R Z6716 u68 68),Z2463,Z2463⟩,⟨Z3608,(R Z7691 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z615,(R (R Z5210 u36 36) u100 100),Z615,Z615⟩,⟨(R u65 Z1703 65),Z5771,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6857 u68 68),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3806⟩,⟨⟨(R u65 Z851 65),(R Z5350 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u104 104),Z6030,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4948 u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1193,Z1193⟩,⟨Z2254,Z6452,Z2254,Z2254⟩,⟨Z3386,Z7457,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5673 u36 36) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2518 57),(R Z6739 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R (R Z7762 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5247 u36 36) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1759 u100 100),Z5806,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2827,Z6889,Z2827,Z2827⟩,Z3854⟩,⟨⟨Z909,(R Z5376 u90 90),Z909,Z909⟩,⟨(R Z2053 u36 36),Z6124,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3048 121),(R Z7133 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4826 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z162,(R (R Z4995 u36 36) u100 100),Z162,Z162⟩,⟨(R u57 Z1239 57),(R (R Z5559 u93 93) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6532,Z2310,Z2310⟩,⟨Z3471,(R Z7527 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1578 u23 23),(R (R Z5691 u36 36) u100 100),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u116 Z2590 116),(R Z6779 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3722⟩,⟨⟨(R u7 Z707 7),Z5306,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5836 u109 109),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2878,Z6911,Z2878,Z2878⟩,Z3885⟩,⟨⟨Z971,(R Z5401 u90 90),Z971,Z971⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7198,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨Z293,Z5024,Z293,Z293⟩,⟨(R Z1366 u28 28),(R (R Z5587 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2411,Z6632,Z2411,Z2411⟩,⟨Z3522,(R Z7589 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5191 u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5719,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),(R (R Z6808 u28 28) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3762⟩,⟨⟨Z780,(R (R Z5327 u90 90) u93 93),Z780,Z780⟩,⟨Z1924,(R Z5964 u68 68),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z6997 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u30 Z1078 30),(R Z5428 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2187,Z6280,Z2187,Z2187⟩,⟨(R Z3260 u128 128),(R Z7253 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4927,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5503 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2237,Z6400,Z2237,Z2237⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R Z5066 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5661 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6723 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3620,Z7709,Z3620,Z3620⟩⟩,⟨⟨Z625,(R Z5222 u93 93),Z625,Z625⟩,⟨Z1729,(R Z5779 u117 117),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6865 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3823⟩,⟨⟨Z859,(R (R (R (R Z5355 u36 36) u90 90) u100 100) u109 109),Z859,Z859⟩,⟨(R u7 Z1984 7),Z6048,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7087,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4966 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1200,Z1200⟩,⟨(R Z2264 u36 36),Z6472,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3422,(R Z7479 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5108 u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5679 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2541 121),(R Z6744 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,Z7814,Z3672,Z3672⟩⟩,⟨⟨Z682,(R (R Z5255 u36 36) u100 100),Z682,Z682⟩,⟨Z1763,(R Z5818 u109 109),Z1763,Z1763⟩,⟨Z2837,Z6893,Z2837,Z2837⟩,Z3861⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5381 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z6148,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),Z7146,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4838 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5000 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5565 u93 93) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6568 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z7543,Z3491,Z3491⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5167 u84 84) u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u87 Z1588 87),(R (R Z5696 u36 36) u100 100),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2605,(R Z6784 u68 68),Z2605,Z2605⟩,Z3732⟩,⟨⟨(R u7 Z716 7),(R (R Z5313 u90 90) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,(R Z5843 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6932,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5409 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6232,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7211,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5034 u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1372,(R (R Z5592 u36 36) u100 100),Z1372,Z1372⟩,⟨Z2418,(R Z6656 u104 104),Z2418,Z2418⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z548,(R (R (R Z5196 u36 36) u90 90) u100 100),Z548,Z548⟩,⟨Z1659,(R Z5729 u109 109),Z1659,Z1659⟩,⟨Z2655,(R Z6818 u68 68),Z2655,Z2655⟩,Z3778⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5331 u90 90) u93 93),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1937,(R Z5980 u68 68),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z7038,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4745 u76 76)⟩,⟨⟨Z1088,(R (R Z5444 u36 36) u100 100),Z1088,Z1088⟩,⟨Z2196,Z6300,Z2196,Z2196⟩,⟨Z3318,(R Z7267 u104 104),Z3318,Z3318⟩,(R Z4889 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4897 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1109,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1109,Z1109⟩,⟨Z2219,Z6328,Z2219,Z2219⟩,⟨Z3324,Z7293,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z315 7),Z5041,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1377,(R Z5631 u109 109),Z1377,Z1377⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z6680 u104 104),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3568,(R Z7623 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z557,(R Z5201 u90 90),Z557,Z557⟩,⟨(R u65 Z1689 65),(R Z5748 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),(R Z6835 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3786⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,(R Z6000 u68 68),Z1959,Z1959⟩,⟨(R u121 Z2959 121),Z7044,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4939 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5511 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨Z3375,Z7419,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u30 Z1450 30),(R (R Z5666 u36 36) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2503 u128 128),(R Z6731 u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3642,Z7729,Z3642,Z3642⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R Z5227 u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1743,Z5787,Z1743,Z1743⟩,⟨(R u126 Z2813 126),(R Z6878 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3828⟩,⟨⟨Z879,(R (R (R Z5360 u36 36) u90 90) u100 100),Z879,Z879⟩,⟨(R u7 Z1993 7),(R Z6084 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z7097 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4973 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1207 u23 23),(R Z5542 u93 93),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R Z2289 u100 100),(R Z6496 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3430,Z7508,Z3430,Z3430⟩⟩,⟨⟨Z453,(R (R Z5113 u84 84) u93 93),Z453,Z453⟩,⟨Z1556,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1556,Z1556⟩,⟨Z2560,(R Z6751 u68 68),Z2560,Z2560⟩,⟨Z3707,Z7837,Z3707,Z3707⟩⟩,⟨⟨Z693,(R Z5287 u109 109),Z693,Z693⟩,⟨(R Z1788 u36 36),(R Z5825 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2850 u23 23),Z6898,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3868⟩,⟨⟨(R Z938 u23 23),(R (R Z5390 u90 90) u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u57 Z2099 57),Z6176,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7158 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4843 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5013 u109 109),Z267,Z267⟩,⟨Z1352,(R Z5576 u93 93),Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z6588,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z7563,Z3505,Z3505⟩⟩,⟨⟨Z515,(R Z5182 u84 84),Z515,Z515⟩,⟨(R u30 Z1609 30),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2634 u52 52),(R Z6794 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3739⟩,⟨⟨(R u7 Z725 7),(R (R Z5319 u90 90) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z5849 u117 117),Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4403 u93 93)⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2173,Z6252,Z2173,Z2173⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7222 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4868 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1118,Z5458,Z1118,Z1118⟩,⟨Z2224,Z6348,Z2224,Z2224⟩,⟨Z3335,Z7339,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R Z5052 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z5649 u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z6708,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3575,(R Z7633 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z599,(R Z5205 u90 90),Z599,Z599⟩,⟨(R u65 Z1698 65),Z5759,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z6845 u28 28) u68 68),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3801⟩,⟨⟨(R u65 Z843 65),(R Z5342 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1971 u104 104),(R Z6016 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2963 121),Z7055,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4945 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2248,Z6436,Z2248,Z2248⟩,⟨Z3382,(R Z7447 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5085 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5670 u36 36) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2507,(R Z6735 u68 68),Z2507,Z2507⟩,⟨Z3649,(R (R Z7754 u28 28) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z657,(R (R Z5231 u93 93) u117 117),Z657,Z657⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R Z2821 u117 117),Z6886,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3835⟩,⟨⟨Z887,(R Z5371 u90 90),Z887,Z887⟩,⟨Z2038,Z6112,Z2038,Z2038⟩,⟨(R u121 Z3045 121),Z7124,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4991 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1217 87),(R Z5548 u93 93),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6516 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3447,(R Z7522 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z473,(R (R (R (R Z5130 u36 36) u84 84) u100 100) u109 109),Z473,Z473⟩,⟨Z1569,(R (R Z5688 u36 36) u100 100),Z1569,Z1569⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6760 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3716⟩,⟨⟨(R Z702 u94 94),Z5302,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5831 u109 109),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u87 Z2860 87),Z6905,(R u87 Z2860 87),(R u87 Z2860 87)⟩,Z3882⟩,⟨⟨Z958,(R (R Z5395 u90 90) u109 109),Z958,Z958⟩,⟨(R u121 Z2123 121),Z6192,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z3106 116),Z7185,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R (R Z4847 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z290,Z5019,Z290,Z290⟩,⟨(R Z1363 u28 28),(R (R Z5581 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R Z6612 u104 104),Z2404,Z2404⟩,⟨Z3517,Z7581,Z3517,Z3517⟩⟩,⟨⟨Z535,(R (R Z5187 u84 84) u117 117),Z535,Z535⟩,⟨Z1640,(R (R Z5707 u36 36) u100 100),Z1640,Z1640⟩,⟨(R u116 Z2643 116),(R (R Z6801 u68 68) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3758⟩,⟨⟨Z774,(R (R Z5323 u90 90) u117 117),Z774,Z774⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z5867,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z6988,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5424 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2183,Z6268,Z2183,Z2183⟩,⟨Z3257,Z7241,Z3257,Z3257⟩,(R (R Z4876 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4923 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1126 u94 94),Z5496,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2233,Z6368,Z2233,Z2233⟩,⟨Z3351,Z7367,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5059 u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R (R Z5656 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2472,(R Z6717 u68 68),Z2472,Z2472⟩,⟨Z3610,(R (R Z7692 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨Z620,Z5212,Z620,Z620⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R (R Z6858 u68 68) u104 104),Z2735,Z2735⟩,Z3818⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5352 u36 36) u90 90) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7078,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4950 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1194,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1194,Z1194⟩,⟨Z2255,(R Z6456 u28 28),Z2255,Z2255⟩,⟨Z3388,Z7464,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5104 u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5674 u36 36) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2521 57),(R Z6740 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3665,(R Z7763 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5248 u36 36) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1760 u100 100),(R Z5807 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2828,Z6890,Z2828,Z2828⟩,Z3858⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5377 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2054,Z6128,Z2054,Z2054⟩,⟨(R u121 Z3055 121),(R Z7134 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4996 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1242 57),(R (R Z5561 u93 93) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R Z6536 u28 28),Z2313,Z2313⟩,⟨Z3472,(R Z7528 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5136 u36 36) u84 84) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1579 u23 23),(R (R Z5692 u36 36) u100 100),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u116 Z2598 116),(R Z6780 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3725⟩,⟨⟨(R u7 Z710 7),(R Z5307 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5838,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2888,(R Z6912 u104 104),Z2888,Z2888⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z973,(R Z5402 u90 90),Z973,Z973⟩,⟨Z2145,(R Z6216 u104 104),Z2145,Z2145⟩,⟨(R u126 Z3197 126),Z7202,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5029 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1368,(R (R Z5588 u36 36) u100 100),Z1368,Z1368⟩,⟨Z2412,(R Z6636 u104 104),Z2412,Z2412⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5193 u90 90),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5726 u109 109),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2647 116),(R Z6811 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3763⟩,⟨⟨Z782,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z782,Z782⟩,⟨Z1925,(R Z5968 u68 68),Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z7023,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4739 u36 36) u76 76) u100 100)⟩,⟨⟨Z1079,(R Z5430 u93 93),Z1079,Z1079⟩,⟨Z2188,Z6284,Z2188,Z2188⟩,⟨(R Z3261 u128 128),Z7261,(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4884 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4929 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5505 u117 117),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2238,Z6404,Z2238,Z2238⟩,⟨Z3357,(R Z7401 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z387,(R Z5068 u84 84),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5662 u36 36) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2484,(R Z6725 u68 68),Z2484,Z2484⟩,⟨Z3632,Z7715,Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1730,Z5780,Z1730,Z1730⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6869 u68 68) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩,⟨⟨Z864,(R (R (R Z5356 u36 36) u90 90) u100 100),Z864,Z864⟩,⟨(R u7 Z1986 7),Z6052,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R Z5532 u93 93),Z1201,Z1201⟩,⟨Z2269,(R Z6476 u104 104),Z2269,Z2269⟩,⟨Z3424,Z7483,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5109 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2542 121),(R Z6745 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z7818 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z683,(R (R Z5256 u36 36) u100 100),Z683,Z683⟩,⟨(R Z1764 u100 100),(R (R Z5819 u109 109) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2839,Z6894,Z2839,Z2839⟩,Z3862⟩,⟨⟨(R Z915 u90 90),(R (R Z5382 u90 90) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2089 57),(R Z6152 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z7147 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4839 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5001 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5567 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2386 126),Z6572,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z7549,Z3498,Z3498⟩⟩,⟨⟨Z499,(R (R (R Z5168 u84 84) u109 109) u117 117),Z499,Z499⟩,⟨(R u87 Z1597 87),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2611,(R Z6785 u68 68),Z2611,Z2611⟩,Z3733⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5315 u36 36) u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,Z5845,Z1888,Z1888⟩,⟨(R u116 Z2905 116),Z6933,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4171 u84 84)⟩,⟨⟨Z1023,(R Z5411 u90 90),Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z6236,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7216,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5035 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1373,(R (R Z5593 u36 36) u100 100),Z1373,Z1373⟩,⟨Z2425,Z6660,Z2425,Z2425⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z550,(R Z5197 u90 90),Z550,Z550⟩,⟨(R u1 Z1663 1),(R Z5731 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R (R Z6819 u28 28) u68 68),Z2656,Z2656⟩,Z3780⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z5332 u90 90) u93 93) u109 109),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5984 u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7039,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u30 Z1093 30),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2198,Z6304,Z2198,Z2198⟩,⟨Z3319,(R Z7278 u104 104),Z3319,Z3319⟩,(R (R Z4890 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4899 u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1112,(R (R Z5452 u36 36) u100 100),Z1112,Z1112⟩,⟨Z2220,(R Z6332 u104 104),Z2220,Z2220⟩,⟨Z3326,Z7294,Z3326,Z3326⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5045,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6688 u104 104),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3569,(R Z7624 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z559,(R Z5202 u90 90),Z559,Z559⟩,⟨(R u65 Z1692 65),Z5750,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2697 116),(R (R Z6842 u28 28) u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3787⟩,⟨⟨(R u1 Z817 1),(R (R Z5337 u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1960,(R Z6004 u68 68),Z1960,Z1960⟩,⟨(R u121 Z2960 121),Z7049,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4940 u36 36) u90 90) u100 100),Z35,Z35⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2243,Z6424,Z2243,Z2243⟩,⟨Z3376,Z7422,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1455 30),(R (R Z5667 u36 36) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6732 u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3644,(R Z7737 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z652,(R Z5228 u93 93),Z652,Z652⟩,⟨Z1744,(R Z5790 u109 109),Z1744,Z1744⟩,⟨(R u126 Z2815 126),(R Z6880 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3829⟩,⟨⟨Z882,(R (R (R Z5361 u36 36) u90 90) u100 100),Z882,Z882⟩,⟨(R u7 Z1995 7),Z6100,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z7103,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4975 u93 93) u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1208,(R Z5544 u93 93),Z1208,Z1208⟩,⟨(R (R Z2290 u76 76) u100 100),Z6500,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z456,(R (R Z5114 u84 84) u93 93),Z456,Z456⟩,⟨Z1557,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1557,Z1557⟩,⟨Z2570,(R Z6753 u68 68),Z2570,Z2570⟩,⟨Z3708,Z7839,Z3708,Z3708⟩⟩,⟨⟨Z696,(R (R Z5288 u109 109) u117 117),Z696,Z696⟩,⟨(R Z1790 u36 36),(R Z5827 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2851 u23 23),Z6900,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z3875⟩,⟨⟨(R Z940 u23 23),(R (R Z5392 u90 90) u109 109),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2112 121),Z6180,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7163 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4844 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z268,Z5015,Z268,Z268⟩,⟨Z1358,(R (R Z5577 u93 93) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6592,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z517,(R (R Z5183 u84 84) u117 117),Z517,Z517⟩,⟨Z1614,(R (R (R Z5704 u36 36) u100 100) u117 117),Z1614,Z1614⟩,⟨(R Z2635 u52 52),(R Z6795 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨Z758,(R Z5320 u90 90),Z758,Z758⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z5854,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6968,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4603⟩,⟨⟨(R Z1047 u23 23),(R Z5420 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2175,(R Z6256 u28 28),Z2175,Z2175⟩,⟨(R (R Z3234 u61 61) u64 64),Z7223,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4869 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4915 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1121,Z5470,Z1121,Z1121⟩,⟨Z2225,Z6352,Z2225,Z2225⟩,⟨Z3337,(R (R Z7357 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R Z5053 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,Z5651,Z1390,Z1390⟩,⟨Z2454,(R Z6713 u68 68),Z2454,Z2454⟩,⟨Z3577,Z7639,Z3577,Z3577⟩⟩,⟨⟨Z602,(R Z5207 u90 90),Z602,Z602⟩,⟨(R u65 Z1700 65),(R Z5765 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6847 u28 28) u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3803⟩,⟨⟨(R u65 Z845 65),(R Z5346 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1972 u104 104),(R Z6020 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2964 121),Z7068,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4772 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4946 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1177 87),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2249,Z6440,Z2249,Z2249⟩,⟨Z3384,(R (R Z7448 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5087 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5671 u36 36) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2509 57),(R Z6737 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7755 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u30 Z658 30),(R Z5232 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1757,Z5802,Z1757,Z1757⟩,⟨Z2825,Z6887,Z2825,Z2825⟩,Z3837⟩,⟨⟨Z889,(R Z5372 u90 90),Z889,Z889⟩,⟨Z2044,Z6116,Z2044,Z2044⟩,⟨(R u121 Z3046 121),(R Z7128 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4992 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1223,(R Z5550 u93 93),Z1223,Z1223⟩,⟨(R (R Z2294 u76 76) u100 100),Z6520,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3449,(R Z7523 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z484,(R (R (R Z5132 u36 36) u84 84) u100 100),Z484,Z484⟩,⟨(R Z1574 u23 23),(R (R (R Z5689 u36 36) u100 100) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6764 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R Z703 u94 94),(R Z5303 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5832 u109 109) u117 117),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u87 Z2869 87),Z6906,(R u87 Z2869 87),(R u87 Z2869 87)⟩,Z3883⟩,⟨⟨(R u87 Z961 87),(R (R Z5396 u90 90) u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u121 Z2125 121),Z6200,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3117 116),Z7188,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R (R Z4848 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z291,(R Z5021 u109 109),Z291,Z291⟩,⟨(R Z1364 u28 28),(R (R Z5583 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,Z6620,Z2407,Z2407⟩,⟨Z3519,Z7584,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z5188 u84 84) u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1649,Z5712,Z1649,Z1649⟩,⟨(R u116 Z2644 116),(R Z6802 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3759⟩,⟨⟨Z777,(R Z5324 u90 90),Z777,Z777⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5956 u68 68),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6989,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4734 u76 76)⟩,⟨⟨Z1076,(R Z5426 u93 93),Z1076,Z1076⟩,⟨Z2185,Z6272,Z2185,Z2185⟩,⟨(R Z3258 u128 128),Z7244,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R (R Z4881 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4924,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1127 u94 94),(R Z5499 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2234,Z6376,Z2234,Z2234⟩,⟨Z3352,Z7394,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5061 u36 36) u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R (R Z5658 u36 36) u100 100),Z1427,Z1427⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6719 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3611,(R Z7696 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z621,Z5216,Z621,Z621⟩,⟨Z1706,Z5773,Z1706,Z1706⟩,⟨Z2738,(R Z6859 u68 68),Z2738,Z2738⟩,Z3821⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1976 u104 104),Z6036,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4954 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1195,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1195,Z1195⟩,⟨Z2258,Z6460,Z2258,Z2258⟩,⟨Z3390,Z7475,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5105 u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2522 57),(R Z6742 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3670,(R Z7765 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z679,(R (R Z5253 u36 36) u100 100),Z679,Z679⟩,⟨(R Z1761 u100 100),Z5810,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2830,(R Z6891 u28 28),Z2830,Z2830⟩,Z3859⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5378 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2055 u36 36),Z6136,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3056 121),(R Z7136 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4997 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u57 Z1248 57),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6554 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3473,Z7535,Z3473,Z3473⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5137 u36 36) u84 84) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u87 Z1584 87),(R (R Z5693 u36 36) u100 100),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u116 Z2599 116),(R Z6782 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3727⟩,⟨⟨(R u7 Z713 7),(R Z5309 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6918,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4105 u117 117)⟩,⟨⟨Z976,(R Z5406 u90 90),Z976,Z976⟩,⟨Z2151,Z6220,Z2151,Z2151⟩,⟨(R u126 Z3198 126),Z7203,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5031 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1369,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1369,Z1369⟩,⟨Z2413,Z6644,Z2413,Z2413⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5194 u90 90) u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5727 u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2649 116),(R Z6814 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3775⟩,⟨⟨Z783,(R (R Z5329 u90 90) u93 93),Z783,Z783⟩,⟨Z1928,(R Z5972 u68 68),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z7031,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4741 u76 76)⟩,⟨⟨Z1082,(R Z5439 u117 117),Z1082,Z1082⟩,⟨Z2189,Z6292,Z2189,Z2189⟩,⟨Z3263,Z7262,Z3263,Z3263⟩,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4931,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5506,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2239,Z6408,Z2239,Z2239⟩,⟨Z3359,Z7407,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5069 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5663 u36 36) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2487,(R (R Z6726 u68 68) u104 104),Z2487,Z2487⟩,⟨Z3633,(R Z7723 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5224 u93 93),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1734 u36 36),Z5782,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2745 u61 61),(R Z6870 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3825⟩,⟨⟨Z866,(R (R (R Z5357 u36 36) u90 90) u100 100),Z866,Z866⟩,⟨(R u7 Z1987 7),Z6056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z7091,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4969 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u23 23),(R Z5535 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2271,Z6480,Z2271,Z2271⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z436,(R (R Z5110 u84 84) u93 93),Z436,Z436⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5681 u36 36) u100 100) u109 109),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2547 121),(R Z6747 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z7820,Z3690,Z3690⟩⟩,⟨⟨Z687,(R (R Z5257 u36 36) u100 100),Z687,Z687⟩,⟨Z1765,(R Z5820 u109 109),Z1765,Z1765⟩,⟨Z2842,Z6895,Z2842,Z2842⟩,Z3863⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5383 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),Z6160,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3060 121),Z7148,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4840 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5007,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1305 30),(R (R Z5568 u93 93) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2388 126),Z6576,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z7553,Z3500,Z3500⟩⟩,⟨⟨Z500,(R (R Z5169 u84 84) u109 109),Z500,Z500⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z5699 u36 36) u100 100),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2613,(R Z6787 u68 68),Z2613,Z2613⟩,Z3735⟩,⟨⟨(R u7 Z720 7),(R Z5316 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z5846,Z1893,Z1893⟩,⟨(R u116 Z2911 116),(R Z6936 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4295 u90 90)⟩,⟨⟨Z1032,(R (R Z5413 u90 90) u117 117),Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),Z6240,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3211,(R Z7217 u28 28),Z3211,Z3211⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5036,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1374,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1374,Z1374⟩,⟨Z2426,Z6664,Z2426,Z2426⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z551,(R Z5198 u90 90),Z551,Z551⟩,⟨(R u1 Z1666 1),Z5732,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,(R Z6825 u68 68),Z2659,Z2659⟩,Z3782⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5333 u90 90) u93 93),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5988 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z7040,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z1103,(R (R Z5447 u36 36) u100 100),Z1103,Z1103⟩,⟨Z2202,Z6308,Z2202,Z2202⟩,⟨Z3320,(R Z7283 u104 104),Z3320,Z3320⟩,(R Z4891 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29840 ok29840)
