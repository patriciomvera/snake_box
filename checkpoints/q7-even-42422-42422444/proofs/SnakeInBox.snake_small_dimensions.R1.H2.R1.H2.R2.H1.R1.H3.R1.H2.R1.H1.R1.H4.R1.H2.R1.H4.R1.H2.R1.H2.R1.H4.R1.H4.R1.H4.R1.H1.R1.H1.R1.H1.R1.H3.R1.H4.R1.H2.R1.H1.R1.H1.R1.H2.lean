import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s16537 : Store4 := (node (node (node (node (node (lf 155653) (lf 532533) (lf 3285391) (lf 1130507970141470742)) (node (lf 9887580933094851559428) (lf 1941645) (lf 1116978477548388380) (lf 1130525565012131902)) (node (lf 981871590588432522) (lf 61030076604459) (lf 8456306740) (lf 981871590588432522)) (node (lf 58827831877675) (lf 3449251) (lf 8456634440) (lf 58827831877675))) (node (node (lf 1335443) (lf 105565935550638) (lf 3359103) (lf 1130525562596212762)) (node (lf 95668115947654) (lf 1761367) (lf 100064014286888) (lf 1130534362850115672)) (node (lf 4228128799) (lf 1958062) (lf 8043645207327418089526) (lf 4228128799)) (node (lf 4228243499) (lf 3260687) (lf 1103473177297993736) (lf 4228243499))) (node (node (lf 10000375941) (lf 13624729795) (lf 126453166161978) (lf 1130511269615927332)) (node (lf 10256777031044682629126) (lf 52232909840411) (lf 1035922479140782124) (lf 8191327221019652587528)) (node (lf 1297054836638056464) (lf 2007269) (lf 105560632983610) (lf 1297054836638056464)) (node (lf 1573038) (lf 3260711) (lf 1130484879725854732) (lf 1573038))) (node (node (lf 9740061023700435124228) (lf 40136939708425) (lf 774704904928591900) (lf 1130511270018580522)) (node (lf 118759605059732) (lf 1876069) (lf 125351036928052) (lf 118759605059732)) (node (lf 94569074278532) (lf 2056411) (lf 125351439925306) (lf 94569074278532)) (node (lf 9076653869361651925158) (lf 3162439) (lf 137998641659924) (lf 9076653869361651925158)))) (node (node (node (lf 286739) (lf 434205) (lf 3457393) (lf 1130522263792844822)) (node (lf 11610988677) (lf 7449731147) (lf 8486484144393913319452) (lf 1103500669115629636)) (node (lf 2214830107) (lf 15906676909) (lf 119853881704500) (lf 2214830107)) (node (lf 90068884532267569981440010) (lf 3227913) (lf 1035947768177016922) (lf 90068884532267569981440010))) (node (node (lf 1089541) (lf 1581121) (lf 3473791) (lf 138000118136864)) (node (lf 1204243) (lf 9076798002144061571222) (lf 119853881704488) (lf 828744803935240200)) (node (lf 6375596059) (lf 24696987758) (lf 981884782781349942) (lf 6375596059)) (node (lf 7449600047) (lf 3211543) (lf 138001058430984) (lf 7449600047))) (node (node (lf 1105927) (lf 11953940559313576148996) (lf 9060728890) (lf 1130534359360454692)) (node (lf 14429905047) (lf 1826911) (lf 94566456180780) (lf 882806692101259286)) (node (lf 2885984291) (lf 8523800679) (lf 7516782650) (lf 2885984291)) (node (lf 34638307680295) (lf 3260715) (lf 1130493675819008012) (lf 34638307680295))) (node (node (lf 1138699) (lf 58829979639883) (lf 85769020932124) (lf 1130525563669954602)) (node (lf 32437539397651) (lf 1892455) (lf 136347495383092) (lf 32437539397651)) (node (lf 56628540153895) (lf 1720444884563640414) (lf 7517061178) (lf 56628540153895)) (node (lf 12953526455) (lf 3293511) (lf 1103489670777962516) (lf 12953526455)))) (node (node (node (lf 1106053) (lf 69823350956091) (lf 3375481) (lf 1130493676758532122)) (node (lf 385041) (lf 5839167571) (lf 1035913684658733084) (lf 1130514570432561222)) (node (lf 86321998758028) (lf 69826572574827) (lf 136347495776308) (lf 86321998758028)) (node (lf 1417261) (lf 3195149) (lf 119855224062042) (lf 1417261))) (node (node (lf 4630585349) (lf 1597507) (lf 9060286516) (lf 138001997414432)) (node (lf 10403111059) (lf 48934106603593) (lf 94565113954348) (lf 828753600028393480)) (node (lf 10671579287) (lf 2023669) (lf 100064014712886) (lf 10671579287)) (node (lf 1958063) (lf 3162395) (lf 1103490769484300296) (lf 1958063))) (node (node (lf 581639) (lf 98530627489893313900199942) (lf 1117010364392734806) (lf 1130511269750145062)) (node (lf 12416376969) (lf 14967038111) (lf 864791188308672564) (lf 7969885242734605287460)) (node (lf 11476983971) (lf 16712130775) (lf 116555346772026) (lf 11476983971)) (node (lf 65424633159703) (lf 3522871) (lf 1130507969470382092) (lf 65424633159703))) (node (node (lf 614411) (lf 12175328519692063694858) (lf 819740897981153308) (lf 138001998348358)) (node (lf 50031738707987) (lf 16040911015) (lf 963875879145439284) (lf 50031738707987)) (node (lf 88859811120685952352403462) (lf 3187075) (lf 981890280339488832) (lf 88859811120685952352403462)) (node (lf 4228341787) (lf 3391829) (lf 1130525562193559572) (lf 4228341787)))) (node (node (node (lf 1204359) (lf 96111964126363120197550110) (lf 3473785) (lf 1130507970409906202)) (node (lf 1302667) (lf 14430150867) (lf 3892740136) (lf 1130534361642156102)) (node (lf 10537304204) (lf 61030076833871) (lf 1035927976698921014) (lf 10537304204)) (node (lf 11611185293) (lf 3326221) (lf 1130485978969063432) (lf 11611185293))) (node (node (lf 9463472261) (lf 5570617411) (lf 100064886734902) (lf 1130494776941264932)) (node (lf 10537312389) (lf 1777879) (lf 819749694074175532) (lf 999900281473581064)) (node (lf 14966579351) (lf 2056419) (lf 981890277923356730) (lf 14966579351)) (node (lf 16040452263) (lf 3211553) (lf 1130522262853320712) (lf 16040452263))) (node (node (lf 1630343) (lf 117661100425350) (lf 119855828156506) (lf 1130525563401519142)) (node (lf 14564139157) (lf 7181475939) (lf 100064014286900) (lf 999907981276201030)) (node (lf 55528894308389) (lf 206716307161176) (lf 1035947767908483130) (lf 55528894308389)) (node (lf 105015777091751) (lf 3309887) (lf 1130525561656688652) (lf 105015777091751))) (node (node (lf 1663115) (lf 1941707) (lf 981870486714007580) (lf 1130511271360757822)) (node (lf 85232590957989897410068490) (lf 16711999717) (lf 105560632983604) (lf 85232590957989897410068490)) (node (lf 8486322024707295297670) (lf 3260675) (lf 126451354222664) (lf 8486322024707295297670)) (node (lf 532539) (lf 3375461) (lf 1130493676490096662) (lf 532539))))) (node (node (node (node (lf 286725) (lf 532525) (lf 3375473) (lf 1130511268676403222)) (node (lf 9887652990688889487364) (lf 129755929673868) (lf 85770363158556) (lf 1130534361105285182)) (node (lf 1286173) (lf 1630363545429098570) (lf 116556688949300) (lf 1286173)) (node (lf 90067113590792198824411146) (lf 3482023) (lf 981902373625217110) (lf 90067113590792198824411146))) (node (node (lf 1597587) (lf 105565935550622) (lf 3383707) (lf 1130534358689366042)) (node (lf 1140957193) (lf 48934106488855) (lf 119852807700520) (lf 1130534363252768862)) (node (lf 6375612447) (lf 16040902830) (lf 864791191127326774) (lf 6375612447)) (node (lf 7449468971) (lf 3293455) (lf 1130494775062216712) (lf 7449468971))) (node (node (lf 11074117765) (lf 1613893) (lf 7114014727) (lf 1130512369127571492)) (node (lf 10256777044238822162438) (lf 1558297154224275482) (lf 94565114003500) (lf 7231799298206673846292)) (node (lf 1297071879269629968) (lf 2007253) (lf 105561572507706) (lf 1297071879269629968)) (node (lf 3691421747) (lf 3309863) (lf 1130485979237498892) (lf 3691421747))) (node (node (lf 9740205138888510980100) (lf 48933166964745) (lf 774704906270769180) (lf 1130512369530224682)) (node (lf 118759605059720) (lf 195719848542276) (lf 126450682773556) (lf 118759605059720)) (node (lf 125355399856260) (lf 2056429) (lf 126450951569466) (lf 125355399856260)) (node (lf 9076653869361651925142) (lf 3211591) (lf 1130494775867523092) (lf 9076653869361651925142)))) (node (node (node (lf 548883) (lf 368669) (lf 3359091) (lf 1130525562327777302)) (node (lf 11611119757) (lf 6375989319) (lf 981870487788011548) (lf 1130522266879852612)) (node (lf 15944730714125) (lf 1941677) (lf 125351842578484) (lf 15944730714125)) (node (lf 95669055742090) (lf 3260681) (lf 1035947768579670106) (lf 95669055742090))) (node (node (lf 872488965) (lf 4362592289) (lf 3539327) (lf 16845832224)) (node (lf 1543675923) (lf 9076770979996205891734) (lf 819749693805723692) (lf 828747002958528520)) (node (lf 4228112407) (lf 3014769) (lf 1035927976967716918) (lf 4228112407)) (node (lf 1433771) (lf 3227927) (lf 1130507969201946632) (lf 1433771))) (node (node (lf 73735) (lf 15369674949) (lf 9329164346) (lf 1130496976098770982)) (node (lf 10134659209) (lf 69825364451415) (lf 864785693971841068) (lf 7969885235038023893014)) (node (lf 2886000675) (lf 8523800663) (lf 136347495497786) (lf 2886000675)) (node (lf 30239992635415) (lf 3309867) (lf 1130494775330652172) (lf 30239992635415))) (node (node (lf 106507) (lf 58829979607107) (lf 85769423585308) (lf 1130534359763107882)) (node (lf 50029725442067) (lf 61029808136231) (lf 8456192052) (lf 50029725442067)) (node (lf 88858040197222780681601030) (lf 1720444884563640382) (lf 136347495776314) (lf 88858040197222780681601030)) (node (lf 16711622839) (lf 3342663) (lf 1103490770289606676) (lf 16711622839)))) (node (node (node (lf 1204357) (lf 35738356211759) (lf 3408249) (lf 1130494776270176282)) (node (lf 385035) (lf 6107603027) (lf 94561490010152) (lf 1103500669249847366)) (node (lf 10537353364) (lf 62129856929871) (lf 8456585268) (lf 10537353364)) (node (lf 24741897609229) (lf 3244301) (lf 1130480481410842632) (lf 24741897609229))) (node (node (lf 2483134469) (lf 4765294659) (lf 9060565044) (lf 138002265882656)) (node (lf 14161240211) (lf 66526426865737) (lf 94565516607532) (lf 855785093397463048)) (node (lf 12819095707) (lf 2056437) (lf 100064014762038) (lf 12819095707)) (node (lf 11745452199) (lf 3195163) (lf 1130512367248523272) (lf 11745452199))) (node (node (lf 1122439) (lf 98531217785703672605851654) (lf 1035947770391609434) (lf 1130512369261789222)) (node (lf 14564139159) (lf 122610177982622) (lf 1035927976698888244) (lf 882806693175001126)) (node (lf 1351717) (lf 16712130743) (lf 1035945568885194810) (lf 1351717)) (node (lf 11437512784544503578662) (lf 3391803) (lf 1130511268005314572) (lf 11437512784544503578662))) (node (node (lf 1155211) (lf 99740291233317385788735498) (lf 8486322014807327686684) (lf 138002266783818)) (node (lf 85231410240267290920763402) (lf 15503777959) (lf 1026926274868150324) (lf 85231410240267290920763402)) (node (lf 819750800901554310) (lf 3195139) (lf 105561572851776) (lf 819750800901554310)) (node (lf 3959775259) (lf 3391835) (lf 1130534358286712852) (lf 3959775259)))) (node (node (node (lf 1335431) (lf 96114251527134608856825886) (lf 3187075) (lf 1130511268944838682)) (node (lf 1302663) (lf 1531272257522515988) (lf 105557411659816) (lf 1130522267282505802)) (node (lf 1302559) (lf 69826438324303) (lf 100062672142390) (lf 1302559)) (node (lf 1062944631225090188) (lf 3162383) (lf 1130488177992351752) (lf 1062944631225090188))) (node (node (lf 10000343173) (lf 6644359235) (lf 9060286522) (lf 1130496975964553252)) (node (lf 14295474325) (lf 16711885013) (lf 7084369473998944649260) (lf 1071957875511640072)) (node (lf 14966841503) (lf 2056403) (lf 1026926274868150330) (lf 14966841503)) (node (lf 12953444525) (lf 3244321) (lf 1103503963624030216) (lf 12953444525))) (node (node (lf 1122313) (lf 126457193447558) (lf 119856096591962) (lf 1130534359494672422)) (node (lf 14564139145) (lf 7181492323) (lf 105557411708980) (lf 14564139145)) (node (lf 55528894341157) (lf 25233924184) (lf 119853881704506) (lf 55528894341157)) (node (lf 105015777091735) (lf 3350935) (lf 1130534357749841932) (lf 105015777091735))) (node (node (lf 1155085) (lf 1663117) (lf 1035913683047759900) (lf 1130512370872401982)) (node (lf 711654513434574986) (lf 1884388) (lf 105561572507700) (lf 711654513434574986)) (node (lf 22542605918217) (lf 3285391) (lf 126452293746760) (lf 22542605918217)) (node (lf 483381) (lf 3391845) (lf 1130494776001740822) (lf 483381))))) (node (node (node (node (lf 548869) (lf 532509) (lf 3408241) (lf 1130512368188047382)) (node (lf 95118293049477) (lf 5302214727) (lf 864776897476165660) (lf 1103490773510832196)) (node (lf 18143888236565) (lf 1630361895557480490) (lf 117654858416180) (lf 18143888236565)) (node (lf 90068884478223274941366282) (lf 3178761) (lf 981902374967394390) (lf 90068884478223274941366282))) (node (node (lf 1597603) (lf 105565935485086) (lf 3408255) (lf 137999715434528)) (node (lf 2214731789) (lf 52232641372183) (lf 7114014760) (lf 828739306377019400)) (node (lf 2080595991) (lf 16040902830) (lf 981884781439172662) (lf 2080595991)) (node (lf 4228243495) (lf 3326223) (lf 1130496974085505032) (lf 4228243495))) (node (node (lf 11074183301) (lf 55531042054213) (lf 9060565050) (lf 1130514568150859812)) (node (lf 10256777044239291965446) (lf 122610245066907) (lf 94565516656684) (lf 8191237155624174780436)) (node (lf 1335331) (lf 2023543) (lf 119852807815226) (lf 1335331)) (node (lf 3959873587) (lf 3195179) (lf 1130488178260787212) (lf 3959873587))) (node (node (lf 79791760605864921497911300) (lf 48933166948361) (lf 85765799706652) (lf 1130514568553513002)) (node (lf 1269787) (lf 195719848542244) (lf 7114014772) (lf 1269787)) (node (lf 1368103) (lf 16779215084) (lf 126451354222650) (lf 1368103)) (node (lf 9076626847213796245654) (lf 3227975) (lf 138001058529300) (lf 9076626847213796245654)))) (node (node (node (lf 548899) (lf 1564735) (lf 3391859) (lf 1130534358420930582)) (node (lf 774704907278172292) (lf 7449731143) (lf 981870489130188828) (lf 1130525565414785092)) (node (lf 18143888187405) (lf 1957999) (lf 126450951569460) (lf 18143888187405)) (node (lf 94569476931722) (lf 3293449) (lf 1035947769519194202) (lf 94569476931722))) (node (node (lf 1409359877) (lf 12953575609) (lf 117656804573195) (lf 138001460477984)) (node (lf 1812127763) (lf 9076798001593970114710) (lf 94561892728876) (lf 101164196823048)) (node (lf 6375596055) (lf 811059) (lf 1035927977370370102) (lf 6375596055)) (node (lf 1433767) (lf 3277079) (lf 1103489669972656136) (lf 1433767))) (node (node (lf 188423) (lf 1026937276495052932) (lf 981902375571374166) (lf 138001058676774)) (node (lf 12416376981) (lf 12913288357382577569822) (lf 864785694911365164) (lf 107764488110112)) (node (lf 11208532131) (lf 8523800631) (lf 8456306746) (lf 11208532131)) (node (lf 34638307581975) (lf 3359031) (lf 1130496974353940492) (lf 34638307581975))) (node (node (lf 221195) (lf 12175256455500754599946) (lf 1116978477548339228) (lf 138001461477438)) (node (lf 50031738724379) (lf 13208400242012121219110) (lf 105557948629044) (lf 50031738724379)) (node (lf 88859811084653856798556166) (lf 1720444884563509310) (lf 8456585274) (lf 88859811084653856798556166)) (node (lf 16711688377) (lf 3195211) (lf 1130512368053829652) (lf 16711688377)))) (node (node (node (lf 1335429) (lf 69823350956087) (lf 3424633) (lf 1130496975293464602)) (node (lf 647215) (lf 5704933395) (lf 94561892663336) (lf 1130522267014070342)) (node (lf 10537353356) (lf 69826572574823) (lf 8456634420) (lf 10537353356)) (node (lf 11611234469) (lf 3260685) (lf 1103463281693196296) (lf 11611234469))) (node (node (lf 4630618117) (lf 5033730115) (lf 9329000500) (lf 138003608223776)) (node (lf 1220629) (lf 14564384981) (lf 1116987273641361452) (lf 882806691161735176)) (node (lf 14966579355) (lf 2056439) (lf 105557948629050) (lf 14966579355)) (node (lf 12819226795) (lf 3244315) (lf 1130514566271811592) (lf 12819226795))) (node (node (lf 1237127) (lf 98531217821735768226848774) (lf 119853881704455) (lf 1130514568285077542)) (node (lf 12416360585) (lf 1827033) (lf 100062672109620) (lf 7969885243834116915238)) (node (lf 55528088969251) (lf 206716307161176) (lf 117654858416186) (lf 55528088969251)) (node (lf 11437512784544503578646) (lf 3244351) (lf 1130512367516958732) (lf 11437512784544503578646))) (node (node (lf 1269899) (lf 119860392116362) (lf 864776894657544220) (lf 138003608961118)) (node (lf 85232590831888008332066826) (lf 131407143297191) (lf 1035933474257109044) (lf 85232590831888008332066826)) (node (lf 1035923583015338118) (lf 3227907) (lf 119853881704520) (lf 1035923583015338118)) (node (lf 34638576050203) (lf 3277151) (lf 1130488178931875862) (lf 34638576050203)))) (node (node (node (lf 1597575) (lf 96114251527134608588390430) (lf 3219847) (lf 1130512368456482842)) (node (lf 1433735) (lf 1098997070630109332) (lf 7113965608) (lf 1130525565817438282)) (node (lf 2214846491) (lf 69826438324271) (lf 100063074795574) (lf 2214846491)) (node (lf 1433647) (lf 3211535) (lf 137997836353544) (lf 1433647))) (node (node (lf 11074084997) (lf 13356277955) (lf 119856096297018) (lf 138001058660388)) (node (lf 1237015) (lf 1777877) (lf 819749698637578284) (lf 8191237149027105013768)) (node (lf 999903581552459926) (lf 2056371) (lf 1035933474257109050) (lf 999903581552459926)) (node (lf 12886327468) (lf 3277089) (lf 1130525561388253192) (lf 12886327468))) (node (node (lf 40134925950981) (lf 126458200121478) (lf 126452897923174) (lf 138001058709546)) (node (lf 101165137297544) (lf 15369789635) (lf 4832313396) (lf 101165137297544)) (node (lf 125905692565667) (lf 16711884985) (lf 119854284357690) (lf 125905692565667)) (node (lf 101717107859607) (lf 3547567) (lf 1130485979774369812) (lf 101717107859607))) (node (node (lf 24740152582149) (lf 1941701) (lf 85769020981276) (lf 1130514569895690302)) (node (lf 981871590655615114) (lf 2031846) (lf 7516782644) (lf 981871590655615114)) (node (lf 1400875) (lf 3293443) (lf 7517061192) (lf 1400875)) (node (lf 483373) (lf 3424615) (lf 1130496975025029142) (lf 483373))))) (node (node (node (node (lf 286731) (lf 434221) (lf 3441009) (lf 1130514567211335702)) (node (lf 10537246853) (lf 6375989323) (lf 981870486714122268) (lf 1130512371275055172)) (node (lf 18143888236557) (lf 1941733) (lf 117656200593460) (lf 18143888236557)) (node (lf 90068884532267570048622602) (lf 3211529) (lf 1035945570495938646) (lf 90068884532267570048622602))) (node (node (lf 7158066364012550996100) (lf 105015575691422) (lf 3441023) (lf 137999849668640)) (node (lf 2214731785) (lf 122609976533143) (lf 8456192040) (lf 8191020976244990836744)) (node (lf 4228112411) (lf 24696987758) (lf 981884781841825846) (lf 4228112411)) (node (lf 7449468967) (lf 3162391) (lf 134702523547656) (lf 7449468967))) (node (node (lf 13221666949) (lf 11953868501719538221060) (lf 9329000506) (lf 1130525563267301412)) (node (lf 84023517546408279781031942) (lf 1126021967331868874) (lf 1116987273641410604) (lf 8191246162823429537812)) (node (lf 2617548835) (lf 8523817079) (lf 7114129466) (lf 2617548835)) (node (lf 1499191) (lf 3244331) (lf 137998104789004) (lf 1499191))) (node (node (lf 9195012228) (lf 1663051) (lf 864776894657495068) (lf 1130522265135022122)) (node (lf 50029859676187) (lf 9003074083391570215076) (lf 7516667956) (lf 50029859676187)) (node (lf 30239724216359) (lf 69826438225983) (lf 126452293746746) (lf 30239724216359)) (node (lf 9076653868811560468630) (lf 3260743) (lf 1130507970007253012) (lf 9076653868811560468630)))) (node (node (node (lf 77978150488493595035746308) (lf 35738356244535) (lf 3252619) (lf 137999044313114)) (node (lf 139271) (lf 7449862223) (lf 1035913683316555804) (lf 1130534361507938372)) (node (lf 86322065875085) (lf 62129856929895) (lf 7517061172) (lf 86322065875085)) (node (lf 95668988559498) (lf 3178765) (lf 119855224012890) (lf 95668988559498))) (node (node (lf 2483101701) (lf 12953567416) (lf 981870490002604060) (lf 138001863180320)) (node (lf 10403094675) (lf 1777753) (lf 864785690750517292) (lf 891787497707929608)) (node (lf 6375858207) (lf 1666396739890462770) (lf 1035927978309894198) (lf 6375858207)) (node (lf 1564847) (lf 3293463) (lf 1130511267736879112) (lf 1564847))) (node (node (lf 319495) (lf 1630279) (lf 117656804786262) (lf 1130507971215212582)) (node (lf 14563860629) (lf 14967070879) (lf 100059450884148) (lf 972886377069330464)) (node (lf 11476967587) (lf 16712130791) (lf 1035944469373550650) (lf 11476967587)) (node (lf 65425170161703) (lf 3424567) (lf 138001058463756) (lf 65425170161703))) (node (node (lf 352267) (lf 12175328513094792527882) (lf 85770363109404) (lf 134703463465030)) (node (lf 50031738740763) (lf 16040911047) (lf 954868679756480564) (lf 50031738740763)) (node (lf 88859811120685952419553286) (lf 3162371) (lf 8456634426) (lf 88859811120685952419553286)) (node (lf 136352328261814) (lf 3375445) (lf 1130514567077117972) (lf 136352328261814)))) (node (node (node (lf 1597573) (lf 69823216705591) (lf 3449251) (lf 138001058578458)) (node (lf 81605370723245044590002182) (lf 6107619411) (lf 94565516541992) (lf 1130525565549002822)) (node (lf 86321998758028) (lf 69826438324327) (lf 981884780365168694) (lf 86321998758028)) (node (lf 11611234445) (lf 3293453) (lf 1130484879457419272) (lf 11611234445))) (node (node (lf 4630814725) (lf 5033746499) (lf 100059450884103) (lf 138004682096672)) (node (lf 46732801187861) (lf 16711885015) (lf 94566456131628) (lf 891813890416492552)) (node (lf 12819095703) (lf 2023635) (lf 954868679756480570) (lf 12819095703)) (node (lf 12819226791) (lf 3178785) (lf 1103500665089097736) (lf 12819226791))) (node (node (lf 1368199) (lf 98531217821735768159698950) (lf 119856096428122) (lf 1130522264866586662)) (node (lf 14563844233) (lf 1818840) (lf 100063074762804) (lf 999906881764573252)) (node (lf 55528357437477) (lf 25233924214) (lf 117656200593466) (lf 55528357437477)) (node (lf 11437512780695877238806) (lf 3277119) (lf 1130514566540247052) (lf 11437512780695877238806))) (node (node (lf 1400971) (lf 1663173) (lf 85766739279900) (lf 138004682702958)) (node (lf 85232590957989897477251082) (lf 9076870067985174806694) (lf 105560230330420) (lf 85232590957989897477251082)) (node (lf 1035927981531652230) (lf 3252619) (lf 126450951569480) (lf 1035927981531652230)) (node (lf 11584834533905444192282) (lf 3318163) (lf 137998775877654) (lf 11584834533905444192282)))) (node (node (node (lf 1335435) (lf 96114251522628260181950494) (lf 3416479) (lf 1130514567479771162)) (node (lf 1433759) (lf 1098995421161226388) (lf 7516618792) (lf 1130534361910591562)) (node (lf 2214846487) (lf 69826438291535) (lf 100064014319670) (lf 2214846487)) (node (lf 3154468903) (lf 3244303) (lf 1130493675550572552) (lf 3154468903))) (node (node (lf 13221568645) (lf 13624713411) (lf 126452897726522) (lf 1130507971080994852)) (node (lf 10256632915856606773254) (lf 2040025) (lf 864785690750566444) (lf 8191246156226359771144)) (node (lf 10625612834976808796176) (lf 2040053) (lf 105560230330426) (lf 10625612834976808796176)) (node (lf 1425580) (lf 3227943) (lf 1130534357481406472) (lf 1425580))) (node (node (lf 40134926016521) (lf 48933166964805) (lf 126452293746699) (lf 1130507971483648042)) (node (lf 118757323341960) (lf 15369789603) (lf 116553870164020) (lf 118757323341960)) (node (lf 125905692565637) (lf 1121531563521802424) (lf 119855223881786) (lf 125905692565637)) (node (lf 105015642742935) (lf 3178821) (lf 1130488178797658132) (lf 105015642742935))) (node (node (lf 80999653353768227677749252) (lf 1613965) (lf 85769423634460) (lf 1130522266477199422)) (node (lf 981870491076804746) (lf 2031844) (lf 136347495497780) (lf 981870491076804746)) (node (lf 58827026571307) (lf 3318163) (lf 8456585288) (lf 58827026571307)) (node (lf 483357) (lf 3391851) (lf 138001058545686) (lf 483357))))))
set_option maxRecDepth 524288 in
private def p16537 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x184405b81590aa21584125829e87bb0754291878b041a0f742b581ed045d0f7628d856d069a0fc415983dd0aa10ace159854687e302d41b0855b06b2104c20f83f107ba1bb42a843dd81761394104847c83df06b420441d583aa0f743c8861906c2111c33680bd0f2e10540808013088a07bc03380de83df19b405e82bf084207ba20ac0bd06c2156c2b6833b026a1054340479786c2156c2b6833b015e1bdc09a86810596036437143dd87ba075427282210f2e1e6c058842186c2156c2b6833b03da10842b5479b86660cec2ef811308fa02dc3ccc551057a0a723cbc77d0de6185a1e8c09f07a206f2379c22d04411086111841108461084379842b85921056165855505721b8a0eac1d5055307ec26a41d583f20aa40ea866d07bb1c84099861683ab08b40ea879306c20cd419d87910c3202f41ee81350d0207ec28482cb082a14121eec07506c2040407e8021002602bc1e8816087a70b2416b43d18332046215bc2f302ed0aa60fd84f683ef107c1f941d583f61e4c1e9851103aa0d84284834d07a20f74215836d05920b2c28282b705ad07560e2834d06c6075405e82a90de207dc21242a986c2142419a833b05920b2c154850487a70d340e2836303f60d5c20981f7883e0f4c0fb81fd03fe05f425884690f2b022c0cd479383f6144a154c2b705511e4630c80b10c011e3e2ff84a58162185a24ec4a503f612723c6c2750cf91e260c7865e8a4708a429187890ad91e2e291853e8ae7184c30c833d066a17d40f381cd0a46146a298c22d0c2d148e291820f042e15ca291c5310422148a3c4c2150a351e1e33e82890d0504c603a81308f0b04cc1134131831a062c010809f0ded02c609880b0821f01d41b0810e8f0701d41b0802b005a17442f3810f815e043c07f47818846108437947378c2a0c0430f46e18dc2166a393c04d0cd2198c39b812d0e4d1da614582870ed11dfe09b81db044d1df605787148b830bc4192404181320102085c10b0efa170408285c48efb043408385de82171784307810b0b8d1dee26181fb09611d863b085f5023a17da3bcc0bf015a02ac2ef431f809e0e841e08097063e05c2391c0970e460f123bbc1fb096d1dd63b1802b00c11dce1b086650dd2198a3b8c7630edf00ac040476d82960bac0b841b586c216d437485b280d301a4036806f0c26192c09981b48ed70d84144828d0ed3195437486528ecf013404b872f018d1d9605480ad0e2a184a3b1c3610dd209ec2ea4761823e0494307475f8caa0bac348475d84f6172a388c3610c26187c17586e90c390fe6172832f0e220fe23adc04301191d6608e8107012e02043abc39b08360e3a3aac5670622158a3a9c0cb0225045e01c803b022d1d46144828d0d210dde1bb874f873e025a3a6c40f07c91d2e02780510ca51d260a2818e8e8f052c0b64745846e1d0e15282568e7f0d8439f41b58dee06d43a0c021031d1cfe15382d28e7b0c0411b82c104e502c603a80b08e771ba434b4739875602fa39bc0a9015a1c5430a473580c2000405f47338e5e025a398c40f07551cbe1d5840f073d1cb618086068e5701b403786148e53010c0b0471b809a1c6a393c2a5018d1906320859f04c2190a38bc151031d1c3e1b886fd0ced00de0a4806f04fe09ec347869f006e08d40074707845204fa37ec22d03b208821b8c7070c920dc432d86fd02f61c3a384c03900cd1bf6384865b06e201cc0d787170dfa0894392c22d0e3b1c7c05046fd8e3a0dc40cb866b033e01bc027813b0d461c0c04b839f06ee0efc38281c70df91c5e1b88637014e1c3e2df80390dbd0dee1e0837b075a02fa383c37103321c7237dc229038e08821b8c37101321c3a1b8c5db0c6e02940d7806b06e219ac37d870f013604ec09b81330d4618343118107015a013438187070e32025c0cf865b02e6071c05f8717074d1bee0d787250df60892392c5db0e3a18dc01087150c46041c1b8866b06c6066c0a6865b033e013c01280a50e0e01ac1b0813b026e09d4351860d0d3e1c0c05682c10e490dc62ed871d0c6e029438381af00d606441b08195031e1924010802500661c54311810700fe0e3c1b883b10df6089409d813704ea1a8c306869f015a0b0407a472581ea025c1d98723883a0e7238ec71d0ced17ce2f9810700e6176a390c1af044d1c7e19e833500aa015c0f286fe8e3b06bc11681bc8e37025c38cc39b0e2f0dc41db81408e2b04cc37b4713817e01841d3841b07091c46211840a8e1701dc385470f8df61c360d7822487ff107c1ff437f8786025c1bf83a281630d84058470b836a062a384c6370e0f046c1b0811d023e188c306807501611c160a5816a816302c408045f38206041408385f30bb60106020808c8e070d8414582870e031a64374869e8dff026c04e82268dfb088437dc22d0ced1be62048648882b0ae41544409829a05ca203c32907070e0c204403f80ce0d8c19c8333007a00fc1734381882a0e0420383268def0d8437ac0750201088e1a383568443088c04f8220819303240f246f3868e0db2378c34d06d91bbe14b82c285330d0c14c82b501760a72376c29305350da61b48403864e108421184028dd70d3410a81d28dd301e412082748dcf01e413a46e586160d92371c33505521552370c5b5058216f236fc05300cd1b7620983fb883e0fea36dc4230841) (q (ReplayFast.packedGroup 6 0xa4c04f809906c20d8c0a980930c1a0d9c180821d0c0e08a413a81bd0046066c04580fe8127027c2e0400781ca0a4c09a81330162046c04f809900960d8419e833502ca079c04980070bee180430580a7034a0e1c24283d1012e170c1cd839f0056106c207838f077e0c640bd85f9031a17f40a5810d02e203fc1748103064a01fc306818106ce147a18cc09f01321c140b587490bf905be04f80990e0a05ac3a486288007012c1bd83f7078605ac00480030e25001e04981350236027c04c804b06320f640d2816f000e0dec1fb83c30e0a05ac3a4866886f7012c1c683af0e6905be18c83d9034a024c08d809f0096029c05185c7021e065c2f0862901560dec382400786320f640d280930236027c02584a108020e841e0816b02de001c1748097064a1406147870289430c641ec8093016204cc19e833502ca079c21084a1013e14021ecc0930266046c04c804b06c21e0c31680a700c20e141c4841b081e0e9c1dd83d88ac30d8429482110a2d0c6604f83190381154631986e90c6110861de83ad02360264025836107b302fc05480ff0206050218cc17b0a62024c09a811b013e026402582290842069418c85510c76191c0cb818f0b920514190806b07b219241b3821c8aa304d40c68669031a046c04f81bf0642066433585cd051e0d9c0358097043a0e8420083d68a9b18a40c686248a63027c05380a30c4a171c0cc81be8633069404980e5052604d408d809f00960c6420083ad077a0f5c10e81670c6a14061b3849d864218da0b3c11b0132012c1b081668843024c0728293026a04cc08d809f0132012c1b0862d0c7e029c0c6865f063210041d683bd02cf02fc09f80a90841024e0728293026a04cc08d809f0132012c1b0849d039a024c316868102f6059c0b480a70c7e063432f806f06421a0c1478301012e19f41cf86e904ea103c33d823107ca1d0a261c09f0381127605883d10b8600ac09a860b070e04cc30081a50bee029c08d804b013e121404b839b08360edc1c7809906c2043407f8103027e01fc11481910379043605885f7015e1774086808087a302c409a860b070e04cc30081a50bee029c08d804b013e121404b839b08360edc1c2810f0bba00b4030817b0bf20f440d9448580de01ac2fe842b832e170a1c3c361050e0a2c30386e90c09024e099809f0132012c1b081cd0f0618b40538061070a0e1c20d841d07360e9c1c884150126067c32f8131032e063c0c885d1004201fc210c10301fd1056099862d014e04d4340811b00960d8420a85e701560304152867b0dd219f40388287012d1056099862d014e04d4340811b0132012c1b0810f015e174407f806b0206025c143828b0ee219f21e8c1030162046c2fc85f70e0e0f42204c11b013e0d8c0cd86250e0e06f218cc19f029601bc1d083c1012e05c41748319064a1c0c35143f3835e1e121f8c5230a7d0f661ea83d9081e0fdc1df83a302e2025c174828f0e0606c419243eb87d6188a0c6c14f03190fae0fa866a87bb06ac32543db87b60faa1e6c22d0381065e039819703150f2e3ab809686fb029c313435980ee05420cac103020e06cc2e7418d80ee06540c6433383ea03ca15ac0ad017d0ace28081fb0a990756099870c80871bdc0578118802701d41b08013008a010c0ea4293819a02dc02d82b3052607a415a84e4858707ec26142bb8356063a15ac1f909ed0ace05b80cd00b60a4c0f481fb040214fa149c0b1067a0cd406e877d03c5076e02580a7023e04fc05f8731077503360668531019a02dc19e833503b607a40f141db819a076c14985de819b03340ed85df01b2185a066c0cd035e089409d82d6819b076c2ef80b7067a0cd415981e1019a15ca159c1ad0381076e30b80b70c1e0acc090876103b61862159c0b50226185c05b81e90566042c0d9861100e6071c15d8619058607740d685f50e2e06f402687790c2a1cac0c883ad0342052420082b4858702dc30b81e9093a184c2b9817b01a2166a15dc0b50226185c05b81e90566042c0d98611038e07640ed81af0c2617d40de804f028e1de40c88197075a18543958401033e0ad61e48184856712140fc847c855311a414fc1fb08f906ce03981990eb505460a881b3031d0a661e5800f07ee0df214bc1ad02e5092e009803903ab046407f40b7816e0aa405b81d5042e1e4a06dc0d5045d02de0ea85230f16083412580db0bea02dc149c0cd045d02de06d85df06660cec3cc811308fa02dc27240fd83620c8206dc24b088e15b40ea83610162036c14980fc81b702c4125856d03aa036c05786f70527027c09a860b06ce075e190860c81b7146c2b6834d06660cec06d829d05760a5c2b540db8162092c0ea85230f1612742a881d70f1e13940f681190ad60acc30480db0b3205ec2fc8199040e130a0ebc55109ca092c28d856d069a0754291878b0386075c3c783cd03da108c2b5841105660d62125c51b0ada0d341b0855b03aa148c3c5820d067602f40e683dd045e07b4272856b04960a7c14b855105260acc1ac8413083e0fcc21582c2852f15b41b0855b06660cec14e8299055e15541ac82970596104c0fb82c2853f111422383610ab615b419d847d01fa03fc04f8135004205cc2f18659016e0b2c2a88555056a1b8a125c1d507ba146c27281cd088a1274199833b0c26177c08981ef08fa) (ReplayFast.packedGroup 6 0xe840cb80970c96068c190865a832b08f40e3813b014e001c08d809b00961bcc30b867500da02b40ca863d005e051c030838508360dbc1d3800f018208c415082a504b219c20cac0070c2e01b4053811b009606340ca865d027e1c640cf83bd012e1004143828b072a1dc4339423d800e08f430b822d098508f608d80a7009602b415a81db074e040c083841b09860e14030822d04790186025817b005e018211ec5cf036618f20bcc10d014e001c08d804b02f208f430c80ad056a076c1d38103020e106c0bb85d1070a018c0d9802f0c7d0bd604f81be847b08f408d8179014e0694001817b017a0cf419a81e7021a001c04f836106720bd41498611031a185419086230e6e0c04374871105ee0c4e29783110a590bd608d80a7034a000c0bd809f00960d8403680ad056a076c1d683ab0802103c1d083d5012e086419081f501da004c177c5250626149a11ec179000e043408d809f0096184c32782b5047a0eac2e5840f07aa065c32581a104bb07d410c4179800e05e4309864f021208f42e580070c26029c08d809f02ce07d40cb864a847b001c309806d021a029c08d809f0132041c09f8167077a07d4200864b072a062c0c8802b00fd059e056806d02cd05e60e6817f02ee001c30c80ad00da029c04c804b06c208f4031838508360dbc007823104ea05e433e423d805600c42e8827f0cf105e6003861900da029c08d804b00c60e141c4841b081e0dbc1dd800f028208d40bc867882ff027c04c814502961e220bbc0bd000e04f40bb867904ca0b5433f4177800e186405680bd027a029c08d804b02ee03041d3841b076e05040bcc10704fe17420bbc09b05420b5433f82a30cf608f412c416781e6043e1d9841d07720502086c229098500b6015802c818b0ba4192402d820e01fa009c66b031a1922003c09f01320d8409a8007021a05dc009837d0cb2189c01682ef0c9604c40c781910042009407f8275020619540388421032e10042e5839500fd004e1ac849d018a05e400940c580de01ac03885cd015709ec332401386b205dc08681330236012c009865f0c52029c0628097073e02ac20780010e7103161ac809f03520c8433540ab821a0d6431480a702ee046c04f809900960d841cd839f0836103c1c783b7075602fc0b380a9045203fc08181bd0156064403f4013818a05dc08681330236012c00980010f0602fc0d087328027031424e8177021a04cc08d809f013602640258361002603fc0108023015209d405f83ad08020e841f380970342068c0ba867d0d060ba417a87450cf5031605180c48027040c099811b013e012c00980c50156025c0d081a306421a0a055c177021a046c025839b073e106c20783b7075602fc05581410b8e043c2f040c581ca0a4c04f80a70b8e09ec1bd86328027040c1ac80e50526046c025807b014603140c8817f0326025c1cd841b076e10240a6801302c10316051849d02ee0434099811b0136012c03f83930722103c20e83ab073a031404b82a1054a06840d1867b0d060bd412e449d86b205dc08681350266046c04f809900960d8434086350cd2029c03781a1093a025c1cd839f0836103c1c783b70756059c05f82290152000405580ff0be206f4081810f032201fc2ec449d826a027c1b084850d3a1ba434b828d06421a8a242c09f050a0a2434b86a3082b0bd4192417782ee04d40e380070cb20d6433480e50526027c04d809906c205cc012809304ea1a8c109c3010d3905de00381330236027c04c804b06c205dc1be864f0c4e0f4401682ef0c9604c40c781910042009407f8275020619540388213083a0e4403f81970b95084e1ce83b9012e084c09f42ef800e0f4408681330c9e0df407282930236027c025806f0342025c1cf840f07ca105432a83010cb60c94174874505de194a016c02b005a172c08785e2882b001c1e8810d0132012c1b086e904ea194c118823f054a0944130865087a30d843b4417782ee05e614780930e0505de1ac810d026605e41f083e507ce106c2078401071e0e7c1d681770cbe10540d180930d0505de0bc83e5081e0e7c1ac811b00960f4431480a702ee01c4049809707b306a433543d182f20f94207839f01ca0a4c08d809f009601bc0d08097014e05dc1bdc30109390c6604c804b00b60d8432286e904ea190c118823f054a1904128417982f205de1ac81c7021a04d409980b10236027c04d809900960d8419a833b02e605dc010802501fe09d408186330cfa1994053806f0342025c1cd841b076e0bcc09f8691055a085410782a50aad05e61ac81c7021a0394149809f0136012c0bc830102ee0ba417987450cc505e60e38179021906060e3809f01361be20bcc09f0136012c0bb82e90e8a024c1798698821b001c0728293026a04cc058811b009617ec2fb86010c160d6405383870bfa01bc0d08097073e103c1f2810d038e05e43038301030105e604f809b0132012c1b086e904ea18140128231047e05e430182e905e30984129421d85d205d20c0c0930c19043605881350c160e1c0998601000e17ec1ac85fd034217dc053811b009601bc04b83a108020f5c04f809b021a17e40a6817503020bc430641818236027c1b3821d02cb08a40e0410d816204d430583870266180400385fb06b217f40d085f7014e046c025806f012e0e8420083d701ca))) (q (q (ReplayFast.packedGroup 6 0x46c02583d9012e0e8420083d7013e026c0a2835907b205cc0e381650431123611481bc88ef00041ac800708570a4c210c7370c4509ce1808272881b001c00083590c2a046c025840c883f00041ac8629000e185408d804b0b9a045408384090cd2103609c85fd056a059c107813e88130d841b382c109190f660d083d887ab0efc001800700020d64395811b013e026c04c804b06c209d413b827b07aa19ac33081a9043a025a1eac3bf000e00041ac872b0236027c04d804b0342025c10e861b0ba600ac3ac862e843b0e7c20783e5046200940258261043a094a1dfc003049e00041ac800702360a34145810d0c4619ac38786a304f61a0c09c85db03ea18dc306810702cd0e8e1508397815a03021c8c3890c690e3637e85fe870f041c23b437f860206240c38009041603ca18fc1a103ea002c00680f904d60622178c6e90d390a1600083590cbe001c395809900960d840178149001e0614118816f86021e32086c7510d320a1434f40938d0204e4300406984f619f2001c0930003027c1908003026e0004016c02d034e06a4327402d8cb606943414001821a000c09b8069000e046c04f8099009600b432d86230c6e1a0c351870300da025c1cd841b070a0004335818f029e01843244001800e188c036811b00961c0c04b839d083a0f141d981f50296060c0c885f301e603dc00082c10d3e1d6402ec27b0bb500b60868003026e01a40038361005a1964340862100ba19a40fa816f05120a34147c73b0d3905be02e86690296001c310806d023602640258361012e0e741cf841d081e0f141f2818906021a7437482750d2e08c411f82eb05e21a3202ec0070c4201b408d809f013602640258361031e00940a2814f04ea191c34e817b0512075c17482eb04b61a5a016c28f021a001c08d809900960d8401682930c26017439586150e6e025c18086e904ea0e7c388861d046208fc207861b07ca0bc202ec0070236027c04d80990096063c0cb818d004a05142e2861100d605ec0eb82e905d6096c30e402d851e043408d804b00da025c1cd841b070a0174016862700c21532016c28f021a046c025806d012e0e7c20783e500ba05bc1d0840107ea0e6c20d838f000604dc04f809906fe0d9c18f82c10cca062c0cb8191005a175a1bfc06d013e026432f818b032e064401685d0863f046c166425d86ce0b0411ec1f10abd05be04f809900960d841338275004a08c411f818f0cc2192c115877280bb0a3c086811b009601b404b83a108020f5c1cf840f077e0f941cd841b071e000c09b809906c205bc3748275046208fc13d823d04ba01742ea81070ee1097603686510b9600c4083808080bb01b402582eb0e8e094c02e82610eb2174a11ec04b0c4e18c4317822b85d60bc20b7c11b06c20314115816f0cf908ae1b381f50456086a062c361018a18b20f9c3010ab50436001813700d2001c04f8361014e028c307862d0c6a18dc2e3819704f618a4062c63303ea0c04160855a800701a400180070236027c04c804b0bea17ec305806d021a0e1c06285fd031e00940a785f902f60eec30681a703e6075c051842a83e7026c17482eb04b618120ebc37f02d90316001809f03ae000c2fd819f00d2182c1c380070bea0d84062860702df0b040b5c30103e6156a062c0070bea01b408d809900960d8437482750c0a08c411f82eb0c06098412983e5081e0e7c04b80a70bed01a60018007067a0cd409d813903ce18042fa85fb00d205ec2fc818d0bfa07d41dd860d018a05a428f83170a35031600181390bf601a41dd80070bea04ec300817b0bf206342fe81f5021a01b40d285f7014e046c025816f018a05ac2b3416f8c1a0d8419c83350312158c1e282f7083a1ba41ce86070512025a0b5c139000617ec03483bb0c1a001c2fa813b0c0205ec2fc818d0bfa07d406283110ac903161b08339066a183417b83010dd2181a034c003027217ec09d86010bee0cf419a81e7013e01a4291819503ae043400385f500da0694053811b009603141e183f707460e3404b8269051a1dd430340c5834a05ac1078215094d01a600181390bf6043400385f500da04ec30081a50bee029c08d809f00960d84062816d05d20c9430682eb0c0a1ba43038289012e0e6c1ce841b083a0e3c1e280690bfa07d41808188821b027c04c81450296063c2fe40c58272000c2fb80a7000e17d403685fb027618040d2811b00960f0c1fb83a3012e0efc20783d5078e0e5c04f80690bfa052c0fa821b03120c6c0eb4069800e04e42fa806d0bee029c04f80990316065c0c8802d0b85000e08d809f00960cf419a80bd00d208f40868391041a06940e681e7018a0c7c00180a302de171c1df8197081e18a41ea825c8007046c0e681a5018a000a1e8c36105120a342a8431f800e183a062c0070c1e05ec0e681a50236027c025806d0a6215340a581f50a3e08641ea83d7081e10041df831f02e2031431b439180d20e4431643bb813e0c821dcc3010cbd0e460348390872b08b43154391813e0f343154389827618b21bec41f081a0cba1bdc19103050dbe20783ab056908f60348626832b0d842b0820f042a157a0bcc3610a4215c410b853880d304340bc819500d2071c379864c80d304340bc8195027619641e8876500d2001c30980a70236027c02582b503b60eb408384010b96) (ReplayFast.packedGroup 6 0x10741f6826d0ee509c608d8361071a0e941df867b0dd219f41808270877f0d840fa813f0abe156c374821386ce084a1d2c6370d0617cc0fa819101f200240c1438d8cbe19a433582cd86ce0b321bdc3a5012d0ade0fa83010416061a067c60b0582181a04ac6a305820862020c0650002046c04f8361019e04ec09c804105ea0adc19981050dd210543c381f5021e059c04a410f8c1a0a243034105827204ec032800700020d64395811b0c62043c082433386b2198c20a825c85eb0bd40d081a30cf6105434142f586b2197c331841507b10ade02080cf027204ec032800700020d64395811b013e012c1b08097073a10741d983c5020a1ba420a8109056e03cc00480ad03121cb430642b7819e0104084839b08360edc08d81f5093904261cf840f07560e6c20d83b7027600041ac865f081a18a2082c6050cc619ec05683328083033c09c81090006010404ac3d10c6d0106000835900ca097404a80eb01da040c003872b0236026c0258105020e0adc14487630c0e17bc2eb8691036601043228191005e05240c183c7081e0dd41d5800f02aa08c41508258856f041c04a80eb01da08642f985db04d206440cc81870c9200dc1e3826f881e0dd212ec773051219aa084c0cf027600041ac8003021205ce1ec85208213033c09c800301da0194003800106b21cac08d804b06c2025c1ce841d07660f141f680d3027e1ba40848637071218cc18f830104dd04fe0818631020a041c2f685d5036601040b9864281a7001c00083590e56046c0258097073e103c1d58065013e026c33185fd056a071c15b40cf80ca001c00083590e56046c02580e9050a033c09e82f50e1e068c04b839b073e106c20783b70756034c12e860b027e18d212ec0d300020d6403280e9000e033c09e82f50e1e068c142872b02360d84160825d0dd218cc38d860684bb0194003800106b21cac08d86310e361812069c00700020d643958065050a046c02580e9019e04f417a870f0346025c1ce841d078a0d8408180ed04ba034c34b425d81da040c003800106b21cac03282850236012c07480cf027a0bd438781a3012e0e7c20783e5073a10741e2836105820dec37486330c0e041408385ef0bae06cc020819104b90dee16086310d220c66083876285eb0004003813d0dfa019404f84150ce1033e0008065050a0d6407480070e56046c0258361026e03c40fa81a1012e033c1ce841d07660f1400180f30012060c0c4819105ea1a5c35186e904250bd6003800106b21cac08d804b012e0e8420083d700ca027c160821906ce123410d4285813e0d8419085010d2e121417840cf820600041ac806501d204dc07881a103ea001c395811b00960d8404b839d083a0f1400180cf0d2e1a8c069c6350dd20414083869d0be2176418080410322061a067c3610582086406786310dd20312067c10505ae034c06785e484330d8438040f186c219ec34086e9058219f2074c773058219a2032c00700020d64395811b0096000c1df80650c46185410c81a3012d0196032800300020d641b080e901e2156c142813b0cbe1a0c1bd83010cf90a161b080e901e2156c2af83d50006001c09e870f06221572078c0e907aa019408d80f1050a04ec1c481670c010a161ea83bf0006001c00083590e56046c025813d0e1e0a1404b81a307ce02b42fe4285883e03c61ea83bf000603ac142813b07ce0bd2074c0e907aa01941df8003000e00041ac872b0236012c078838d012e14941278361066a0cec156813d06321c3a1c6c3d500ca001c00083590e56046c1ce841d076603d4056838d0c0103c607483d500ca0efc001800700020d64395811b009603c4250809707ce149609d85218cbe068c34143e780020d64003811b0132012c1b0813d0e1e068c2fe8669054a0b040aa8665075a09d42008231047e0f9c12882610cc11286032811b0736106c1db841f093b05041c4441f873e103c1d5839b08360edc1ea8001000e046c025813d0dfa18ac20f813f827e1bec15a441f87aa0efc000809f013602641b0860b0582181c13a821d047e180a1eac065077e000c003800106b21cac08d804b017a04dc049865f0d06068c04b839d083a0fb41bd873d0cf90dee003800106b21cac1df811b0096019400186830cbe068c04b809f013602641b08275043a08fc33c40e981da03a4142813b00060a143878137049e00041ac8361066a0cec15682f50633068c2fe8669054a160c18e858485eb0a1409b80010dfa0efc00383590e56046c0258097073e103c1d585ff02aa0a9433a4285820601941df8003000e00041ac872b0236012c32f86830c5a068c0828107012e179c2e8839d0366010420e863f03220dcc1e2828484bb001c00083590e56060c0c381490c92191c180831884330efc0018001000e027c04d809906c211dc13a821d047e186a0b9c14906f5055602580c080cb001c00083590e560efc08d804b00060f6404b839f081e0eac1cd841b076e0d841ea847702e619ac3328629083e0194206825d0cd1019611b839d083a0fb41b9839b08360f7c1c283bf000e00041ac872b0096040c0d9863b005e09fc330826104da092403280eb02aa003a0b9c00307aa11dc003800106b21cac1df811b00960f6404b839d083a0f140fa81730306064417a417380060f5423b81f5000e00041ac872b077e)) (q (ReplayFast.packedGroup 6 0x419e83350cd61a7c03b81510cb6034c08682690e7e079c3068523015a073431b851b01da076a069c66b00ee054432d820d005a049c036800100960d8404b839f081e0f9406986990e7e18340b3c2d3015a0734150876681a708dc069815584c6053616a86a081a70004025836104a202ae15082d280270e6c20d83850cd601dc0a8865b00c2004a032c1b90b8100be16a8666801302b40e68766800703f40018009015600140158680800b00bc0368127000900be0518064800b0d8437480d30d461a5c14681a30096025c1cd841b070a0e7c20783e5005e1a8c34b828d00961964175800504a502ae0018009015619a2069c3610dd21a5c13082770d1902ae00081ab029d00260018009014e18d2048c2eb0ac500de0d581968013000c34e80090d02000c015c001035e0244112400981fa000c351828900da012c09381a9012e0e7420e83b3078a00ac1ac8669060207d415b8189001203ca015c0fd00061a8c144806d024e012c0d48097073a10741e28659005619a418081f502960622015c00301fa1a8c144806d024e012c0d4809700ee0e6c20d838f000601b40d58197031617640c8802a800700dc017800280c706b40a7402f835a02aa001c003006e03f40a6802f01a6028c0d7806281a703f401b8003029a00bc03c836104ea08fc118819d0a0204a4036804b012e0e7c20783e5035e03f4084804b01e2193c1158678805f01e41b08275047e08c40ce83350dd20ce417b8501025201b402581f5005e025c051876300ba0d9c2b382eb0eb900be0ce833506720bdc09480d3074210041eb839f081e0f9419a833905ee1404025865b0d321a3c0178261059609420a7c07906c2001a0a6c0ab006d034e1b385670ada0c3c2b740ab86c201e40008007800e09d2017c567043e05a4253400386c200dc37480fd0a0204a40368001066a0cec017810901560d64074865f036e089c1128003038e077c11485fd055a18a405682a503b61d9c0768555063a155a055c0ab035602ac01b836100f2034a0a4c311062a1d54076848e82131c3c34140ab805e0d8401b86e901fa1404094806d009619ac325865f034e042400183770155042601781af0cbd02ae1d58001044e071c39385fd0efe1972017c02f035a00bc0d580fd015619aa017c03700f203f4280812900da012c1b08003005e015c1ac80e907b2025c13b8661043a09d2001c0790002028c0018105831e006c050402f81fa08340168361006e01e4280812900da012c04b839b08360e3c01780ab01a7063c0128274805700ac04140ab86ce03f419a8361006e1ba419c82f701d2192c17581f10acd00be03c806d0cd6062c0c78191029e192413d802f0106176a01bc2c1006e02ac0d7867c815700dc0d680fd05821a7c0558665006e0674280812900da012c0628109012d0316160865502960d9c0fa812900da0e741d0841d08020f141eb80d2815706ac01bc0fd05821a7c280812900da000402580c50cca068c082867d044e071c0848097073a0e7c1d0841d081e10041e283ab07ae00dc0554109814e18ca082c66503ea0d9c2258449014103e634f8339066a03e2062c0fd05821a7c280812900da031405181970bad03e617b875f0acd02ae00080f90cfa02ac11240f98caa052c0d1812900da07d41b380d38306080c10d40c5809601dc0a8818f0caa006c0128145029e069c322817b03ae0ba412d875e815708b43394091845a19d201bc1df056a033a003c01d0141000604f8007006e028c00085c504f60c8423b40698d460a94306406584f61762031c6810ba20b0403440038cd2173416080aa800300dc053800100061bf43154003806e029c05185c704f618cc001823504fe18ba001c037014e028c2e3827b0c6600041ac8629000618dc1808091000e1cac31680c503ea18d409c85f7015a018c312814d03321ca2031c04b005e052414c8188806f0004003809f06c2019401b861d0dd2105423b404183ea03e201bc04100ca001c00083590e56046c04f804b06c2055409d813905ea000c01b81050dd2018c06983b3083a0e7404b810f0f0e07d42af855b02ce0c6c31b40d381ea03dc05681f50c01018e04f800100ca04ec17a800706b21cac08d804b04ba042404b40378006055409c813b00820194003800106b21cac08d804b06c2034c031813f0dd2043c3c380ad03ea157c2ad80f906360ed431b840f020e0dd41d585db056a00dc0c0413f8c620c64086406381a6000c04f800100ca055409d82f50272010400383590e56046c0258361012e0e6c1ce841b083a0e141d983c507da0e9409f86e904b202b407c81f50c5a19f40bb8273000b001403142598c02181c18f8272827f19ec0fa813e81a7000c04f800100ca055409d82f502720d6412e80d282ab00041ac81550006027c03282f50e1e068c37e865c82ab000c0008065050a010400383590e56046c025809704e21bf409b870f000e00041ac872b0236012c04b839d083a0fb40208361077e0f443748155001602b4139860682ab0f441df83610dd2001c00083590e56046c0258097073e103c1d5839d083a0fb402085ff02aa0a8412c82730ce5096604d823104b10f460328670877f00041ac865c84e30e8420083f5073a10741f683c507661cac08d836104e203dc07a800b077e07d433d86830dd209cc33e43bf873a) (ReplayFast.packedGroup 6 0x4340a7827705aa06ac0aa83eb0a8903261b080fd0a021a8c146828905e2032200fc12700da012c07b80fd005a025c1cf840f07ca0eac00f8167032e03dc093806d0096000400180fd005a025c1cf840f07ca0eac00f81670736106c1db838506c20b4c150833d066a0024069873f03ce17dc0ca814281a718c40a080610206041c32181b30ba9007e1b0800105a60a84025821d05aa034c00f40f7800600041b080fd01ee196432d83670abe116422d80a103ea0f7207bc12700da012c07e802d012e0e8420083f500060d8407b824f0dd206e40cc81f50ab6084c2af419980b2000410c81990cd1086609380030599075e08384088373049c036804b012e0e7420e83ed078a0ecc001801304320c7c13640f7805a000c1b08339066a0bdc06480f705d605d62c4858d0622162a07bc39d083a0f141d98127000601b400981f50296075c07b40e3883a0fb2064c36106720cd434b869905ee0d9c2c6858f061e164203dc3670479016e32580370b95007e127825104aa08c411b819d0ebe1a7a006c5d1006e197a001c001001a000c05380a30c5a171c0d7822500e61c92001c0c90006000402d81ad003e1bf411381df05aa038a00fc01f019206b4190800100c600343c3807a81cf0edc0a140c981ce0d84001800105a60cf419a81af044a089c11680c881cf05d4186801f001a0d8433d80e70dd21e1a0bac00d023b03f4084407b85ea01ea073c02d00f7007c001836100020b4c150800d00da012c33d873f0c0202b409280970e5e030200fc24f06c2000c00082d3001a01b40258335067601ec03181ad00ca04240868189034603ac04b801f01ce19f2075c0e5023a1d8431681df044d007e11b81ad00ae0a84000804b073e103c1f2825705d205d400f80ea83130d641b082d3066a0cec32f80e785aa089c0ef82aa80f70034001806d0002012c07e8109051a06240b383e5081e0e7c04b811d00f618cc31681af029d01ee00680fd02120a3403680010312012c001816707ca103c1cf809701ce03bc08e83e108360e3c133807b0ede01720b3c28d049e0d8400082d30542012c0b38231046e06743af820b04a906761b086e6831306740d181a7005a0894325822d00ee1c720b3c28d06c2000416982a10096094412b826305d6059a0a4c56d062a1d542b2400d8006000419e8335041a003405380a300ba07d42e38073029203ac3b186330c62189c39f80fd03ce17dc31b8181839a0c0428d4149801a029c05185c700e601740fa800101d609ec03d40eb80ae087a03dc24f06720cd407e82f70c6618dc31383010121017631480370b8d00be1d983c503710036000802f03ea0034075805d00c603f41b086e904ce039419c833504320bdc3b1807b027e045423f814909050176075800d005e07d414680fd00b9055613182610d15017603c836104ea08fc072868f04f601741308637022a0e1a075c3610006000400682d3054201e413a823f046200bc0d0812700da012c04b839f081e0f941d5815501d6018c0cb40eb801a01e41b0800304ea08fc374800104620b4c150802f034201b4093804b012e0e6c20d839f081e0f940aa868700620e7420e8373071e052c00780eb0ee10556025825104c6098416a868a801b00bc0fa8127000601b4000804b06c2003416982a10302086c34880590e7e181c05680c1075a0eac200840f07920ed407981550c66041c2eb8073043d055630381a1041a0cf419a865503ce052c0e681890a3e0c6c0aa421b800600bc0068181000207d41448269088a111c10d821f835a028210dc001041a0cf419a80fd021a086c32d873f039a079c28d4181849e053607e810c801b00bc0d08127000601b4000804b06c2025c1ce839f083a103c1d983c5075600340a681b90d221cfc0c08606829b003401781a100da049c0258097073e103c1d58003043a01940a6421d86c2000416982a100960e5c10d414d86c2000c00082d3054200bc0d0806d024e012c04b839f081e0eac0fa81970012086c0d8814c84371a6439f860c8013049c0368008829b0834000833d066a0c8434c80590e7e02840f3860d039a10e2006c02f034201b4093804b012e0e7c20783e5073a10741e283b303ea000c0008361029a06e416982a104160034128420b84c60b5434d400d878a0ecc036800b001a03cc0ebc20b030506e60fa81a1024e01b41bf414d829a055607e869e829b00bc0d0806d024e012c04b839f081e0f941ce841d078a0ecc001800106c20c7c05582d303620a840aa825081a7098c35040ab8002012c1b082d30542094412b826305d20c940a6402f824e000c0368361015601e413a8025005e0aec1338773051a03f4335402f86c201e413a802505760d8403c82750462099c0258773005e0f94207839f012e067419083d88157000407e80d301560a34086825d035301640ccc07703560282055c0d30352049c001806d0002012c1b08097073e103c1f283ab01560d6433281510cc61cfc0c085fc82a30d6411b802f8002012c1b082d305420944131802e8157034c00181510155065e000804b06c2194c39f85fb03030e8c169417785d2096a0b3c2d50cad054603b8001020b06ac08240ab835201b4093804b012e0e7c20783e500020d84332864b0156198c39f81670bf902ae000804b06c208dc17580ab04ad034e00180fd041a)))) (q (q (q (ReplayFast.packedGroup 6 0x17e01c805500cd017633582890c96013c1b0839f081e0f9402e873f05a6198c150823701d6095a02ec3a108020fd433582890cd20b041c64005800a06840cf864e800b032432f4003858219d2000c05d0006000400281b700bd000e002805d000206dc11381d90006185a034c0b103aa0fcc11681e480bb00140018001067a0cd40d78225044e08b425281e4809704bc306403181a60b4a002c003052600041b080fd000a186408480750202008c0b7800500ba06ac32f400581fa00040028359035a017c0a74005800600041b08031000a01e437482750c3a008c0804005806203f40168003052600040258361067a0cd403480750162040402f81e70032008c05481ab000a0b4c15080bf01460c0432a86910c0e052c0e6806f0185028e05886650bfa04ac05140bf80961834335865b0d3204ac0e6814b025201be1d68401078205dc0b8400583560d8403a8001020202a405880030526012c002806f01461dcc03d86550c0e052c1b381cd017e0eb420083c10a660c3c0b840a386c201d40008101015202c40018293009601c414483010c9617f40e680bf075a10041d08097014e18a2037c003000a0d8403a8001020202a4058804b0cd61a8c094806f0a020eb420083a102ce025a034c003000218740d48150806303f401680030002012c1b0806905a60a84051826700f209d40128023046208fc37b861b0c46184c388803104c20a3412b83e107c60fa420d841d07ee0f7c1b983c30492091c15d800305260b64025872b0c2a052c3a3876d001e05ec0e781c9052a0fe2051c361000201a416982a1049e03f401683350676028c05880d385720aaa051c24f021a000c02586230c26187c0a882eb046e063412b861107d2051c0bd83f7078605b2034c33501fa0ce412782f7005a000c000804b06c20014034826700f209d40118231047e1bdc30d86230c421c44130828d06ce094c22f83e5081e0e7c04b80a304f61712034c33501fa0ce412782f7005a000c1498001067a0cec08681550162017c0f382ad0356034c037806906021d7c34e860706ce0532034c36100ea000408080a90162000c002860d00d2196c0e6876702cf029c31b4155866a0ce412782f70006000431186130c4205441b382eb00ee06ac22e80a080bf0d8402f4151800610aa0a7c00305260004311814f0e6d0536152858681a70cd419c824f05ee19a407580d28253012c30681290cb504be18085fc8253073405f40eb8cd60bac32540d38cd6192c2fe8367039a14ba064c1a50c95017e03a81010032028202ec00300020d8430c865f00ea1d040804005825604bc30580b10c41000e0018005014e0322001c05d0006001405180fd06c2034c2e8810904f619f418084a900ba03f40848003000a028c2e8827b0cfa0c041b0805f0ae9038e327810906c20ce419a82f70cf60bac2c440d386c2000c069805d800a028c053805c81a707d4251800500060d8402f8544815706540bc407b86c20a3a031c1f5039a145a00fc36705d61632002c00300020d8400f8057035a00140318333064201ec08480a108b60c6c22b407b800600040204063835a093c0a7814c800b007c0d68001000a049c0754005803e06b41ac8057000603940008361000a08941138229038e077c190870f00c6053c050807308ae0454180842f0c66041c2eb4063800218a42fe80ad0142076c03981070b990016002801f035a0d6402b800300da0004025832105ea025c1cf840f0756018c0a880410055018e084814f01a60282020c36102a900ae1b0866b0cbe0d9c22d80a080270d840fa83670abd001600f81ad000601b40008361049e00141068227038e077c07e870f008202b4009802b05a6062415081a30ecd004e127833506760b2415680128083001400f8001035a089c0ef8359000601b402585fd029e068c3038097027e038c1ce401380da0d8405682a50b06161418e8766800b007c0d68359000601b4000804b064205cc04b839d073e107420783ed07ca01ec0098041000a018c094820b046e04fc055401380da012c00f8359035a0c840b9809700ae000c000836102aa004a03dc65f0212053c09f867c8027000c1b0807b0025034e069867c82a306b41ac8057000600041b0814105a605440aac1f5087a02820a8c2a10096198c15383970bf905061b086970cd21a8c37481f503e61a72020c39f081e0f941ce841d07da0ecc00f8359000601b4000804b06c2001416982a100c60944094800b00810016001806d0d4619a4002869d027f08dc1394129873e103c1f2835902a21992073c12702521a0200fc01f035e0004112822d0e3e000c1b080e7029e03f405086550e1e01dc22b83010c95039e00f800301fa1c3c0d78001044a08b438f836101ce19c43748673014201dc22b80f786021972073c01f035e0004112822d0e3e000c1b08339066a093c07e870f05ee0bac22980a0819300040d783950449007e00f800300020d8407e8109019219ec02c86e90cfa034c05081ab02d6197a069c36100ee0ee422b40c98212193c1b08339066a093c17582f702e9007e001800106c20cf419a8127003e032407e80d301ee1ba439f81e7021e0654073876b039a0bba073c21d074e18dc20d80e681ef0d8400180e5021a09ec13b82d5022a1a1c09f869504ca121a069c3610002000c072824f051a) (ReplayFast.packedGroup 6 0x2403280a2801300140008009002616aa004c0050002002400985b4801300340048005001e004e0d6835906c600b40e0400f86b206b402b80010b7e169418081f5088e00bc20e83e3014204e42cc800f0b6600041ac85a503ea0c042b482f30291003e1448237088615b40008569062a095c15182d50b7100360328004801300141ac872b00ae00041b080e7001a16ac33e865f0c5a1a0414382c101fa04240b9830108aa002433d813f07da10741ce8097014a1c242e8400d800a06b4006869d01fa1a7c1b381c1000a0d643328633000216d41b1822f003e003c2eb811503361914083819308c500360738005035a0d6439580fd07b200c401e81bd03220104009803f011e00ac3518669060207d40068187038e07741e3836f0c1500ae1ac802b002719d4160865d002619da020c28705121a8a01fc35907b2039c395802b0d4619a418081f508861c8c0c3402b835a015c16080ab03ba04f402081ad06b2015c015403d835a0d641b1802d845e003c00f819b037d007e02b8708801f015c0f481ee801b07d402f4005800a026404f800d0776028c0c7801500021b7c2cd400d800a027c04c8001007e16ac006801f0cbd003601f800f0f0e042401680050c9e05fc33e80010b56003408d809b0602013409e83890e12013c00085ab00da17440528097073a10741e28067030a00f40c9863e809b04e4004403f800a027c04c8001067a0cd4007803f0b6a195402681e70c0e073402d801f0cc9016e34f81f50a3e146c188851c809b00fc00080910b6900fe007802d000a027c04c803f031a00dc0c7804d00da00042d185bf0b3a167c2c9804f051200cc0528758807f001419e8335007e079c007809b00ba1c2402d405f86020fc202dc33d066a079c02e811500b607d402f83010a4611f429f80db0215017e32d86370bb618340e6810708e1016e32585cd0bfa18a40e6810703e211c201fc00f001a093c002809f013204e4018875300b6005401c818f007d016e04d8066807f0d8401f81f500b605040098479018618da02dc2c1012a18d42ec8301020e11f201fc66b0b9a18a40eb8668806300042df86e10b7a167400985a5006e04540eb8592803f01340c7400f87760012006c06d000a046c3a580fd021a00b400f867d0c9e042433d817f046e0bac0188601015a00fc180865f001a063431f8033001e0dcc20e839d07c6025c3a280a5072100fe19a864f01fa042433d82eb000216ac19c82f701c6158c076848f0cda035408940318c9e03f4084867b05d60cd419c82f706c202f4049862d0582038c180865f001a00dc08381150911007e19a800501fa0ce417b833d003e195434f875f00be03f434f875f066a0ce417b836102721a741b380f90b1a07d40768665092200dc08a401f800a03f419a833905ee1d2c036809f0136026419e801f03ce018c037817d031a00dc0c5818f022a06440a2807b007e194c2fd862700b618e411b80ad020e00cc052800f006201fa01fc001039a00fc2cc407b800201ec01f85a280f700fc00085b30b261674175810708e501be19a833905ee00fc02e4063866a0ce417b8001007e16fa00fc335000a03f419e8139003e03440f0822f000602aa02fc1e70c0e0734189852a80bb00042d281f500dd013600d804b802a019a002c00500ee041200fc33506720bdc00083610b4616fc2d986e1003e16f2018c26f072500a61e58082800b0ce419a800501fa028c093812501ce19f4327865f0212180439f830105ee19ec07182eb01de158a002c72b00020d8c02e80fd0146018c0188059000a16ac33e81090602019c01d803d0072045c085819b0c7e17440c98460801300042d5824f00b20d840788067007600e408b810b0915001619e833503ce00141b081f500121954303869f009e052c05681cd0a3e146c1b383170d3a05c416983c305420fdc1d780c6801307d419e833503ce00141b080090052156c0258301039a196a014c1f500de00241b0802905a60a8402f865b0bf600bc02680ad083a0ea4060405f80b2013c0e6860d021e00bc20e839d012e17dc05280670072170a014c2c1019e073432c400983ea0d8421b84390a2e146c13482c100960c0413580ad0cb61a8c0a582d30542002406383ad07561004207837907920ed4007818301e600a403e8191020602342ed403180c603f4051805d00be0d8419a833b006101be00085a30b3206042df405f80be014c054406381fa028c19e833500ba079c002800106c2169432f86650c9617f43358053039a0a24031824f00de0b4c15080090c52029438485cc80df0d8433480e906ce14a2031c339066a198c17b80eb03e2146202fc33d066a079c00083610b4616642d586e100c5017602e80fd014602fc39f824f00de00141b0807b0cfa18b4078810906021d4c02f848b020e174203dc73f049e028c39580c901a61954319807b009e140400980c5012e017c05285d681a707d439f836105120c04221855b058200bc31a841d073a025c052805f0bb103260fa873f049e0d8431b80950ea6017c23c80c3820e176a05fc06f00aa02a619a833905ee00fa051c421019902460688672807f00fc17d406f80020d8419c83350b4616ac2da85bf03ea0c042ad86e10e7e0bdc04885b280bb199407e866b0512192c02780010b4a1854002872b0c52017404b80a50b9a)) (q (ReplayFast.packedGroup 6 0x2d402a805301b90006000801100120164029800f00321abc1ae8013002a002a00cc00f0002014c356400f801e0004018800900b2014c091801d001a169c35b86b5051608cc0158019008a1a9200cc39900a6012400c806b014a00d41bd81a50d6601940818107007a1aaa015c05300b21adc02a86a9054a0a2c04e83db00a20ba417583230d7500760008011002a007402c80530056031a022c28106c90076008801d057e02c200ec00900260044000801506c9004e164809b00b20154029801d00320cec19a83610026067437b82ad054a01a4226401580a603642ca400f8002004402b80530d620d7402980570b420054005c0b106c90006005800100220164061800f0cde0d92007c00100b203642f583648017098400480310022011400780570da60a94096828b055e012436682b9057e029c227842d08a2002c1c0835a801f004413080d901520d74007404580aa1b2406c86c2806300c400880d90089003e029800f01590116029800f017d00c6029800d017d006e02a805301bd00461e98009801200c400d826104c6000406380110d11006e018800900b202f402d86cf014e1a4c02b86d50002006c02e80610da2019c04f804480bb015402c86cb0d9e047c053809d071601740b28142817b00c41328001013a016405e8685018902f60188001017d021604282228063002401880c1017a016402985b70b62097c2d640bd817a031a061c09d0185031e04e80c586ca030e18581be8183002401880bd017f09f40088364817b026c02c805506760cd41b082ab05a5004600e801106860d04126403180a6016435f86c104be1af401885bb0179002602d805300120b5406c86b8816f015c029801d033a00b6001802c8013016c004826100b20b5405b400980b60b5400440b781b21b62004c2bd0012036436b40b1860e0bfa004c001003a0044004824c80b7014c02c805b01621b1a02dc0b704c2016c0548053001e1b1405ec27d06c9016e02980b080170bac0d3874f0e9a0144005823b04721d9c0e881cb06aa016c20840b780a61a9c058c05505aa037a056c3650157027417f8309037d02a600e801106860d0412685e8814707ec21d409f86120d9204cc2c50de9025e10084e6812b0b64171409180fe1062047c2d905c901ce0398075022900f6099803c811b0d241b540858f021042041c6dd06ad0136045811880970d4c025808503f207fc0fd81fd010602340fd81f906a60d441a78345066e13d427884d1042e071415f82d7009a0b2427786f1052213dc21282db06f9020e27d84b7010611ba046c1ed057e038411781370e410216046804b0122080404a834f010a0d1403782c9011d02460258095069e0264042404b809602440468095012e080404cc541062a0d1403782c906d1025e048808d06620cd426d82030dca12b204ac543040213aa049c4eb040e1322047c08f09cd00ee01d86de8123012c048808d83da0d4c046409183f607e41a284fb057e0b5c16484f9011f0c541b4404b86a60d3c02581fb03f213d40f6808d845e06bc113813b00df0afc16b404b869e138c104820108f614f40f6806f069e0d442a98567016a0d1405d822f0a9e0834148829b07de1b6c025836c80df0d3c21f8441055e138c100853d03da01ba042c35309c60824103820108f6130429e808383da08bc0d78227026604dc08880dd010a1b7a025c3510aa6159c1988335066e0b241658559009609e41b2408183da00fa037c2d700de08ba03fc383065501f61a0836480130d04004407b85be0b74013407781760132022c04502c501c6185828280df06bc09d80a080db0d7417e406980021b82033c04502c10146028825680cb01ac0404063882e0ff202fc417079d016e211805a80bb10041de405b88160cba027c057052d01361a1829c80970d84163404186820b9a01fc33f06bd00f603a80fa8007099c001403980ee0aea01bc001036900ce00085be806300042de402f800216e2016c0010b6900ae00085b2803f00042d740158002168a009c0010b31003e000859680130c1c1b24003800a0cf419a8069000a004c37f81af044e000c385809905760054038811b026e04ec0c680370322019c00080090b31000e0098003000a1bcc00680390dfe019a001c01f019a00140d78013044e04ec3798361022a003c001848b0216035c16b4003800a089c09d8002801f0004370800e803f001400986f3003e0014014c1af0776089a00fc0f70e1d004e00280130e3e007c014807700960aea014c01f066a0cf400981e5005600a408a80cb02160aa2015c0050e3e1c22014c0050026197418080fd06e1007e0068013800a06bc1e6400f800216740668361022a164c083848a801300042cd859d0dc2167c2c980ad0066041c052807f01ea0e3c20d83b0800b002402b80050162039419e8335001e078c009400f8012015c00280e5001e004e05b8297002a019c0048359000216d42d28065060216fa007c009035a07a40e0400d800216a2004c005001219f400085ab00ea0d8400680370356063c01080ff02320354336400d81ca02c419e833503ce02dc32f83010239002600280b1067a0cd40f380090dbe00ec03a83610495002607280b70002168c2da859d009e0694038812101fa16fc14483010b4a04c40c680370322167c2c980a5006600a2002c00506b2) (ReplayFast.packedGroup 5 0x7fc275407182b212ca024c0490029018e02980808093081c161401186c20d92007c00f002201242c0400f801e15fa02ec2d900ba018c0474069840e005201cc0390335018e0a98243010a01a40384047802e0224023806280b3025c02c84f8812f07e404b409d813a14ec0fd84f280af015c27a409383f6080429e40818102024a041c08303fa07ec25540838972081c26740618146018404184ae813f017c25981fd09cd017e103805e813b07e410084e0812302440fd82070929024624c81fd092501ee045811480ef0c44203400b80ee02ec15e82d70016044a000c00100f5021e000809e80f3000403c40278002009a042c30b0f2900260b4800880ff07fc0fd846c80cf021c2754035806a07ec104847e80c306440524015810a1444030850d069e143c04882c90a26027426a801500ce13da00ac01500fe10a2030c50f01220b240308512813b021404e851080ef0af403b40858a2602441648433086a088c042841303ee139410884f703fa07c4258809f05a20b3c28286ef0a110246048850505720b5a048c5130696143c16b82af057e1444048835480a30c440288094815b07ec26340ab8a9207ec27e40a983d208ba053c24304ce01c2052c0a303fa080c26d408d811a12ec25f82170999023604684bd041e1322051c201040e07ec25f40a186820cfc17f4061862a0d241b4405f83f6131201ec315080600f2029c31100c100ae0298302800300ac00080a280ab015402f86ea80e3022c038409d86a607ac04e409f8376028204ec2bf007d026e03a8364813307e410a84ce810707e4256407980f2020a046c215042212e2043c20f09b1010e1b28043022901d605b8115023201d401080af0efa011c0028083847e009a040c1fd0eed008601280210e2a0674002407d8a9607ec27f405f80be109a035c4d1042e136a034c17d04ce0c12028c3fb00a1019e15f808080cb021c08c400780f2001a004c34d0011018e373828280c30e04111405d8106025200cc019040207ec29a405b83f6151a02cc1fb0a81015e0fc84e280ab0d3410a836a80a70ffc028c405064d012618883170af1011602281fb040214da022c4df03f213ba018c1f909d50076018801c801f003c2be403d862a0232015c0010861006e015801a806b139c0ff846a8063082414f402b840208240fd84748037006c10281f908c9007627281ff08d1006e23381ff09b5006627681f909b9005610a86f0801704d4005401386220ca2008c00f0af60c3c2bf400f862a0c442bb400b81660262004c31506d6109c02f806303a60cb417640018002002405b835d015601f417f4001800202d400d40098002))) (q (q (ReplayFast.packedGroup 4 0x264035401b800e006a00ec045000f001c002401185f200160028011003900160028062803b01fc002c049000a004403b4005803a0044002822308320e0c01180130ef5008e0298068800b017c002401180020042007c2b1001d0086050804280330284372401181420c2c02686e5011601ec00880470042058c01c4017848a003e00780070031003e02d807d0156014c1594007857e07b4003400d842e0022003c04b007d000e1888002800b00d428a822308260ffc1fd8347002a0014285808f00ba01c2002c001013d000e16c802a80030d04045800109860142000c00100e6013403d80af004e0d0403d80870dca04cc0548002800301cc1a0808b0612013403d80af00ca000404d80408007005c36f800d06c200140078007002e1b7c1b08339066a008c012802d00061ba403c803705ee007c12f806d005d003e012804e800f005c36f8025009e0d84007800580520eec00281b1000d003e19c83350066003c17b82410059016e02d8014804f057c0ae802680870c2c045804280a30c1c021402b80a2029c0154071810a01c424b408582ae056c24f407f80fe13a4104848080c7018c25a81fd09d1018e10380ac80af024c02b40498092018c04f40658172019203bc0890109007600e8223083201dc01a4089841207ec241408588de) (ReplayFast.packedGroup 3 0x12c027800f002a000c00d400f80ee002c00285030026003c283804705a20082009c0450032008c021867e801b00d400980390022010401f8029001a00ba009c00b006e00d400e8015002e02541fd8405002600fa017c0050065002e005801a804b0c540274005804a0114002802e8047008c0338034800f001c02b4051800e0272027c00700b1012e00380608093001c046400580960012023c06f0009011615f80048087001c1104041800e13d201fc00709f100e6003849a806f001c2794035800e13ea019c00709a100be01f8004805b001c265402b800e11d2014c00709b5009e003853a804b07ac0024023800e)) (q (ReplayFast.packedGroup 2 0x8240fd802a80030024000800d000607ec0134001800a000400d40098402000a002c0810122002400280828013000c10380030012071c0244009804a070c0b480550012081c016400d85d20b8417d4003801a000c028400d801a00c40028011001e135c26980230079003e027800d042a004401e80068007) (ReplayFast.packedGroup 1 0x6004400080068007000c100800b00a2007400b804b000a0064045804d00ea00ec00f40058006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16537 : (runProg 5 (evenMask 217) (s16537,get4 s16537 0) p16537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h80 h84 h88 h90 h93 h100 h103 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u120 := (R u116 (R u104 (R u88 Z2923 88) 104) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u102 := (R (R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104) u120 120)
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u48 := (R u112 Z2454 112)
  have u38 := (R u102 Z1924 102)
  have good : Claims4 f s16537 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R u30 Z1513 30) 62),Z3823,Z6200⟩,⟨(R Z269 u38 38),(R u104 (R u102 Z1966 102) 104),(R Z4977 u93 93),Z6592⟩,⟨(R Z651 u93 93),Z2735,(R (R (R Z5362 u90 90) u100 100) u127 127),(R Z651 u93 93)⟩,⟨Z1032,Z3333,(R (R (R Z5706 u100 100) u120 120) u127 127),Z1032⟩⟩,⟨⟨(R u65 Z31 65),(R (R Z1601 u93 93) u127 127),Z3880,Z6284⟩,⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z2189,(R (R Z5101 u84 84) u127 127),Z6700⟩,⟨(R u7 Z713 7),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z5435,(R u7 Z713 7)⟩,⟨(R u7 Z1143 7),Z3386,Z5978,(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1698 65),(R Z4404 u93 93),Z6372⟩,⟨(R Z515 u12 12),Z2310,(R Z5230 u93 93),Z6878⟩,⟨(R (R Z780 u12 12) u48 48),(R u126 (R u121 Z2996 121) 126),(R (R Z5518 u93 93) u120 120),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),Z3503,Z6032,(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩⟩,⟨⟨(R Z162 u12 12),Z1822,(R Z4933 u117 117),Z6464⟩,⟨(R (R u76 Z595 76) u80 80),Z2560,(R (R Z5334 u90 90) u93 93),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z911 u84 84) u90 90),(R u126 (R u121 Z3156 121) 126),(R (R Z5573 u93 93) u117 117),(R (R Z911 u84 84) u90 90)⟩,⟨Z1389,Z3642,(R Z6112 u80 80),Z1389⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u62 (R u30 Z1519 30) 62),Z3829,Z6220⟩,⟨(R u102 Z292 102),(R u7 Z1993 7),Z5031,Z6614⟩,⟨(R u30 Z655 30),(R u126 Z2816 126),(R (R Z5393 u90 90) u117 117),(R u30 Z655 30)⟩,⟨Z1049,Z3353,(R Z5828 u117 117),Z1049⟩⟩,⟨⟨Z35,Z1606,Z3884,(R Z6304 u80 80)⟩,⟨Z387,Z2238,(R (R Z5168 u84 84) u117 117),(R Z6754 u28 28)⟩,⟨(R u7 Z720 7),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z5487 u127 127),(R u7 Z720 7)⟩,⟨(R u7 Z1149 7),Z3424,(R Z5992 u28 28),(R u7 Z1149 7)⟩⟩,⟨⟨Z88,(R Z1735 u38 38),(R (R Z4418 u93 93) u127 127),Z6400⟩,⟨(R u76 Z529 76),Z2401,(R (R Z5234 u93 93) u127 127),(R Z7249 u28 28)⟩,⟨(R u1 Z817 1),(R u57 Z3029 57),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u1 Z817 1)⟩,⟨Z1352,Z3522,Z6048,Z1352⟩⟩,⟨⟨Z194,Z1885,(R (R Z4948 u90 90) u117 117),Z6484⟩,⟨Z605,Z2613,(R (R Z5338 u90 90) u93 93),Z605⟩,⟨Z926,(R (R Z3232 u61 61) u64 64),(R (R (R Z5581 u93 93) u117 117) u120 120),Z926⟩,⟨(R u76 Z1426 76),Z3649,Z6138,(R u76 Z1426 76)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1557,Z3858,Z6240⟩,⟨(R u7 Z305 7),(R u57 Z2086 57),(R Z5050 u127 127),Z6632⟩,⟨(R (R Z699 u80 80) u94 94),Z2827,(R (R Z5413 u90 90) u117 117),(R (R Z699 u80 80) u94 94)⟩,⟨Z1076,Z3373,(R (R Z5836 u120 120) u127 127),Z1076⟩⟩,⟨⟨(R u1 Z39 1),Z1659,(R (R Z4266 u90 90) u100 100),(R Z6324 u80 80)⟩,⟨(R u65 Z424 65),Z2244,(R (R Z5204 u90 90) u117 117),(R Z6808 u28 28)⟩,⟨(R u71 Z742 71),(R u121 Z2949 121),(R (R Z5505 u117 117) u127 127),(R u71 Z742 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z3441,Z6002,(R u88 (R u71 Z1165 71) 88)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1787,Z4614,Z6420⟩,⟨(R u76 Z580 76),(R u112 Z2434 112),(R Z5314 u90 90),Z7548⟩,⟨(R u65 Z849 65),(R u121 Z3047 121),(R (R Z5547 u93 93) u117 117),(R u65 Z849 65)⟩,⟨Z1361,Z3579,Z6068,Z1361⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1895 u38 38),(R Z4952 u93 93),(R Z6544 u28 28)⟩,⟨Z618,(R u116 Z2646 116),(R Z5343 u90 90),Z618⟩,⟨Z943,Z3318,(R Z5631 u127 127),Z943⟩,⟨(R u30 Z1450 30),Z3708,Z6160,(R u30 Z1450 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1574,Z3862,Z6260⟩,⟨(R u71 Z324 71),(R u121 Z2112 121),(R (R (R Z5074 u84 84) u90 90) u93 93),Z6652⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z2837,(R Z5426 u93 93),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u88 Z1114 88),Z3380,Z5964,(R u88 Z1114 88)⟩⟩,⟨⟨(R u65 Z62 65),(R u1 Z1674 1),(R Z4316 u93 93),Z6352⟩,⟨(R u76 Z477 76),(R u112 (R u76 Z2275 76) 112),(R Z5208 u93 93),(R Z6845 u28 28)⟩,⟨(R u71 Z749 71),(R u121 Z2958 121),(R Z5513 u93 93),(R u71 Z749 71)⟩,⟨(R u71 Z1174 71),Z3470,Z6016,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1813 u100 100) u103 103),(R Z4646 u127 127),Z6440⟩,⟨(R u76 Z588 76),(R u57 Z2512 57),(R (R Z5326 u90 90) u127 127),(R Z7751 u28 28)⟩,⟨Z879,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5561 u93 93),Z879⟩,⟨Z1372,Z3611,Z6092,Z1372⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u104 (R u102 Z1953 102) 104),(R Z4971 u93 93),Z6572⟩,⟨Z625,(R u116 Z2694 116),(R (R Z5349 u90 90) u120 120),Z625⟩,⟨Z969,Z3323,(R (R Z5699 u100 100) u120 120),Z969⟩,⟨(R u62 (R u30 Z1504 30) 62),Z3775,Z6180,(R u62 (R u30 Z1504 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u62 (R u30 Z1515 30) 62),Z3826,Z6204⟩,⟨(R Z270 u38 38),(R (R u102 Z1975 102) u110 110),(R (R Z4978 u93 93) u127 127),Z6600⟩,⟨Z652,(R (R Z2740 u54 54) u61 61),(R (R Z5381 u90 90) u127 127),Z652⟩,⟨Z1044,Z3335,(R Z5792 u117 117),Z1044⟩⟩,⟨⟨(R u65 Z32 65),(R (R Z1602 u93 93) u127 127),Z3881,Z6292⟩,⟨(R u7 Z335 7),Z2198,(R (R Z5107 u84 84) u93 93),Z6708⟩,⟨(R u7 Z714 7),(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z5439 u117 117),(R u7 Z714 7)⟩,⟨(R u7 Z1145 7),Z3388,Z5980,(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z67 65),Z1712,(R (R Z4405 u93 93) u117 117),Z6376⟩,⟨(R Z517 u12 12),(R (R Z2318 u46 46) u61 61),(R (R Z5231 u93 93) u117 117),Z7045⟩,⟨(R (R Z783 u12 12) u48 48),(R u126 (R u121 Z2997 121) 126),(R (R Z5520 u93 93) u127 127),(R (R Z783 u12 12) u48 48)⟩,⟨(R u57 Z1239 57),Z3505,Z6036,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z163 u12 12),Z1827,(R Z4936 u127 127),Z6468⟩,⟨(R (R u76 Z597 76) u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5335 u90 90) u93 93),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z914 u84 84) u90 90),(R u126 Z3197 126),(R (R Z5577 u93 93) u117 117),(R (R Z914 u84 84) u90 90)⟩,⟨Z1390,Z3644,Z6120,Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u62 (R u30 Z1520 30) 62),Z3833,Z6224⟩,⟨(R u102 Z293 102),(R u7 Z1995 7),(R Z5032 u117 117),Z6616⟩,⟨Z657,(R u126 (R u102 Z2818 102) 126),(R (R Z5405 u90 90) u120 120),Z657⟩,⟨(R (R Z1073 u93 93) u117 117),Z3355,(R Z5829 u120 120),(R (R Z1073 u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z36 1),(R u30 Z1609 30),Z3886,(R (R Z6312 u28 28) u80 80)⟩,⟨(R u1 Z389 1),Z2239,(R Z5193 u90 90),(R Z6769 u28 28)⟩,⟨(R u7 Z722 7),(R (R (R (R (R Z2904 u24 24) u40 40) u52 52) u54 54) u64 64),(R Z5499 u117 117),(R u7 Z722 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z3425,Z5996,(R u88 (R u71 Z1158 71) 88)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u102 Z1755 102),(R (R Z4420 u93 93) u127 127),Z6404⟩,⟨(R u76 Z574 76),Z2413,(R Z5244 u120 120),Z7274⟩,⟨(R u1 Z823 1),(R u57 Z3030 57),(R (R Z5530 u93 93) u100 100),(R u1 Z823 1)⟩,⟨Z1355,Z3524,Z6052,Z1355⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1888,(R (R Z4949 u90 90) u120 120),Z6492⟩,⟨Z606,Z2632,(R (R (R Z5339 u90 90) u93 93) u127 127),Z606⟩,⟨Z938,(R (R Z3233 u61 61) u64 64),(R (R Z5582 u93 93) u117 117),Z938⟩,⟨(R u76 Z1430 76),Z3651,Z6142,(R u76 Z1430 76)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1558,Z3859,Z6244⟩,⟨(R u7 Z309 7),(R u57 Z2089 57),(R (R Z5057 u84 84) u90 90),Z6638⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z2828,(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1082,Z3375,Z5956,Z1082⟩⟩,⟨⟨(R u1 Z41 1),(R u1 Z1663 1),(R (R Z4298 u90 90) u117 117),(R Z6328 u80 80)⟩,⟨(R u65 Z431 65),Z2256,(R (R Z5205 u90 90) u120 120),(R Z6839 u28 28)⟩,⟨(R u71 Z745 71),(R u121 Z2950 121),(R (R Z5507 u120 120) u127 127),(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),Z3443,Z6004,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1788,Z4632,Z6424⟩,⟨(R u76 Z582 76),(R (R Z2453 u103 103) u127 127),(R Z5322 u90 90),(R Z7589 u28 28)⟩,⟨Z864,(R u121 Z3048 121),(R Z5554 u93 93),Z864⟩,⟨(R Z1363 u28 28),Z3591,Z6072,(R Z1363 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1897,Z4961,(R Z6548 u28 28)⟩,⟨Z620,(R u116 Z2649 116),(R Z5346 u90 90),Z620⟩,⟨(R Z964 u84 84),Z3319,(R (R Z5649 u117 117) u127 127),(R Z964 u84 84)⟩,⟨(R u30 Z1455 30),Z3735,Z6168,(R u30 Z1455 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1577,Z3866,Z6264⟩,⟨(R u71 Z327 71),(R (R Z2159 u46 46) u58 58),(R (R Z5075 u84 84) u90 90),Z6660⟩,⟨Z705,Z2839,(R (R Z5427 u93 93) u117 117),Z705⟩,⟨(R Z1127 u94 94),Z3382,Z5968,(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z63 65),(R u1 Z1675 1),(R (R Z4374 u93 93) u100 100),Z6356⟩,⟨(R u76 Z479 76),(R u112 Z2280 112),Z5209,(R Z6847 u28 28)⟩,⟨(R u71 Z751 71),(R u121 Z2959 121),(R Z5515 u93 93),(R u71 Z751 71)⟩,⟨(R u88 Z1210 88),Z3471,Z6018,(R u88 Z1210 88)⟩⟩,⟨⟨Z141,(R (R Z1814 u100 100) u103 103),(R Z4648 u127 127),Z6448⟩,⟨(R u76 Z592 76),(R u57 Z2518 57),(R (R Z5327 u90 90) u93 93),(R u76 Z592 76)⟩,⟨Z882,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5562 u93 93) u117 117),Z882⟩,⟨Z1373,Z3613,Z6100,Z1373⟩⟩,⟨⟨Z247,(R u104 (R u102 Z1954 102) 104),(R Z4974 u93 93),Z6576⟩,⟨(R Z646 u93 93),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R Z5351 u90 90) u127 127),(R Z646 u93 93)⟩,⟨Z973,Z3324,(R (R Z5701 u100 100) u127 127),Z973⟩,⟨(R u62 (R u30 Z1507 30) 62),Z3776,Z6184,(R u62 (R u30 Z1507 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u62 (R u30 Z1516 30) 62),Z3827,Z6208⟩,⟨Z290,(R u7 Z1990 7),(R Z4987 u117 117),Z6602⟩,⟨Z653,(R (R Z2744 u54 54) u61 61),(R (R Z5386 u90 90) u117 117),Z653⟩,⟨Z1046,Z3351,(R Z5795 u127 127),Z1046⟩⟩,⟨⟨(R u65 Z33 65),(R (R Z1603 u93 93) u127 127),Z3882,(R Z6296 u80 80)⟩,⟨(R u7 Z336 7),Z2207,(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z6721 u28 28)⟩,⟨(R u7 Z716 7),(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z5484 u117 117),(R u7 Z716 7)⟩,⟨(R u7 Z1146 7),Z3390,Z5984,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z69 65),Z1726,(R (R Z4406 u93 93) u117 117),Z6380⟩,⟨(R Z518 u12 12),Z2334,(R (R Z5232 u93 93) u120 120),Z7149⟩,⟨Z811,Z3018,(R (R Z5524 u93 93) u100 100),Z811⟩,⟨(R u57 Z1248 57),Z3519,Z6040,(R u57 Z1248 57)⟩⟩,⟨⟨Z164,Z1833,(R (R Z4938 u90 90) u93 93),Z6472⟩,⟨Z599,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z5336 u90 90) u93 93) u117 117),Z599⟩,⟨Z917,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5578 u93 93) u120 120),Z917⟩,⟨Z1391,Z3645,(R Z6132 u28 28),Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1553,Z3835,Z6232⟩,⟨(R Z294 u72 72),(R u7 Z1996 7),(R Z5035 u127 127),Z6620⟩,⟨Z663,Z2825,(R (R Z5408 u90 90) u117 117),Z663⟩,⟨(R (R Z1074 u93 93) u117 117),Z3357,(R Z5831 u127 127),(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z37 1),(R u88 Z1637 88),Z3939,(R Z6316 u80 80)⟩,⟨(R u1 Z398 1),Z2241,(R (R Z5194 u90 90) u93 93),(R (R Z6783 u28 28) u80 80)⟩,⟨(R u7 Z723 7),(R u57 Z2946 57),(R Z5500 u120 120),(R u7 Z723 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z3427,Z5998,(R u88 (R u71 Z1161 71) 88)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1762 u100 100),Z4590,(R Z6412 u28 28)⟩,⟨(R u76 Z575 76),(R Z2425 u48 48),(R Z5246 u127 127),(R (R Z7445 u28 28) u80 80)⟩,⟨(R u65 Z840 65),(R u57 Z3031 57),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u65 Z840 65)⟩,⟨Z1358,Z3572,Z6056,Z1358⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1893 u38 38),(R Z4950 u90 90),(R Z6536 u28 28)⟩,⟨Z609,(R Z2635 u52 52),(R (R Z5340 u90 90) u100 100),Z609⟩,⟨Z940,(R (R Z3234 u61 61) u64 64),(R (R (R Z5583 u93 93) u117 117) u127 127),Z940⟩,⟨(R u76 Z1439 76),Z3663,Z6144,(R u76 Z1439 76)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1560,Z3860,Z6248⟩,⟨(R u7 Z316 7),(R u57 Z2093 57),(R (R Z5059 u84 84) u93 93),Z6640⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z2830,(R (R (R Z5416 u90 90) u120 120) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u88 Z1103 88),Z3376,Z5958,(R u88 Z1103 88)⟩⟩,⟨⟨(R u1 Z42 1),(R u1 Z1666 1),(R (R Z4300 u90 90) u117 117),(R Z6340 u80 80)⟩,⟨Z440,(R u76 Z2272 76),(R Z5206 u90 90),(R Z6840 u28 28)⟩,⟨(R u71 Z746 71),(R u121 Z2954 121),(R (R Z5509 u93 93) u100 100),(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),Z3445,Z6008,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1790,(R Z4633 u117 117),Z6428⟩,⟨(R u76 Z586 76),(R u112 (R u104 Z2485 104) 112),(R (R Z5323 u90 90) u117 117),Z7614⟩,⟨Z868,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5555 u93 93) u117 117),Z868⟩,⟨(R Z1364 u28 28),Z3609,Z6076,(R Z1364 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1923 u103 103) u117 117),(R Z4966 u93 93),(R Z6560 u28 28)⟩,⟨Z621,Z2658,(R Z5347 u90 90),Z621⟩,⟨(R Z966 u84 84),Z3321,(R (R Z5683 u100 100) u117 117),(R Z966 u84 84)⟩,⟨Z1461,Z3754,Z6172,Z1461⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1578,Z3868,Z6268⟩,⟨(R u71 Z328 71),(R Z2185 u110 110),(R (R (R Z5084 u84 84) u90 90) u117 117),Z6664⟩,⟨(R u7 Z707 7),Z2840,(R (R Z5428 u93 93) u120 120),(R u7 Z707 7)⟩,⟨Z1129,Z3384,(R Z5972 u80 80),Z1129⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1689 65),(R Z4392 u93 93),(R Z6364 u28 28)⟩,⟨Z493,(R u112 (R u76 Z2281 76) 112),(R Z5221 u127 127),Z6860⟩,⟨(R Z754 u80 80),(R u121 Z2960 121),(R Z5516 u93 93),(R Z754 u80 80)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z3472,Z6020,(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩⟩,⟨⟨Z157,(R (R Z1816 u100 100) u103 103),(R Z4706 u127 127),(R Z6456 u28 28)⟩,⟨(R (R u76 Z593 76) u80 80),(R u121 Z2541 121),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R u76 Z593 76) u80 80)⟩,⟨Z897,(R u116 Z3117 116),(R (R Z5563 u93 93) u120 120),Z897⟩,⟨Z1375,Z3620,Z6104,Z1375⟩⟩,⟨⟨Z259,(R u104 (R u102 Z1962 102) 104),(R (R Z4975 u93 93) u117 117),Z6580⟩,⟨(R Z649 u93 93),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R (R Z5360 u90 90) u100 100) u120 120),(R Z649 u93 93)⟩,⟨Z1023,Z3325,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1023⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3787,Z6188,(R u62 (R u30 Z1509 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u62 (R u30 Z1518 30) 62),Z3828,Z6212⟩,⟨(R u102 Z291 102),(R u7 Z1992 7),(R Z4994 u100 100),Z6604⟩,⟨Z654,(R u126 (R u102 Z2815 102) 126),(R (R Z5389 u90 90) u127 127),Z654⟩,⟨Z1047,Z3352,(R Z5810 u127 127),Z1047⟩⟩,⟨⟨(R u65 Z34 65),(R (R Z1605 u93 93) u127 127),Z3883,(R Z6300 u80 80)⟩,⟨(R u7 Z339 7),Z2233,(R (R (R Z5114 u84 84) u93 93) u127 127),Z6745⟩,⟨(R u7 Z719 7),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z5485 u120 120),(R u7 Z719 7)⟩,⟨(R u7 Z1148 7),Z3422,(R Z5990 u28 28),(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1734 u38 38),(R (R Z4408 u93 93) u117 117),Z6392⟩,⟨Z519,(R Z2342 u110 110),(R Z5233 u93 93),Z7155⟩,⟨(R u1 Z814 1),(R u57 Z3019 57),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u1 Z814 1)⟩,⟨Z1341,Z3521,(R Z6044 u80 80),Z1341⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z1871,(R Z4939 u90 90),Z6480⟩,⟨Z603,Z2611,(R (R (R Z5337 u90 90) u93 93) u120 120),Z603⟩,⟨Z922,Z3231,(R (R Z5580 u93 93) u127 127),Z922⟩,⟨Z1393,Z3647,Z6136,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1554,Z3854,(R Z6236 u80 80)⟩,⟨(R u7 Z303 7),(R u7 Z1997 7),(R Z5047 u117 117),Z6628⟩,⟨Z683,Z2826,(R (R (R Z5412 u90 90) u117 117) u120 120),Z683⟩,⟨(R (R Z1075 u93 93) u117 117),Z3372,(R (R Z5834 u117 117) u127 127),(R (R Z1075 u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1655 u80 80) u94 94) u128 128),Z4092,(R Z6320 u80 80)⟩,⟨(R u65 Z418 65),Z2242,(R Z5195 u90 90),(R Z6786 u80 80)⟩,⟨(R u7 Z725 7),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5502 u127 127),(R u7 Z725 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z3428,Z6000,(R u88 (R u71 Z1163 71) 88)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1765,(R Z4610 u120 120),Z6416⟩,⟨(R u76 Z576 76),(R u112 Z2431 112),(R (R Z5313 u90 90) u93 93),(R Z7470 u80 80)⟩,⟨(R u65 Z843 65),(R u121 Z3046 121),(R Z5546 u93 93),(R u65 Z843 65)⟩,⟨Z1359,Z3575,(R Z6064 u28 28),Z1359⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1894 u38 38),(R (R Z4951 u90 90) u127 127),(R Z6542 u28 28)⟩,⟨Z615,(R u116 Z2645 116),(R Z5342 u90 90),Z615⟩,⟨Z942,Z3317,(R (R (R Z5585 u93 93) u120 120) u127 127),Z942⟩,⟨(R (R Z1442 u84 84) u90 90),Z3707,Z6148,(R (R Z1442 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1566,Z3861,(R Z6256 u28 28)⟩,⟨(R u7 Z317 7),(R u57 Z2095 57),(R (R Z5070 u84 84) u120 120),Z6644⟩,⟨(R (R Z703 u94 94) u110 110),Z2836,(R Z5423 u93 93),(R (R Z703 u94 94) u110 110)⟩,⟨(R u88 Z1105 88),Z3378,Z5960,(R u88 Z1105 88)⟩⟩,⟨⟨(R u1 Z45 1),(R u1 Z1672 1),(R Z4313 u93 93),(R Z6348 u80 80)⟩,⟨Z459,(R u112 Z2274 112),(R (R Z5207 u90 90) u127 127),(R Z6841 u28 28)⟩,⟨(R u71 Z748 71),(R u121 Z2956 121),(R Z5511 u93 93),(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),Z3469,Z6014,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1791,(R Z4636 u117 117),Z6436⟩,⟨(R u76 Z587 76),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R Z5324 u90 90) u120 120),(R Z7745 u28 28)⟩,⟨Z877,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5558 u93 93) u127 127),Z877⟩,⟨(R Z1365 u28 28),Z3610,Z6080,(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u104 (R u102 Z1951 102) 104),(R (R Z4967 u93 93) u100 100),(R Z6568 u28 28)⟩,⟨Z623,Z2665,(R (R Z5348 u90 90) u117 117),Z623⟩,⟨(R Z968 u84 84),Z3322,(R (R Z5698 u100 100) u117 117),(R Z968 u84 84)⟩,⟨(R Z1473 u61 61),Z3756,(R Z6176 u80 80),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1579,Z3875,Z6272⟩,⟨(R u71 Z330 71),(R Z2187 u110 110),(R (R (R Z5085 u84 84) u90 90) u120 120),Z6672⟩,⟨(R u7 Z710 7),Z2842,(R (R Z5430 u93 93) u127 127),(R u7 Z710 7)⟩,⟨(R u7 Z1141 7),Z3385,Z5976,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1692 65),(R Z4402 u93 93),Z6368⟩,⟨(R Z514 u12 12),(R u112 (R u76 Z2287 76) 112),(R Z5222 u93 93),Z6866⟩,⟨(R Z779 u12 12),(R u126 (R u121 Z2992 121) 126),(R (R Z5517 u93 93) u117 117),(R Z779 u12 12)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),Z3501,Z6028,(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩⟩,⟨⟨Z160,Z1820,(R Z4707 u127 127),Z6460⟩,⟨(R (R u76 Z594 76) u80 80),(R u121 Z2542 121),(R (R Z5330 u90 90) u93 93),(R (R u76 Z594 76) u80 80)⟩,⟨Z909,(R Z3120 u128 128),(R (R Z5565 u93 93) u127 127),Z909⟩,⟨Z1384,Z3632,Z6108,Z1384⟩⟩,⟨⟨Z268,(R u104 (R u102 Z1963 102) 104),(R (R Z4976 u93 93) u120 120),Z6588⟩,⟨(R Z650 u93 93),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R Z5361 u90 90) u100 100),(R Z650 u93 93)⟩,⟨Z1027,Z3326,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1027⟩,⟨(R u62 (R u30 Z1510 30) 62),Z3803,(R Z6196 u28 28),(R u62 (R u30 Z1510 30) 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p16537 ok16537)
