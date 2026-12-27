import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33765 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 828755801064947750) (lf 155653)) (node (lf 94569476931722) (lf 864776897476165660) (lf 94569476931722) (lf 94569476931722)) (node (lf 13758980237) (lf 9150539935839179931724) (lf 13758980237) (lf 13758980237)) (node (lf 1117024664621449416) (lf 1044919782924828680) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7527046286980775231620) (lf 981879286095626284) (lf 7969885257028256448574) (lf 7527046286980775231620)) (node (lf 8855301943827497320592) (lf 1116987273641410604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726248130400518164) (lf 126459138850916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 999910174259494920) (lf 974899) (lf 974899))) (node (node (lf 50029859676187) (lf 126453166194790) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935550622) (lf 112162400469046) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869909) (lf 138001058578458) (lf 6241869909) (lf 6241869909)) (node (lf 1941725) (lf 7453376395475658784780) (lf 1941725) (lf 1941725))) (node (node (lf 106113677893777) (lf 13690830872) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 7822338327135587500096) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 138002266783818) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3539321) (lf 7231979452087373643814) (lf 1597587)) (node (lf 130303739125901) (lf 8486421093999130017820) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 8855473095452583051340) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 765703198936973320) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 9329000506) (lf 8191264204709729747014) (lf 1695903)) (node (lf 34638307680295) (lf 900814490588217388) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 137999045009434) (lf 14564384967) (lf 14564384967)) (node (lf 1126035161941164210) (lf 891789696731086860) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981871590588432522) (lf 900805692213133336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695649) (lf 136351656640566) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826911) (lf 1130512368859136032) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1044919782924828692) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 1117012562409111576) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 125357211287616) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 1044942873944719428) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 7453250302382673575962) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 109960491499544) (lf 8560181056392919564330) (lf 319495)) (node (lf 4228243499) (lf 8412697168098940895260) (lf 4228243499) (lf 4228243499)) (node (lf 1679561) (lf 1026937270387376212) (lf 1679561) (lf 1679561)) (node (lf 13503516619794991923246) (lf 101166881308680) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 1117002668079775816) (lf 1204243) (lf 1204243)) (node (lf 12282388647) (lf 8855401020266358947884) (lf 12282388647) (lf 12282388647)) (node (lf 48933972287513) (lf 138003205521416) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577650871) (lf 6051252709085342334988) (lf 16577650871) (lf 16577650871))) (node (node (lf 120957017759898) (lf 1116987273641295896) (lf 120957017759898) (lf 120957017759898)) (node (lf 13624729795) (lf 1117002666804314170) (lf 13624729795) (lf 13624729795)) (node (lf 14832836769) (lf 1130507971215212582) (lf 14832836769) (lf 14832836769)) (node (lf 3293455) (lf 101166210138132) (lf 3293455) (lf 3293455))) (node (node (lf 127005875298467) (lf 6715389547731715719196) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 8412670170690432434248) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 76967156219912) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 7231979448788838760480) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1663115) (lf 954848892238331932) (lf 7969885249331675054128) (lf 1663115)) (node (lf 1450033) (lf 7084369473998944649260) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 125358687682646) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 891817184522125320) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429905055) (lf 1117010364661170262) (lf 14429905055) (lf 14429905055)) (node (lf 4094124061) (lf 131952938975276) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1130512367516958732) (lf 1794139) (lf 1794139)) (node (lf 1153058409375531192) (lf 7453232280287582666764) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12819095707) (lf 12885426200) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 1117018059967332410) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1130531061228175402) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 972885277557686292) (lf 3178785) (lf 3178785))) (node (node (lf 7046832137) (lf 864776894657544220) (lf 7046832137) (lf 7046832137)) (node (lf 99740291233317385788735498) (lf 125357748158536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161865) (lf 12348194824) (lf 7584161865) (lf 7584161865)) (node (lf 3318163) (lf 8781397866791225835556) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 7010555472807673069606) (lf 286739)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738501) (lf 117661435084876) (lf 14832738501) (lf 14832738501)) (node (lf 61030076604459) (lf 882793492458504200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 1116987274916986924) (lf 8781623061066245931070) (lf 647185)) (node (lf 3959873587) (lf 7822284272944942678060) (lf 3959873587) (lf 3959873587)) (node (lf 120960776315090) (lf 9150666049822886068324) (lf 120960776315090) (lf 120960776315090)) (node (lf 679987) (lf 1071975465952673800) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 15436177510) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 8412679167994082541622) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 1130514567479771162) (lf 6241820701) (lf 6241820701)) (node (lf 17249018049) (lf 720660604922314772) (lf 17249018049) (lf 17249018049))) (node (node (lf 864779649745649808) (lf 116555346771992) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768226848774) (lf 9150503900445091135552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062975421309026468) (lf 138004682702958) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 7969714100451206758426) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3391869) (lf 8560181054193896308774) (lf 872488965)) (node (lf 130303739076749) (lf 112160655638556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827023) (lf 13691076684) (lf 1827023) (lf 1827023)) (node (lf 16175177933) (lf 891803990382395400) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 900825483422728203) (lf 8560262136579375169606) (lf 1140957193)) (node (lf 1396180759832092722) (lf 7896125292435443646508) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 14967038151) (lf 137999044263944) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 1044912086343385100) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521691) (lf 981870486713761816) (lf 51129505521691) (lf 51129505521691)) (node (lf 1153027620231053472) (lf 963875879145439290) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12913148743045081579550) (lf 1130534359092019232) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227913) (lf 765699900402040852) (lf 3227913) (lf 3227913))) (node (node (lf 11611185315) (lf 1080989262411497496) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 9150666030031676768320) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608413863) (lf 1130522267014070342) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 8560172040397571784730) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1677860873) (lf 119856096296984) (lf 855785096081817648) (lf 1677860873)) (node (lf 7449600047) (lf 1026906484061798428) (lf 7449600047) (lf 7449600047)) (node (lf 1679505) (lf 8855473099850629562452) (lf 1679505) (lf 1679505)) (node (lf 131957436235950) (lf 972874282441244680) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1728659) (lf 981896878281670732) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651925158) (lf 119858310889516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048106303450790821912) (lf 76973665845260) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1693419988264583272) (lf 7010483400919983849484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302559) (lf 1080963973643681816) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 112157300195386) (lf 15235375299) (lf 15235375299)) (node (lf 2105505) (lf 1130522264866586662) (lf 2105505) (lf 2105505)) (node (lf 3227925) (lf 792726996127137812) (lf 3227925) (lf 3227925))) (node (node (lf 126456052375714) (lf 7527046286976412385308) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906181) (lf 8043744296414825070664) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274597) (lf 765688905285599240) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 7969876233336327274528) (lf 3490133) (lf 3490133)))) (node (node (node (lf 81000833945388945089052676) (lf 85769020735495) (lf 8781695110963702595632) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 8412535047308448284716) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 131955757547606) (lf 14430134467) (lf 14430134467)) (node (lf 16175194289) (lf 1071961172301299720) (lf 16175194289) (lf 16175194289))) (node (node (lf 14362787998) (lf 1035947770391609434) (lf 14362787998) (lf 14362787998)) (node (lf 1564735) (lf 12214288438) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 1130534357749841932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 7453250294686092181516) (lf 1007675) (lf 1007675))) (node (node (lf 14966841503) (lf 981894675969933336) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 131948912394298) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280612) (lf 1130507971886301232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 999907975236206612) (lf 3227943) (lf 3227943))) (node (node (lf 1333122667527831560) (lf 1026906483658801180) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 981897982156300426) (lf 1080973869248757832) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608659657) (lf 111055640625160) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 7231916400593078714404) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 855785095410728998) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 8412616103305648078876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15906480269) (lf 9150566957436944203852) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 747687700647411720) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 12214255627) (lf 8560181070686570725444) (lf 1187979)) (node (lf 12282388643) (lf 864785693569187884) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 15435907174) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 720652908340871180) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897477251082) (lf 1138794) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047702560) (lf 119858981978166) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832853197) (lf 1130534358689366042) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 792718200033984532) (lf 3187075) (lf 3187075))) (node (node (lf 11208532131) (lf 981902372551442456) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 954868681233039424) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616103) (lf 1130522266477199422) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 6494001596149522546714) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 828759099868315690) (lf 1409392645)) (node (lf 1062944631225090188) (lf 8486457122796149047324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 8043744303011894837332) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 1071947978161569800) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 1116998270033264704) (lf 8191327257303536304202) (lf 3288473609)) (node (lf 12416639155) (lf 8855355984270085161004) (lf 12416639155) (lf 12416639155)) (node (lf 1777753) (lf 137999849668616) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 6272586616372495335436) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521685) (lf 1080949679992307736) (lf 51129505521685) (lf 51129505521685)) (node (lf 5033730115) (lf 105560230330426) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 1130507971080994852) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 882793492458504212) (lf 3195149) (lf 3195149))) (node (node (lf 15369347237) (lf 1117019159478976536) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 8043699260418551283784) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 1130522267282505802) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 6494001599448057430048) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 196619) (lf 1044936280431722544) (lf 1138699)) (node (lf 16040468655) (lf 9150620974244193681436) (lf 16040468655) (lf 16040468655)) (node (lf 1974417) (lf 14227947604) (lf 1974417) (lf 1974417)) (node (lf 131407076245678) (lf 107764488110088) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46731190542357) (lf 13690830859) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 125355869110316) (lf 16711688377) (lf 16711688377)) (node (lf 14564384969) (lf 1130491476795719692) (lf 14564384969) (lf 14564384969)) (node (lf 136905775325369) (lf 7969714092754625363980) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228112411) (lf 126450682773528) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 116555346772026) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (node (lf 3195163) (lf 972874282441244692) (lf 3195163) (lf 3195163))) (node (node (lf 2617548809) (lf 8855211860285916020764) (lf 2617548809) (lf 2617548809)) (node (lf 58829174317131) (lf 8486484168583169130568) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274569) (lf 909804095508938760) (lf 7047274569) (lf 7047274569)) (node (lf 3227993) (lf 8560181050895361425440) (lf 3227993) (lf 3227993)))) (node (node (node (lf 95118293049477) (lf 10469212171) (lf 1071965575314260038) (lf 95118293049477)) (node (lf 132503030849709) (lf 100067101294636) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 1035947768177016922) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952553) (lf 1044942872669356040) (lf 17248952553) (lf 17248952553))) (node (node (lf 48929945329673) (lf 14630469643) (lf 48929945329673) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 7822320307239519846454) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 138001460477972) (lf 122610245001371) (lf 122610245001371)) (node (lf 892989) (lf 7453277316283856453644) (lf 892989) (lf 892989))) (node (node (lf 35736342700049) (lf 1117002666804314136) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840311429) (lf 7527172407557188288576) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132963) (lf 1130525564072607792) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522857) (lf 1044953867785797652) (lf 3522857) (lf 3522857))) (node (node (lf 32438747488291) (lf 10469457948) (lf 32438747488291) (lf 32438747488291)) (node (lf 51132458688581) (lf 131954818023496) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803301) (lf 130849265844232) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539301) (lf 8781442902787499622436) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 972878685722574886) (lf 1204363)) (node (lf 97318390292621) (lf 109961632350236) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 8855464088253328293964) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 891802890870751240) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 112159514787898) (lf 8781623064364780814404) (lf 1302667)) (node (lf 1507506) (lf 7527172396562072010796) (lf 1507506) (lf 1507506)) (node (lf 14564384979) (lf 1117024657037197418) (lf 14564384979) (lf 14564384979)) (node (lf 2056371) (lf 792710503452540940) (lf 2056371) (lf 2056371))) (node (node (lf 711654513434574986) (lf 16644137080) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197744825) (lf 8855473083357955145782) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810589) (lf 1130500274231050272) (lf 1810589) (lf 1810589)) (node (lf 3318163) (lf 891797393312530452) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 1117010363385823256) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575462789314) (lf 8412679173491640680512) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407277777123) (lf 1130534361105285182) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 7453232287984164061210) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 94560952975371) (lf 7969786166841337839658) (lf 13221601413)) (node (lf 3288719399) (lf 116558702215196) (lf 3288719399) (lf 3288719399)) (node (lf 13893214409) (lf 8412697198885266473044) (lf 13893214409) (lf 13893214409)) (node (lf 62129856929871) (lf 909820588183601160) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187981) (lf 954873077803057163) (lf 8781695132953935151192) (lf 1187981)) (node (lf 135802102669479) (lf 954857686116761644) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 138001460477960) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 7231817308207136849932) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 900814488306286616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277955) (lf 981894675969933370) (lf 13356277955) (lf 13356277955)) (node (lf 14967054497) (lf 1130534359360454692) (lf 14967054497) (lf 14967054497)) (node (lf 3162383) (lf 1044923081459761172) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 868376) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 8855355999663247949896) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1130531064315183192) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260747) (lf 7010555469509138186272) (lf 3260747) (lf 3260747)))) (node (node (node (lf 614411) (lf 85771235573788) (lf 8781505959779352690736) (lf 614411)) (node (lf 12819226791) (lf 9150666010240467468316) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 8412697199984778100822) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 122058139484168) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981046450943836164) (lf 116557561544788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 1080958476085968940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1130496974353940492) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315186392) (lf 6494001588452941152268) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1319071) (lf 963875879145439256) (lf 1319071) (lf 1319071)) (node (lf 97926681079912863791333380) (lf 1035947767908483130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 1130512369530224682) (lf 15504023779) (lf 15504023779)) (node (lf 3326235) (lf 882809985133166612) (lf 3326235) (lf 3326235))) (node (node (lf 7046750217) (lf 7379517370382741323804) (lf 7046750217) (lf 7046750217)) (node (lf 58829979607107) (lf 8486529204579442917448) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032805) (lf 87963077869576) (lf 8121032805) (lf 8121032805)) (node (lf 3490139) (lf 828753601907441700) (lf 3490139) (lf 3490139)))) (node (node (node (lf 6346382602072256233604) (lf 864785690750451719) (lf 7305793463174249873470) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 1026915279751823404) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 131956025983066) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014896) (lf 999907975236206600) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1261056276323049480) (lf 1080989264223535204) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 106115691372719) (lf 8855337975369133785142) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029609626) (lf 1130493676758532122) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056429) (lf 1044936278015803404) (lf 2056429) (lf 2056429))) (node (node (lf 10625612834976808796176) (lf 1026932871938015256) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412634141899923931268) (lf 8412616123096857378880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309867) (lf 6051252716781923729434) (lf 3309867) (lf 3309867))) (node (node (lf 90068884478223274941366282) (lf 7896071240443822080028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601103884) (lf 8412670172889455689804) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1117024664621465828) (lf 855768595756695560) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3441003) (lf 7453376408669798318116) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 7305676356389798494246) (lf 286725)) (node (lf 95668988559498) (lf 8855301932278463594524) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886871749) (lf 116561923440716) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030211084331) (lf 747685501624123400) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 139275) (lf 1026915282369413164) (lf 8560181067388035842110) (lf 139275)) (node (lf 1080969475564880016) (lf 11543199788) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311307530437) (lf 1080989262411546724) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007715) (lf 1044946171204288520) (lf 1007715) (lf 1007715))) (node (node (lf 32437539397651) (lf 1080990363735162982) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935485086) (lf 8412670160794827784246) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869901) (lf 1130507970409906202) (lf 6241869901) (lf 6241869901)) (node (lf 140754267504860) (lf 7969885229540465754124) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10805813393) (lf 963886874261880856) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 8412634137495366893632) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040516) (lf 138003206307928) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3187075) (lf 8560145025396877279270) (lf 1597603)) (node (lf 97318390243469) (lf 918820093004709916) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 126457528238156) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 792724797103849480) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 131950724382778) (lf 8560199086184591867974) (lf 1695919)) (node (lf 65425170161703) (lf 8855337969871575646252) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577667287) (lf 138002266234954) (lf 16577667287) (lf 16577667287)) (node (lf 991349) (lf 909804095509004300) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 918820090991050776) (lf 1286173) (lf 1286173)) (node (lf 869299194036617376) (lf 900825483422728250) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913148743045081579550) (lf 1130514567882424352) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3383707) (lf 1071941381091704852) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 14630469656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 8855473088855513284672) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 1130531062973005892) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 7969759136447480545306) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 112159514787864) (lf 8781541985277836836906) (lf 581639)) (node (lf 7449468971) (lf 981870487788011548) (lf 7449468971) (lf 7449468971)) (node (lf 16174915785) (lf 8855464092651374805076) (lf 16174915785) (lf 16174915785)) (node (lf 132507192058063) (lf 855780690384781320) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812111379) (lf 13422362635) (lf 1812111379) (lf 1812111379)) (node (lf 12819292327) (lf 117659287601196) (lf 12819292327) (lf 12819292327)) (node (lf 66526426865689) (lf 138003608223752) (lf 66526426865689) (lf 66526426865689)) (node (lf 1117028512710705334) (lf 6125039685380314759180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990879889489084556) (lf 11543085080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 13422362682) (lf 14161600707) (lf 14161600707)) (node (lf 1810593) (lf 1130511269750145062) (lf 1810593) (lf 1810593)) (node (lf 3326223) (lf 891803990382395412) (lf 3326223) (lf 3326223))) (node (node (lf 127005875364007) (lf 774704901707366428) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 954873079279550536) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129454243941) (lf 693631310173929480) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391829) (lf 7969849211738563002400) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155085) (lf 981870490002604060) (lf 8560181059691454447664) (lf 1155085)) (node (lf 4362477615) (lf 7379517379178834346028) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 126458199326806) (lf 14295916739) (lf 14295916739)) (node (lf 16175194345) (lf 972881979022753800) (lf 16175194345) (lf 16175194345))) (node (node (lf 12215107730) (lf 14362001419) (lf 12215107730) (lf 12215107730)) (node (lf 4362575917) (lf 136350985551916) (lf 4362575917) (lf 4362575917)) (node (lf 52233044189211) (lf 1130514566540247052) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056315) (lf 8560036924712169029644) (lf 2056315) (lf 2056315))) (node (node (lf 14966579355) (lf 918844280247222296) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 15301640250) (lf 117111747322053) (lf 117111747322053)) (node (lf 1035953273856082082) (lf 1130534359763107882) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211553) (lf 1044942872669356052) (lf 3211553) (lf 3211553))) (node (node (lf 1333122667527847972) (lf 900805692213379100) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410282221763) (lf 8855473093253559795784) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032777) (lf 104457765552136) (lf 8121032777) (lf 8121032777)) (node (lf 3342687) (lf 7969759141945038684196) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7305703377987562766374) (lf 548883)) (node (lf 24741897609229) (lf 7822320292945868685340) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 8412697194487219961932) (lf 15906480325) (lf 15906480325)) (node (lf 109412288176133265261609034) (lf 891800691847462920) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253963) (lf 11543085067) (lf 8781695118660283990078) (lf 253963)) (node (lf 1499315) (lf 8043645201829859950636) (lf 1499315) (lf 1499315)) (node (lf 118761551708356) (lf 131956697071716) (lf 118761551708356) (lf 118761551708356)) (node (lf 111830139851395718072385586) (lf 1044957166320730120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707987) (lf 131950724382826) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356260897) (lf 8855401025763917086774) (lf 35738356260897) (lf 35738356260897)) (node (lf 6241755165) (lf 1130522264061280282) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 738675003700232212) (lf 2105585) (lf 2105585))) (node (node (lf 1335331) (lf 1080980466318344216) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 112163071557696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062977070777794724) (lf 1130511271360757822) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391803) (lf 8560009910810986151962) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 7969903258232626429990) (lf 1409359877)) (node (lf 792728653582860428) (lf 7896161312436369653788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1958095) (lf 9150666036628746534988) (lf 1958095) (lf 1958095)) (node (lf 16175177901) (lf 909818389160312840) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 1026926277485690944) (lf 8781623065464292442182) (lf 2214731789)) (node (lf 1396180759362289702) (lf 8043699245025388494892) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16577716439) (lf 87968782221320) (lf 16577716439) (lf 16577716439)) (node (lf 8121147495) (lf 1071933684510261260) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 1026906483658555416) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027619828400288) (lf 981890277923356730) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14967070935) (lf 1130494776941264932) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 792721498568917012) (lf 3260681) (lf 3260681))) (node (node (lf 125905692565667) (lf 1117018059967332376) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 131954281152576) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 1130525565549002822) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 7969885237237047148570) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899086345) (lf 125353654517784) (lf 882806693846089776) (lf 4899086345)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 16174915729) (lf 126458065109076) (lf 16174915729) (lf 16174915729)) (node (lf 1080995317645164718) (lf 1044931877552914440) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013756563) (lf 1026932874555457612) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1026915280154820652) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 76974068498444) (lf 14564384981) (lf 14564384981)) (node (lf 1693419988264583256) (lf 7231844329804901122060) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846491) (lf 12214255640) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1080976068271767610) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153043565163249824) (lf 1130525563401519142) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3490073) (lf 909820588183601172) (lf 3490073) (lf 3490073))) (node (node (lf 126456052433063) (lf 8043555121041219354652) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638143177) (lf 8412679177889687191624) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 792710503452475400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539285) (lf 8560172043696106668064) (lf 3539285) (lf 3539285)))) (node (node (node (lf 81000834017446539126980612) (lf 85771235967004) (lf 1044939579503476798) (lf 81000834017446539126980612)) (node (lf 7583834161) (lf 8486322023603420708908) (lf 7583834161) (lf 7583834161)) (node (lf 14430134419) (lf 136353804124246) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 891820483057057800) (lf 16175177961) (lf 16175177961))) (node (node (lf 117659959279762) (lf 119856096428122) (lf 117659959279762) (lf 117659959279762)) (node (lf 35738356244535) (lf 7379562420672666271798) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 137999044263956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 7969759128750899150860) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 1026930672914726936) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 868410) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678058756990325784612) (lf 1130511270421233712) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309863) (lf 999910174259494932) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 85769020981276) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 1117002666804592712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905372803303) (lf 118753161543688) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424613) (lf 7305703376888051138596) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 882806693175001126) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 900805694495195164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 119860458373196) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194667) (lf 792723697592205320) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302673) (lf 12214951990) (lf 8560199085085080240196) (lf 1302673)) (node (lf 12282388627) (lf 8855301941074556616748) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 9150666050922397696102) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 738667307118788620) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 1117024658312331376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 1026920777712959542) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832853149) (lf 1130493677161185312) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 101165404733460) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 1026938369496236056) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8855392024062220468288) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 1130525565012131902) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 828753601236353050) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 7010555475006696325162) (lf 4630618117)) (node (lf 1062946280693858444) (lf 954848890023739420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 8855401042256591503444) (lf 14966972615) (lf 14966972615)) (node (lf 1080994217999302828) (lf 792726996127137800) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288604689) (lf 12885426187) (lf 8560262138778398425162) (lf 3288604689)) (node (lf 105015777091751) (lf 9150503889449974857772) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 138000118136840) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521677) (lf 1116978477548142616) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033746499) (lf 1080969471201902650) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 1130512369127571492) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244301) (lf 891800691847462932) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 15435874328) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 8412634141893413404744) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805189808295) (lf 1130525565817438282) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490121) (lf 828753601639006240) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 1138712) (lf 7231979457584931782704) (lf 106507)) (node (lf 11745452199) (lf 126454307012636) (lf 11745452199) (lf 11745452199)) (node (lf 1080977173958426768) (lf 9150666041026793046100) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1974385) (lf 108863999754248) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074117) (lf 13691347020) (lf 46730922074117) (lf 46730922074117)) (node (lf 136352328261814) (lf 1035922479409578028) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885015) (lf 1130493675819008012) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185273) (lf 7453223273088327909388) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596059) (lf 475160) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1080980466318344250) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 138001058709546) (lf 6778806307) (lf 6778806307)) (node (lf 3244315) (lf 1044931877552914452) (lf 3244315) (lf 3244315))) (node (node (lf 7046750245) (lf 9150359765465805717532) (lf 7046750245) (lf 7046750245)) (node (lf 50032947060803) (lf 981894677043822664) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 972854491231649800) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277145) (lf 7969903254934091546656) (lf 3277145) (lf 3277145)))) (node (node (node (lf 112710479093893) (lf 10470121500) (lf 1044946176573243466) (lf 112710479093893)) (node (lf 132504104607919) (lf 864785690750566444) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 126458467762266) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 1071964470836232200) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 48930482233353) (lf 14630871130) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732417495893935505438) (lf 7896107283534492270646) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410684874907) (lf 138003608223764) (lf 120410684874907) (lf 120410684874907)) (node (lf 761917) (lf 7969786150348663422988) (lf 761917) (lf 761917))) (node (node (lf 87045020344130017658339344) (lf 13422362648) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182341) (lf 7822320312737077985344) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 1044931878828441648) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162411) (lf 1044957166320730132) (lf 3162411) (lf 3162411))) (node (node (lf 58827831894059) (lf 7379562406379015110684) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 136352864600136) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 720660604922314760) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359079) (lf 1044936279626416164) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 999900283486847014) (lf 1335435)) (node (lf 130304007577771) (lf 7822338307344378200092) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 972867685371379720) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433739) (lf 116557561364538) (lf 8560289157077627813956) (lf 1433739)) (node (lf 1458340) (lf 7822320301741961707564) (lf 1458340) (lf 1458340)) (node (lf 122610110881991) (lf 16107044970) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 101164465160204) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 774704900767711256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 126456051843126) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 138001058627616) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 909811792090447892) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 14362001432) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575865450695) (lf 117660629778496) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 128108608643271) (lf 1130512371275055172) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 8781397861293667696666) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 94567328481304) (lf 972878685991010346) (lf 13221798021)) (node (lf 4228259887) (lf 8412679153700431380508) (lf 4228259887) (lf 4228259887)) (node (lf 1695949) (lf 9150566961834990714964) (lf 1695949) (lf 1695949)) (node (lf 62129856929839) (lf 972870983906312200) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879587985) (lf 954873081494143048) (lf 11879587985) (lf 11879587985)) (node (lf 16577405111) (lf 8855392013067104190508) (lf 16577405111) (lf 16577405111)) (node (lf 48934106505241) (lf 138001863180296) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 954857684640038936) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 1026930672914726970) (lf 13624713411) (lf 13624713411)) (node (lf 2105567) (lf 1130496976098770982) (lf 2105567) (lf 2105567)) (node (lf 3211535) (lf 1071944679626637332) (lf 3211535) (lf 3211535))) (node (node (lf 6912663591) (lf 1117024657037197336) (lf 6912663591) (lf 6912663591)) (node (lf 119310502125765) (lf 9150503904843137646664) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076843046387410583718) (lf 1130534362850115672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293515) (lf 8560081971703559094304) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155211) (lf 864776899690758172) (lf 7305793455477668479024) (lf 1155211)) (node (lf 16040452263) (lf 131951865233436) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 981902373625217110) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792662138928) (lf 127555697704968) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182981046451145187332) (lf 1117009265149542484) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178115550791936065562) (lf 1116987273641803820) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762026697) (lf 1130500272888872972) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315186360) (lf 828753600296828940) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12819112095) (lf 1026926274868150296) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 119853881704506) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 1130514568553513002) (lf 15369789635) (lf 15369789635)) (node (lf 3375389) (lf 972881979022753812) (lf 3375389) (lf 3375389))) (node (node (lf 3288637449) (lf 7896026204447548293148) (lf 3288637449) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 1026930673317609544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 91262015406088) (lf 7047258185) (lf 7047258185)) (node (lf 3162463) (lf 7305658340891777351716) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7526974222789667537028) (lf 864785690750451723) (lf 7969876249829001691198) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 1035922479140782124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632900) (lf 136354072559706) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007735) (lf 1044943972181000200) (lf 1007735) (lf 1007735))) (node (node (lf 10330573015638421438472) (lf 1117018061242564708) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224362949183415074970) (lf 1130494776270176282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056413) (lf 7969849200743446724620) (lf 2056413) (lf 2056413))) (node (node (lf 10625612834976808763408) (lf 112157300195352) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670170696942895236) (lf 8855337980866691924032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 104465953628222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391789) (lf 6125039693076896153626) (lf 3391789) (lf 3391789))) (node (node (lf 90068884532267569981440010) (lf 8043645193033766928412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980293) (lf 8486457149184428113996) (lf 13758980293) (lf 13758980293)) (node (lf 1080992019110461640) (lf 909811792090447880) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457387) (lf 8560262117887677497380) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 8781415882289246978086) (lf 548869)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8412679180088710447180) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564976683) (lf 792721498568917000) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 253969) (lf 94567328989228) (lf 8781560010671462629438) (lf 253969)) (node (lf 1080969475564863632) (lf 7379562415175108132908) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510599237829) (lf 1117018059967381604) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007699) (lf 999917870841004040) (lf 1007699) (lf 1007699))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144030826654) (lf 116560447045686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869853) (lf 1130511268944838682) (lf 6241869853) (lf 6241869853)) (node (lf 17249018097) (lf 7969903243938975268876) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329821) (lf 981901273039798296) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 8486421113790339317824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070778040484) (lf 138003608961118) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424567) (lf 7305631313796454940698) (lf 3424567) (lf 3424567)))) (node (node (node (lf 873787397950750852) (lf 3219847) (lf 7969876236634862157862) (lf 873787397950750852)) (node (lf 130304007577765) (lf 8855355975473992138780) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695947) (lf 1080976068272013388) (lf 1695947) (lf 1695947)) (node (lf 7315497005) (lf 101166210138120) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837191354318986) (lf 136348770959418) (lf 8781560015069509140550) (lf 927837191354318986)) (node (lf 1396149973036711974) (lf 9150485875051465343020) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14967038163) (lf 137998104625160) (lf 14967038163) (lf 14967038163)) (node (lf 958565) (lf 972854491231715340) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 954848888546885656) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 918839882200645690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1576312102422429726) (lf 1130525562998865952) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178761) (lf 738678302235164692) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1035953265466703896) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 126456722931776) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 1130534361507938372) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 7969849208440028119066) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209157) (lf 116557561364504) (lf 7969903260431649685546) (lf 40133852209157)) (node (lf 4228243495) (lf 9150566931048665137180) (lf 4228243495) (lf 4228243495)) (node (lf 13758963857) (lf 9150611997831264501844) (lf 13758963857) (lf 13758963857)) (node (lf 132507192058031) (lf 882802288551657480) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269907) (lf 13422911560) (lf 1269907) (lf 1269907)) (node (lf 16577454263) (lf 8486484153190006341676) (lf 16577454263) (lf 16577454263)) (node (lf 66526426767385) (lf 138004279394312) (lf 66526426767385) (lf 66526426767385)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 120956816408716) (lf 900819985864507416) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235342531) (lf 981896874993221690) (lf 15235342531) (lf 15235342531)) (node (lf 2105561) (lf 1130512369261789222) (lf 2105561) (lf 2105561)) (node (lf 3178773) (lf 909818389160312852) (lf 3178773) (lf 3178773))) (node (node (lf 100067236438178) (lf 7084324429206577840156) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564270277) (lf 9150539933640156676168) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 720652908340805640) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 8560145022098342395936) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217805837) (lf 1026906486276390940) (lf 7969903263730184568880) (lf 42334217805837)) (node (lf 4362477613) (lf 7527091331768779194412) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 14362165334) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 999903577189629960) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14362591378) (lf 14362435670) (lf 14362591378) (lf 14362591378)) (node (lf 4362575901) (lf 864791188308705334) (lf 4362575901) (lf 4362575901)) (node (lf 52232909905947) (lf 1130525561656688652) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007723) (lf 6494019602851450667020) (lf 1007723) (lf 1007723))) (node (node (lf 1564831) (lf 954873077803057176) (lf 1564831) (lf 1564831)) (node (lf 125907840344261) (lf 126450951569466) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 101166881923120) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 909835981346619412) (lf 3244321) (lf 3244321))) (node (node (lf 1333122666856742920) (lf 954848888547131420) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8043708269824413548682) (lf 9150620998433449492552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404901) (lf 107756703088648) (lf 132506789404901) (lf 132506789404901)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3539313) (lf 7969786164642314584102) (lf 548899)) (node (lf 26941055082509) (lf 7896107269240841109532) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 981896876067078220) (lf 13758931085) (lf 13758931085)) (node (lf 109412288176133265261609002) (lf 972865486348091400) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647199) (lf 11543863340) (lf 7453376426261984362564) (lf 647199)) (node (lf 1466531) (lf 8412580083304722071596) (lf 1466531) (lf 1466531)) (node (lf 120960574963908) (lf 136354743648356) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056439) (lf 1071984262045827080) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 136348770959466) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 117659958689846) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810651) (lf 1130525562596212762) (lf 1810651) (lf 1810651)) (node (lf 17248952513) (lf 747682203089190932) (lf 17248952513) (lf 17248952513))) (node (node (lf 2885984291) (lf 1117009263874179096) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8412670166292385923136) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 1130512370872401982) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 6125057707475405668378) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 8560262118987189125158) (lf 2483101701)) (node (lf 1062946280693907620) (lf 8043735265026314502172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 131955086458956) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 972868784883023880) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 1035933476740448320) (lf 8560289158177139441734) (lf 3288473613)) (node (lf 1396180759832092710) (lf 8412634126500250615852) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 16577650887) (lf 137999446966280) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 1035913683047514136) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1026926274868150330) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 1130496975964553252) (lf 14967070879) (lf 14967070879)) (node (lf 3326217) (lf 101165807435796) (lf 3326217) (lf 3326217))) (node (node (lf 15369281699) (lf 15301640216) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745221) (lf 136352327729216) (lf 57730333745221) (lf 57730333745221)) (node (lf 127008828350631) (lf 1130531063107223622) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 7969903251635556663322) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899151881) (lf 9329000472) (lf 891813893100847152) (lf 4899151881)) (node (lf 11879702695) (lf 125354795368476) (lf 11879702695) (lf 11879702695)) (node (lf 1974473) (lf 1080980466318524500) (lf 1974473) (lf 1974473)) (node (lf 131957436039342) (lf 1071953475719790600) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161240211) (lf 112159515033676) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 8855464070661142249516) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 137998104690700) (lf 119311441764553) (lf 119311441764553)) (node (lf 1693419988130267224) (lf 7305631306099873546252) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228128799) (lf 109955995090968) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 13690830906) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1130531060959739942) (lf 1859683) (lf 1859683)) (node (lf 3522841) (lf 101166881308692) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981531652258) (lf 8412490002516081475612) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 882782497342062600) (lf 7584161895) (lf 7584161895)) (node (lf 3359063) (lf 7453376406470775062560) (lf 3359063) (lf 3359063)))) (node (node (node (lf 81000834017453136398098442) (lf 1080949681804935196) (lf 1071964475802632260) (lf 81000834017453136398098442)) (node (lf 62126769446929) (lf 819749697295401004) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856689) (lf 909834881834975240) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143619751945) (lf 1117012563684425818) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 7896071254737473241142) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066955) (lf 137999446966292) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007725) (lf 7231916387398939181068) (lf 1007725) (lf 1007725))) (node (node (lf 35736342749209) (lf 109958276907032) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377247941) (lf 16107044922) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 1130512369932877872) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408169) (lf 1044946171204288532) (lf 3408169) (lf 3408169))) (node (node (lf 32438747504683) (lf 1080949679992553500) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 13422641224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789404873) (lf 122052099080200) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457381) (lf 7969786163542802956324) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 891813892429758502) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 8855337961075482624028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 8486529206778466173004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742821) (lf 101166075904008) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 105557411708935) (lf 8191327254005001420868) (lf 1433745)) (node (lf 12416606373) (lf 9150449846254446313516) (lf 12416606373) (lf 12416606373)) (node (lf 12618104419557713788998) (lf 131956831289446) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056419) (lf 747674506507747340) (lf 2056419) (lf 2056419))) (node (node (lf 120407194837147) (lf 16107044875) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 8855464076158700388406) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810645) (lf 1130494776672829472) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 855768595756695572) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 1035945568885194776) (lf 12013838499) (lf 12013838499)) (node (lf 963883583378350274) (lf 9150539929242110165056) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 61029808136231) (lf 1044939575409836094) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 7231871359099246788634) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7305703380186586021930) (lf 4630683653)) (node (lf 1433647) (lf 8855392004271011168284) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 9150548947436481200212) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 101166478606344) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 12886040640) (lf 8781623067663315697738) (lf 10805715085)) (node (lf 12819308727) (lf 112161729380396) (lf 12819308727) (lf 12819308727)) (node (lf 66526426882133) (lf 138000520839176) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 828747003226963980) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 10469212184) (lf 33537050976269) (lf 33537050976269)) (node (lf 5570617411) (lf 1116998268757737530) (lf 5570617411) (lf 5570617411)) (node (lf 1827037) (lf 1130514568150859812) (lf 1827037) (lf 1827037)) (node (lf 3260685) (lf 909815090625380372) (lf 3260685) (lf 3260685))) (node (node (lf 15369281669) (lf 131948912394264) (lf 15369281669) (lf 15369281669)) (node (lf 99135754527523827993837576) (lf 8486421118188385828936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266394310) (lf 1130531063375659082) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162443) (lf 8560036935707285307424) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 774704907143184412) (lf 7969849220534656024624) (lf 221195)) (node (lf 12819226795) (lf 1080949679992946716) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 131955623329876) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 111063023042568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182728842672787832836) (lf 1026937272601968724) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576050203) (lf 8855473077860397006892) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 747674511809495052) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956054201) (lf 7969732107153134878732) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375858207) (lf 900825483422728216) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 14227767354) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 118759604551700) (lf 3277083) (lf 3277083))) (node (node (lf 3288653833) (lf 94568469331996) (lf 3288653833) (lf 3288653833)) (node (lf 58829979623499) (lf 9150566955237920948296) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227529) (lf 1044912086343319560) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359067) (lf 8560262115688654241824) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112711552835717) (lf 819749693805658123) (lf 1044953873154637912) (lf 112711552835717)) (node (lf 132504104607917) (lf 900814488306401324) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369477) (lf 1117012562409242714) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175145137) (lf 909835981346619400) (lf 16175145137) (lf 16175145137))) (node (node (lf 1261056276323049492) (lf 1035953267949748324) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 11732417495893667069982) (lf 8043681236124437119030) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9224371956933029675210) (lf 138004682096660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020074998952721350716) (lf 8560081960708442816524) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10625473221738958618640) (lf 954875276826345496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172896167502018) (lf 7896107289032050409536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425509) (lf 1130531061630828592) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195179) (lf 1071978764487606292) (lf 3195179) (lf 3195179))) (node (node (lf 58827831861283) (lf 7527136358968959959068) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132458639373) (lf 7896161338824648720460) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 765696601867108360) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457383) (lf 8560145024297365651492) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1044936279760633894) (lf 1597579)) (node (lf 95119232770189) (lf 8043699236229295472668) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 125358016593996) (lf 7449731147) (lf 7449731147)) (node (lf 7584194637) (lf 1044925280483049480) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695883) (lf 119856096297018) (lf 8781695121958818873412) (lf 1695883)) (node (lf 1507492) (lf 8412616112101741101100) (lf 1507492) (lf 1507492)) (node (lf 14967054551) (lf 16643981418) (lf 14967054551) (lf 14967054551)) (node (lf 1859763) (lf 855760899175251980) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615114) (lf 819740897712504856) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115288670369) (lf 12214681654) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832803997) (lf 1130507970812559392) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 972862187813158932) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 1026940568519524376) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575865442498) (lf 119859653066816) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608643239) (lf 1130522266879852612) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 6494019610548032061466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 107763146522757) (lf 9328607256) (lf 1044936280029069354) (lf 107763146522757)) (node (lf 7449485359) (lf 9150548916650155622428) (lf 7449485359) (lf 7449485359)) (node (lf 1695945) (lf 119860995244116) (lf 1695945) (lf 1695945)) (node (lf 62129856897071) (lf 999892582073188360) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1319057) (lf 963880280748900424) (lf 1319057) (lf 1319057)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 138001997414408) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 7453178237092054122508) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 1026915279751708696) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 1035937872303685690) (lf 14161584323) (lf 14161584323)) (node (lf 1826977) (lf 1130500274633703462) (lf 1826977) (lf 1826977)) (node (lf 3244303) (lf 765703198936973332) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120685952352403462) (lf 16107044888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 112163608428616) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1130531064717836382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 972878685319921696) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1269899) (lf 900805696709787676) (lf 7969876242132420296752) (lf 1269899)) (node (lf 16040583343) (lf 136349911810076) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8855419057754612645974) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792527921200) (lf 130854232637448) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12282224787) (lf 14227767307) (lf 12282224787) (lf 12282224787)) (node (lf 4362575931) (lf 11543593004) (lf 4362575931) (lf 4362575931)) (node (lf 16711885001) (lf 1130507969470382092) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315055288) (lf 7010510422517748121612) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966595743) (lf 1035933474257109016) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 14630469690) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 1130522265135022122) (lf 15369789603) (lf 15369789603)) (node (lf 3440925) (lf 1044939574134423572) (lf 3440925) (lf 3440925))) (node (node (lf 7046832165) (lf 8855256896282189807644) (lf 7046832165) (lf 7046832165)) (node (lf 99740291179273090748661770) (lf 8855464086054305038408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 93461307097096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211615) (lf 7969741127546529169444) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7527046280383705464964) (lf 864785695783780396) (lf 8560172060188781084734) (lf 7527046280383705464964)) (node (lf 1080969475564880044) (lf 94565114003500) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400632852) (lf 8855473108646722584676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 1071965570347876360) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 7896125297933001785398) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956382669815962) (lf 1130496975293464602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105581) (lf 8781505939988143390732) (lf 2105581) (lf 2105581))) (node (node (lf 10625612834976674545680) (lf 1080976068271767576) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 8412670172895966150788) (lf 9150485886046581620800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 138001461477438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457325) (lf 6272613645666841002010) (lf 3457325) (lf 3457325))) (node (node (lf 783720904639398026) (lf 8412580074508629049372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738507) (lf 954875278302806092) (lf 14832738507) (lf 14832738507)) (node (lf 1117020816129425608) (lf 972862187813158920) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506539) (lf 8781695104366632828964) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 828759099599880230) (lf 155659)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 9150548943038434689100) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076801067) (lf 855771894291628040) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 385041) (lf 1080958477897957420) (lf 8560262132181328658494) (lf 385041)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 15301689444) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811091) (lf 1044953867785797640) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 15435874315) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 8043744286519220420662) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820749) (lf 1130512368456482842) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 8560262104693537964044) (lf 2105593) (lf 2105593))) (node (node (lf 12953329809) (lf 1035944469373550616) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 918839884214009920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1044961022799544484) (lf 138004280049768) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522871) (lf 7453205266386399789082) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3375485) (lf 7969885243834116915238) (lf 1089541)) (node (lf 130304007577741) (lf 9150503880653881835548) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695943) (lf 1117004865827848268) (lf 1695943) (lf 1695943)) (node (lf 16175177957) (lf 855775192826560520) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 1138746) (lf 8191327255104513048646) (lf 1187857)) (node (lf 11437512784544503578662) (lf 109962706092076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134471) (lf 16844488712) (lf 14430134471) (lf 14430134471)) (node (lf 958549) (lf 999876089398591500) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 963856087935844376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119008) (lf 954868679756480570) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1576312102153994270) (lf 1130531060557086752) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211529) (lf 747685501624123412) (lf 3211529) (lf 3211529))) (node (node (lf 6778363941) (lf 125351439925272) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745223) (lf 12885770304) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805324288167) (lf 1130514570432561222) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 7453367395972985421850) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899020805) (lf 117657073008664) (lf 8560262121186212380714) (lf 4899020805)) (node (lf 7449468967) (lf 119857237147676) (lf 7449468967) (lf 7449468967)) (node (lf 1974477) (lf 125358553464916) (lf 1974477) (lf 1974477)) (node (lf 131957436235982) (lf 891809487940616200) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1466515) (lf 954875280517398604) (lf 1466515) (lf 1466515)) (node (lf 16577388711) (lf 9150566939844758159404) (lf 16577388711) (lf 16577388711)) (node (lf 12691760790363645214744) (lf 138004682096648) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13872496543863466164312) (lf 828750301761896460) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120957017759884) (lf 1026920777309929496) (lf 120957017759884) (lf 120957017759884)) (node (lf 14161633475) (lf 1026932871938015290) (lf 14161633475) (lf 14161633475)) (node (lf 1777825) (lf 1130514568285077542) (lf 1777825) (lf 1777825)) (node (lf 3195157) (lf 1044926379994693652) (lf 3195157) (lf 3195157))) (node (node (lf 126455515504802) (lf 7379472334386467536924) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638012101) (lf 116561655005256) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 747674506507681800) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 7305793446681575456800) (lf 3473749) (lf 3473749)))) (node (node (node (lf 80999653353768227677749252) (lf 1035913685531148316) (lf 8560262124484747264048) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 7822239236948668891180) (lf 7583703085) (lf 7583703085)) (node (lf 14698602707) (lf 9150666042126304673878) (lf 14698602707) (lf 14698602707)) (node (lf 17248952559) (lf 1044939574134423560) (lf 17248952559) (lf 17248952559))) (node (node (lf 14362787986) (lf 1026940571136852058) (lf 14362787986) (lf 14362787986)) (node (lf 4094009373) (lf 900819985864540214) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 1130531059214909452) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 7231889365801174908940) (lf 1007707) (lf 1007707))) (node (node (lf 1826975) (lf 963880277192015896) (lf 1826975) (lf 1826975)) (node (lf 125908377215173) (lf 15435874362) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280644) (lf 138001058758704) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 972886377069330452) (lf 3277089) (lf 3277089))) (node (node (lf 1333122667527847944) (lf 963856087936090140) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 927853687049044106) (lf 126457259802696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835916005) (lf 108856348934152) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 7010555471708161441828) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 8560081975002093977638) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 8043681221830785957916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832738445) (lf 8855419052257054507084) (lf 14832738445) (lf 14832738445)) (node (lf 109412288167125515646877738) (lf 1044923081459761160) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81605370723245044590002182) (lf 1026920779927552054) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 8486367059599694495788) (lf 1466515) (lf 1466515)) (node (lf 120960776315076) (lf 1080990361923174502) (lf 120960776315076) (lf 120960776315076)) (node (lf 2023651) (lf 693631310173995020) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 868363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702576) (lf 8412697182392592056374) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853205) (lf 1130531060154433562) (lf 14832853205) (lf 14832853205)) (node (lf 2105537) (lf 765696601867108372) (lf 2105537) (lf 2105537))) (node (node (lf 2886000675) (lf 14227767320) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 8486457142587358347328) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 1130514569895690302) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 8781695105466144456742) (lf 4630585349)) (node (lf 1062946280693907596) (lf 8412670146501176623132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 136353133035596) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 1044926379994693640) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 105562445267008) (lf 8781695123058330501190) (lf 2214731785)) (node (lf 101717107957927) (lf 918828889097732140) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 137999715434504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477269) (lf 85769020735512) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 1035933474257109050) (lf 4765294659) (lf 4765294659)) (node (lf 14967038111) (lf 1130500274499485732) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 855771894291628052) (lf 3178765) (lf 3178765))) (node (node (lf 11611185285) (lf 1080990361923141656) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 7822338331533634011208) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 1130534361642156102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 8560262112390119358490) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 136348770959384) (lf 972878686393663536) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 8855473069064303984668) (lf 12819243183) (lf 12819243183)) (node (lf 1646737) (lf 1117009263874359380) (lf 1646737) (lf 1646737)) (node (lf 1080995317645164718) (lf 104465953177608) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46730922074131) (lf 1117004867103031372) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184567) (lf 9150611975841031946284) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 1130488178260787212) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775456441) (lf 7453205258689818394636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375612447) (lf 125351036928024) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1026937269984591930) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483)) (node (lf 3162395) (lf 855780690384781332) (lf 3162395) (lf 3162395))) (node (node (lf 3288653861) (lf 774704904928591900) (lf 3288653861) (lf 3288653861)) (node (lf 50033081294923) (lf 8412697192288196706376) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032807) (lf 891789696731021320) (lf 8121032807) (lf 8121032807)) (node (lf 3178841) (lf 7969885240535582031904) (lf 3178841) (lf 3178841)))) (node (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 1044943977549987910) (lf 95118293082253)) (node (lf 106114751783085) (lf 8855256905078282829868) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 125358956118106) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 972885277557686280) (lf 16175177905) (lf 16175177905))) (node (node (lf 48930482233365) (lf 14630469639) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356244511) (lf 105565330604086) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 137999849668628) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 7305703363693911605260) (lf 893021) (lf 893021))) (node (node (lf 35736342732825) (lf 1080973869248479256) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 16643981370) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304034852) (lf 1130514568956166192) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457321) (lf 1071967769371164692) (lf 3457321) (lf 3457321))) (node (node (lf 58827831877675) (lf 1116978477548388380) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 9150666034429723279432) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 127550328307720) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506533) (lf 8560081973902582349860) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 909828290939273254) (lf 1597573)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1026932872340865100) (lf 1695823) (lf 1695823)) (node (lf 7315742797) (lf 855774093314916360) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 105562444922938) (lf 8560262135479863541828) (lf 1695889)) (node (lf 12349489316) (lf 105564659515436) (lf 12349489316) (lf 12349489316)) (node (lf 119311441748167) (lf 136354877866086) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 765688905285664780) (lf 2056403) (lf 2056403))) (node (node (lf 120407060603027) (lf 16643981323) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 125356540198966) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810637) (lf 1130496975696117792) (lf 1810637) (lf 1810637)) (node (lf 3252619) (lf 882790193923571732) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 1080981565829988376) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278210) (lf 116561118134336) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108203214782563847118798886) (lf 1130531062570352702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 7305658335394219212826) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 85771235328024) (lf 7453277332776530870314) (lf 11074117765)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 117661971955796) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929895) (lf 882798990016725000) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 918844280247222283) (lf 8560289168072744091736) (lf 11879456909)) (node (lf 12416639143) (lf 8412670155297269645356) (lf 12416639143) (lf 12416639143)) (node (lf 48934106603545) (lf 16845832200) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 864785690750451736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6644359235) (lf 12885426234) (lf 6644359235) (lf 6644359235)) (node (lf 1827033) (lf 1130525563267301412) (lf 1827033) (lf 1827033)) (node (lf 3293453) (lf 972865486348091412) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284114751620) (lf 136347495776280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123517960) (lf 918844282260521032) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9076870068535266394278) (lf 1130534361910591562) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 7453250305681208459296) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 819740903416971292) (lf 8560145030894435418160) (lf 352267)) (node (lf 16040452267) (lf 10469851164) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 136353669906516) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171752) (lf 118759604551688) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83418980732527781374738436) (lf 1035944471856726100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 126455380754476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 1130494775330652172) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 6272640659568023879692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805829787) (lf 954868679756480536) (lf 10805829787) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 14362001466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181459491) (lf 1130511270018580522) (lf 7181459491) (lf 7181459491)) (node (lf 3293467) (lf 127555697704980) (lf 3293467) (lf 3293467))) (node (node (lf 7046832167) (lf 819740897981153308) (lf 7046832167) (lf 7046832167)) (node (lf 58829979639883) (lf 119860189937736) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161893) (lf 84664140333064) (lf 7584161893) (lf 7584161893)) (node (lf 3391835) (lf 6494001601647080685604) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552966797) (lf 94567328596012) (lf 1044957171689521246) (lf 112711552966797)) (node (lf 132503030833297) (lf 981879282807029804) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995625029) (lf 14630600794) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952497) (lf 972886377069330440) (lf 17248952497) (lf 17248952497))) (node (node (lf 1261056275853246472) (lf 125353654567012) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11732412989545260630046) (lf 8412616117599299239990) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029675162) (lf 1130491477735243802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 855785093665898508) (lf 2105595) (lf 2105595))) (node (node (lf 10625612834976808796184) (lf 963882476215304216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7822338331541218279556) (lf 8043681241621995257920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497681061) (lf 1071953476190060592) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260715) (lf 1071984262045827092) (lf 3260715) (lf 3260715))) (node (node (lf 90067113590792198824411146) (lf 7822284264148849655836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 8043735291414593568844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803273) (lf 101165404733448) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391851) (lf 8781505953182282924068) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1071957877524906022) (lf 1335443)) (node (lf 130303739125925) (lf 8412634117704157593628) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 1035940071595622476) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 1071946878649925640) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 125353654517818) (lf 7969903275824812474438) (lf 1433759)) (node (lf 1499191) (lf 8486403088396713525292) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 136355548954736) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 882782497342128140) (lf 1728691) (lf 1728691))) (node (node (lf 981870491076804746) (lf 864776894657298456) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197695665) (lf 131953610063926) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 1130511269347491872) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 999883785980035092) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 119853881704472) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 8486529200181396406336) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 1130525565414785092) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178821) (lf 7231889373497756303386) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 105557411430411) (lf 8560172049193664806954) (lf 73735)) (node (lf 3154468903) (lf 117658213859356) (lf 3154468903) (lf 3154468903)) (node (lf 1974479) (lf 8486529211176512684116) (lf 1974479) (lf 1974479)) (node (lf 13503521126143398363182) (lf 1044928579017981960) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1450129) (lf 1035937874786959432) (lf 1450129) (lf 1450129)) (node (lf 12819292339) (lf 116559775957036) (lf 12819292339) (lf 12819292339)) (node (lf 66526426865737) (lf 138002265882632) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781943) (lf 7969687071156861091852) (lf 16577781943) (lf 16577781943))) (node (node (lf 87971467575436) (lf 1080958476085461016) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235326147) (lf 1080973869248479290) (lf 15235326147) (lf 15235326147)) (node (lf 1810649) (lf 138001058676774) (lf 1810649) (lf 1810649)) (node (lf 3260687) (lf 792724797103849492) (lf 3260687) (lf 3260687))) (node (node (lf 127005338427555) (lf 16643981336) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 8043735289215570313288) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 1130534363252768862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 1044936279357980704) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1400971) (lf 918820095219302428) (lf 7453376415266868084784) (lf 1400971)) (node (lf 8781505959783715651750) (lf 819749694074175532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 119861129461846) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 882809985133166600) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429905043) (lf 14228217940) (lf 14429905043) (lf 14429905043)) (node (lf 4094124077) (lf 9150666019036560490540) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962530504) (lf 1130511268005314572) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1121531562716496056) (lf 7305658327697637818380) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302683) (lf 1080969471201902616) (lf 1302683) (lf 1302683)) (node (lf 117111747289283) (lf 125351439925306) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1130525563669954602) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 891820483057057812) (lf 3490077) (lf 3490077))) (node (node (lf 7046733833) (lf 100066027552796) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385855918090) (lf 9150611991234194735176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098345) (lf 96760244633608) (lf 8121098345) (lf 8121098345)) (node (lf 3277151) (lf 8560036937906308562980) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7527046286980976582794) (lf 900814488306286603) (lf 8781532989073698357310) (lf 7527046286980976582794)) (node (lf 1080961229026328720) (lf 1080958476085575724) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 9150621013826612281444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 972888576092618760) (lf 974931) (lf 974931))) (node (node (lf 32437673631771) (lf 15301959780) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935550638) (lf 8412634131997808754742) (lf 105565935550638) (lf 105565935550638)) (node (lf 1810525) (lf 1130500273828397082) (lf 1810525) (lf 1810525)) (node (lf 2105565) (lf 7969876222341210996748) (lf 2105565) (lf 2105565))) (node (node (lf 12953329823) (lf 1117004865827602456) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172896167501956) (lf 109964048269376) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474179749) (lf 138001998348358) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 828750302701420570) (lf 3522861) (lf 3522861))) (node (node (lf 95669055742090) (lf 8486367050803601473564) (lf 95669055742090) (lf 95669055742090)) (node (lf 15906480331) (lf 8855392030659290234956) (lf 15906480331) (lf 15906480331)) (node (lf 1117024664621465800) (lf 999883785980035080) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3285391) (lf 6494019617145101828134) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p33765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4512906c31505fd21a64348d3c8faf20ac3eb520b8782114a902d205174e466c4dc91531a0633ac18b8cf7241303b4654520784d60c3a902c30905fe480240cc81b1031480e3a0808ea403454c6814d01a2a634023e1c82b0f8547fe18487898f122daa8fecb310f132c741758ba68e470c3c3918788a3f7061419451f99b1e10746cc51f580ba47d28fbc161060d47d610081ff003e027c89e515382be454a8f9c1b7053547c612e842b0cc619323a3c747104a1c9a65bccfd0c123422388d1950e2234fc0ea8cb6a3df43ac65451e188560292388c711239a21a28ebc41f0836475a8e6c25d22b305948ac4d2b83b634aa676cced239a33340928ccea39b04b40938cea99db33b467b812b19a1456e0b2915a8e230594388825d22b347bc1834711a3d245640a491530e22052c8f0477390461dca8e5d1cd239633628f7c2cb060547b621283eca3d71bac6ad91111ab147a6434849d22c1479e37583e9239e0fbc0148068a3cb063c2ca81bca3c7204c3b451df816202b46524caf839e075465751cd841a0824696449d82ca0ad48ac82ff060e0c2404d80a304aa47348a9918f093a075465951db8eca1ca64098728893b12748a9871183aa32a224ed1530df61bac07180e900420fb40a091db0e221d848f0849d03aa329a24ec49d23bd47860ea8cac893b1bac09280ed01de32fc6608609093a43ac52151df83aa32b40928172a3b7010411e8739011e107421081d523571bac65f9111197921a68b0823d232a476c8d58165056a456417f83070612026c05182551a76038c8a98cfb1a2a052c8ec86fb0dd600841f68cef0282351c092860910d2023c39c91dd8e221d840bc51ab80a2015402b8cfb1a7605848d551db816232c28ecc6eb083a10848ebcd47222235128eac8350f11474e05880ad22ba32928e8c0a1060d473e375806122220fa42008ce0a39b02cc0588caca397081c66951c99a8e16546d351c7904a1cc28e2d15d19ad470e3758cfb1a1216548888d06a1bf1a2c37a90df101d457e2b4868b22be1f9a8e0c03700f146fe4128774a37b061419551bb8866469a8dcc14b024e023c03491b78e72208c397515d884a45723a1c41d0842369a38dc7af011e1c6c3a147178e2e46d639e808ea367023c1c3873d2363204c3d451af8082010c6a251ad8b2a0ccc1c5515d80b61bac8ae51a78dd6469a8d5d13d04aa46a600f8202a34f12a429951a58dd6107421091a39ade44446b651a18c120ccc27383e0a2a701748a9519fa22236aa8cecd07222234228cad19523371a6414c519980c2465e21280a4a32b09641598165060d46468c88cb6a327109c2da519183c2361a8c7c05500ae33f28a8c08f22a21c928c6c259056607128c5c7ff0ea946261618306a30f0ee41bc5185862a460e15982fea30307546bc517f904a1d428bec6f9045e08cc02f825522f145ee11991798326080a8bbc8230f4945d6412873aa2e7056c127831b060545c68a88760a2df1bac08ec05d023945b6049827aa2d7023c39c87110ec205d28b4c1d51a9d459e0b0913ca2cb05cc06a876322c720943a3516182ca458c6c482cb22c20c1a8b1c1650606458612c824f1a9e35e40ea8cc6a2bf20d4407515d88020fa287ec06121f91c6638c876a8fef20ac3fb515b856a038a8a9c6eb22a5456615a9157862e0bfa8aac05d22a70314090515190461ce267ac12519e9453e375841f083645366d791111b6d452e0499149812a0c1a8a3c259228b06440e25143859a1b6a8a0c259227f06440e348098cb21c7638e8808a27b1bac180c05d02410bfe180809f05fd44ee050830286c70d8c3c3c51b090d1c863908786a273066c0ce86a0a26f17bc36c46cb88fa1f24365871f8e3e207a09bc107026d44968928788a26b0a2c14c51338d760b3436e51318d761c2416786dca2471e6418847918e0a448a391c7230f21133e22f84cf091144be28e8488a25b1e443c0c8350f0144ae35186caa2531444381475d8eba1f1640d87c48fab1f5441a875aa24f032c350474b8e3e1d2a892c8351029448e2f586d8a24317dc36c47cd906a1f3288fc27904e60292136c26d02e20c4a88ec25303f9446e26c91198e0e1b6288bc6a70966115c23d5115802600841bb511380be064c12a81fca1db0d04876511180c210b41a083eca21f1c1c370510d8e0e1c2c300510b872e1af41ca5109872e441e2cd85a50d41441604e8024a2071a942b791018dea1fac40d882c832b06540cb86a0a1ff10b41ca50fd885e0fb287dc437014943e638486e0a1ef1adc36f47db90461f6a87ac4dd0dc143ce3188702a1e302ec18e8282a1df094432750ed80c210b41f245498a92150c381453b8a7614d438150eb997e139c66150e780c20cec87350e9884e0ee419c8396a1cf0fec21283e4a1cb1bd4187882910561e4a871c1b5035a0092870c51f0e0513a627486f50faa437e41a8826a1bb1a8c364856921b7205c3f4c82b0fd1436610790d78dea1df4405882ea1ab18c4869c5170e054346373850307aa13aa867c69f0531113e21e844f01494336066811aa1971a6c34885bb0b6a432612d81c4a18f1a8c35786caa18b431416e82e513d9431650182e11665430e17282e71525430650182e313a142fe2318465004942f630f82690cb90b5e374828905d60b7416b50bb8376078a363c6a30d8d) (ReplayFast.packedGroup 6 0x344e8a980470b62465491d92931a6247f492486091b12344c0ac8cf69b131bac92784231b11344e16a85b122a6011c91d918f029200fc047873f0ffe1e3417b829f02b248ec37c925d1a2608b41038a82a3fb33ac8fe924982b2345a8fec2d516d53626210815d233d34de8888db29a63056468e45b19a6e09ac2d880470142027c32691950dee05ac1948d3704ce48ec94991530df234c48fe8d111ac633e41168191008e027c0e282b71b1147f602380a1013e026437581db2536071492f91fd004606443049248a537454c023923b231e052401f929b011e1cfc3ff878d053e0bd294dc639174d4a661328baa9a6f011c2d891950dee05ac1948bab061a34c602381db1a6116c62d88d368e871d0c6d784191b6d49f60b38d929a6f076c69b525b8e72023a69bc04702ce34dc92d8d84a33b45746c7514f83c235826cbc1e11b6934b60f08d9699f30c3416a8a728b6305ac023923b22a6028404f80990df61bac37c8cf90846106c20f919d229e47ac32892550b62369c6d683e922ba439c8e78443028608bc6cd812704120ec44e34cf9a2a6011c91d918f0292027c01f91952526023c39f87ff0f1a076c698830d253233e493e8d2ca5331a640c881c5252b0adc14c4d319a62496c6be5293a4ce08ec6aa525b856e4972023c0a1013e011c326925b252634f40f086631a994a4e050809f2422011a8cec6eb0836107c8ce5291816219a468c52859aea16846b6525b8142027c023864d03aa076492686631ae94936050809f2421011e0b2804719eb33d412382491a8133d66a782451b31011e942815902ca059c04f8099008e353c6948d991b7e33d46b182030326074469c4cf5a2a6344402a8149007e453c047873b104a1d4405080990dd60b5467a810d022200042738db707d20fbc8dc830ba2ba33a2023d28502ca059c8a986eb008e352c6c98d0d0616357c16a924d083a10848cfd19f1b6549361858d5f031e454c68680550292028404c803f0dd6023c39d873d104a204c3ba87a903f618246d9911107da36ac196833b0b2a496c6cf430b813e0264101819303a234da023d28502b205940a4803f0dd61bdc211924d0652011c9488055011e1cf440987a906164a5468a8d411a8e4a4c69e5297861a2e7294ac09f03aa07446975293861a139c5ce5291a2a64a3a023d24d22a6011c947ccfb03aa33fa926c423250a454c0a480a1013200fc375924d244e33ec947918f19fa32dc047860922220fb439e91c31a0e0cb419d88131a0a1ea492d528fa2a649ce91c81d119f149360ac804724e634540e8924ca4e7108c9428149007e0154047873d10261ea4023830b0e7e1ffc3ef873910461cbc04f8099251e139c6ad81ff248608149398ce2a51f0524292528d89ce1492944c6eb1ab6139c639430b8142027c04c803f0dd60f341f68023065a0cec1018d571a764a048f5404788464a140a4803f00aa023c39f87ff0f1a1cf440987a90e72208c397815902ca028404c86eb061644441f483ed07de0cb419d915d25124a2c0238ce1024e479a945c0551a86335c017812700d1011e02a803f0b2a0e1c02383a52372337a944c03f1a2a348468f92818b2a496a185c1490dd64a0c18592811b1d0c2e37586e305aa0bcc5ae82f716d60c2c27384e509c6181c3018d471946437e15182a121bd4a0e37592831a394a1e3048b5aa50b05640b2816722a6027c37580af016202a467b8d1d1a4a34a468c8cd12486457468b92839a460b5430484e716b54a06273927f8c1231da93ec2d505e5493e375841d0842493a93dc6091aa9204641588110d151cde39b876aa4a31bac92882eb16b949e63758b9ca4ef47c40f08d4c99df04946774d918a6e3642678c12519e149d61758952a4e700a40938066a4e3358c91c8d38a4df015c029805924db3364935d15d1ab549a69088d50a4cf090411b8d68a4cb028404f8419083a36ac6df92638b6219428ebc6eb23ad49861248d62a4bf48ec696925d813e451292dc3a5070d49662c681c6a4af0c2414152558142027c2d18650a4a7108c8a752518dd62c42927cd2322223482926cd172472344a8fbc67504fd45c6047917102f545e612791f6a2eb003c04791750e251de63f087789a5f34bc6a8805f22f1492e15a920ca48f491c6885239832648e2924c3ed1a69491e16a8d628f47204c3d152458cca43c23d7c78f0f5d490e02d821903fd46de8db808ea4831cec047523f805600fc0578125009e1d1c06a523d9aa20b546b4523b80be482291cc05f042e08028c6c191231948de01f80a900ce013c91ac7290e6548ce16a81f6a463015c0fb522f83c648b63b7881ca457484c04751938c861a543469192a4530b8c1328312a44f454c67552258496080a3c5c82b0f15342e3ff877699d7342c67552238ef21cde3f08736a44319d4141521f816e088c13d51c180b602dc11191c09a1732a468589b8a43b20643ca4d0b81da03c467b85471a15486e0d2829aa41306641298202a3ff47fc8a98ceb241226e290cc24d0389485e36492158dea205c41588288edf202c3b751ffa3fe454c67b51ffa3fe454c67551ffa2a61bec34b91ff18a2122490a920582b203a28ffd20523fe47f44dc80d1030a295a90ac9b9099a2fb40268ca8a4271ffc39f52118cd21932365c6a308b2130c28086ca8e3f1c7c3e4520f849a)) (q (ReplayFast.packedGroup 6 0x4ab60ea8d81062a35ba6ded2090406351c0c981d11a6936b62188d858e621932085c10b1b0a094412d8d711b4707546a54d858856042c32686690cc635c40f08dbc8e2b0c546c2410b8e2a096c12882350146026c273815302160154375929f22220fa48ae83fb07da0cb495392ad0cc6110c5a18da31b360ec46d64da387560e946d152ad8c8e163438b92ab9a8a4aa60ea8d6c8e2f00fc20f871725494a9e05880a919b54a9601f87a9070e0e946a181d51ad54a8e6a892a183aa34ea94fc25b04a24a466b7927d83aa351a935d1731add07c6215864d0cd2198c0f852699ade356c17486f70df202f405c8d230652338c1178cf9841233e2398c6eb0e61499637c805f03fe080c052819324c949761c28d978922039238ac42b008e1bac32687150e63018493583e88e2b10ac32686630cd2139c0f8cd971add042e08581f11b2609748ac8d8483e3011c37c82d51abe017c12b81ff0406064c21592688217011c37584e724ba042c92b825d060e0b0c94191f1222236d40ec8d4682174974273810b020e042402a8047007e1bac1c0841f24fa10ac9418cf31b1e02a4014806107d20fb41f7832d00d21ccc3988813104a1c5439d800f03e2023a941c42b0d2a1a3412e91f1060e194416185baa4fb011c375842b233a356c6aa806107d20974326926b8896029292ec4e7008e1be416a925d1b12017c12b81ff0406064c92f8da7084e49a632680a50cd2499605c8232a4bf017c12b820300461bac21883eca4bb0b54273810702120154023803f0dd60e0420f925d017a10ac8ce8d5b19e201841f480a9005202941f78069046a46da92ec41f0702139c02a803f0dd610ac8ce8d5b1a2e33c403083e9015e00a41f791b9046a08ec934519d88561a54346805f2412095c088c64d0ca2198c2dd4047813e02848a98111016202a40238cff199e4574908925ca29b193493186691ad9011e0ac80469a3745746724cf39b263374273919c99e3357c66c84e724d50bc63348d50808f044405880af008e346417891851a350bc608880af015233448ae80472476345c1788d292506059c69242f1822202bc050809f25221932088c04722a6028404f86eb05e20444683911124c64972088c159022116c616a81128223059c088415d9a42497c3a14111808e48ec08885b1013e0284178926522c2090c0ae91851aa504462d8804702ba0bc48a68cf322a648ec8c78149007e023c0b2873f0ffe1f7c39d88250f6e1d448c781490dd633c4088810f001649f416a8d8d1b3244441f08d8ea4fb1cfc3ff87df24f933c60a4927d19e24a76375929b85aa2d7293ec5251abd33ce0ac8cf2a3fb0b548fe4cf382ce33ca932d2650482090c6c692631b31499691d8d551ab2498c68f5261a3d610746b151a19a3e468292fc127239d33ce023815d05e2453491d8d8922a6463c0a4803f02ca495c16a8241011e33cc39d88250ea21dd4086800903ee08148a980472476463c0a4803f011e1cfc3ff878d02ba024c04f925f05e54536050809f0dd648449298dab24ca34da679c04724760bc46c4816524ae09048a9918f029200fc047873f0ffe1e342d8914d1a4a0494679514da4ae090416a86eb09ce453417992611a424444941526182de254a8a6c6eb2299495e3758d8d1b2644442738d8e9b1347ac2738d5e85e3454c023923b231e052401f85b11b120bc46888cfd24ae090c04751a19aaa090c6cc42f185e236242d89153008e48ec8c78149007e059493e8d551b32090c047873b104a1edc93091a11b1d49868a980472476463c6c48149007e0bc42d88d991aaa090c04780a1013e026437583ed249a0cec6c54cf199e2347292bcd890b62011c8a980a1013e0264375925d07da493419d8d0499bf0fbc1f442f1a2a6011c91d918f1b12052401f85b11a3e023c39f87ff0fbe337c92e82f11ab6059c9468d5e85e316c466f925d22a6011c91d918f1b12052401f8d1f011e1cec412877505aa0bc40fb820524c10bc62d88cdf24ba0b548a980472476463c6c48149007e347c047873f0ffe1e341c0815d0126027c0c5923b1a3e1a5434681c7038a16d414f867524ae0bc2930c5b119be497416a9153008e48ec8c78d89029200fc68f808f0e7e1ffc3c6838102ba024c04f86950d1a09fc93086750b6949860e5827b053e0c24178525f861209ea92ec0472476454c92cd227196e34421f0c60907c1495637584e7148d347e120926099bf36242d89153008e48ec8c781490142027c04c803f0dd60fa41f683fb22ba0fbc66f8d631aae0924926808e99bf36248a980472476463c0a4809f007e0904047924d1a0a337c01491b902b2347a926c73d10261ea41968023007e0e9492c83869b1316c4210841f02ce36fa2d8d24d02bb16c40ae81651ad10576023923b0b6235448a98cff0142027c04c86fb0dd60b546c491a51af2193492a92631aea35b41d5841f083235c46b7815d07d2457468c84430286336c924c12713c547f63048b6a87b3090416a800b001a044c1ec81fa9b13454c023923b231e16c46a88241029200fc047873f0ffe1e348a985b119fe011c0a480a1013e02646c481671ae1362691d8d5104820b543758b5d05ee139c14f8d6f07da349e01181c48b6305642d84d1383c236b22d8cd13008e49542d881e11a4d34c616a8b369a2716c468981591a51) (ReplayFast.packedGroup 6 0x42e128921080db042c03684e30c0e13946c9871519e513963b4805502a213923b4c0a91a3513966df82430dd644446d5842100c200fc047873910461cbc2728d7122ba10943a08ce489cb1bac8888d251b7e36ac2108243007e023c39e88130f521da42728dbf048636ac2108047007e352c0c78595037a0e24398c29f2325181e03684e31abe01849048d4b0e62181a692c6eb222236ac1d290e71b3d1cc6023824b1b11138e085806d1b7e36cc27180af016202a46928d7119ca45cc6c98cdf0e612d962ca8b6499bf092c92144e380da36cc2718d9319be33ce8ca8d4a99bf01b438ac607008e093c38a830289c7042c0368dbf09c648ec398d1fd1abd138e085806d1b7e107402a8151007e0924047873b104a1dd46a584e31abe182416a818f03f5138e0368d4b021636fc20e805502a200fc124808f09c6181e0ea8d7089c7017c39d88250e261ce4411872f00da015401f824b248607fc1018ce5040a062c01483d39a72019c1e982f3820a003a036c10b09c601b430382f30e6202a48ca8cf28e6301b408584e30c0e0bcc674824300c2494c0a98055007e1bac047873910461cbc39891951ad2366467947418412337a398c4e30c0e139602382f7849a3622179c15300aa0b54272824d21be018437584e501460fb419d832d0046093412081eb2222494c01f86f9011e465c39e873f0e82204c3ff87e10f521e3440082f705e645741178a831b6a18fc39882691ad936d614f858d03911cc601f863f070e09a41d28d6a89cb139412081eb0dd644440309253008e00fc37c808f0e7e1ffc3c68db505e6457487384250e6208bc1f480a516da2a0c22282691ad62d0c1d28d6ca32f494c120803f011e1ce4411872f1af20184375830b1b3308242128cdf99be34e238bc0970505181e03684e3021636643038717015233cc12790de8e2f042c271806d1b32181c67480610dd6028c1f6833b065a08d4888925302a6015401f808f0e7a204c3d49197049e4aac38b85952395465e0858ce9007e495c6a092811b15181e37580a3046a1a3488886950b7e07ac929815300aa00fc17482d504be181c04780a9239e0c2c5b385952389181e11a868d0d2a16fc0a9873f0ffe1e3430382f716ce2dac31b8b6d037635142c786751a99181e39f87ff0f1a1a3434a85bf0c0e353a6ccc4e3008e36646c490de9b3301b40858d9919d2090c37584e322220184929815300aa011c01f808f0e721cf441188130e5e465c955915d21ce10941f483ed07de0cb405292a5017a16549458d14a39721a469f519789c636d60238d8980c236226ccc10b0d1a1bac27191110d2a16fc036815300aa011c16a8d9916ce2dac31b8b6d0e6310943984d999b3202a41854d999a9e090434686eb22221a542df9253007e023c39f87ff0f1a181a6c4c42519e302fc052460796ce06ec17b406d80da181c91d91951aa9181e036860719e209541258d4103aa35a2678c60709c61bac0308db499d345846cc460780da3554303806d1aaa093c9514607a2b2354a036c4e300c2042c929815300aa00fc37586f90c0e028c11a83e907da0fbc0118017065a0cec036923b049a36246ab8d51005e0e940588cf1011e018c39c822f10461cbc3cf806b06b2472c2b281b680db138c03086eb0c0e028c1f68023046a33a4125820100da437e8ae92a680db0814085868d0dd6138c88886950b7e01841f4925302a636f48ae806d16d62d9c31b844716d901b602a803f011e1ce4411872f00c21bac1f483ef020e01b466b81d519b536f68c08d4e99d3042c6b18ce9015233c2303c4e300c2042c929815300aa00fc3758dbd0c0e48ec6c48d1f011e439c2128d57249a0fb26dec061008e029c8cb460782160ba467a86eb09c60184929815300aa00fc047873910461cbc3038ce91b6b080c01191ec9a7300a40354ce98216494c02a815305d233d401f808f0e72208c397868d0dd6138c88886950b7e01846c48d3b0b2a2d9c0838cf1084a00a466f80688c0f018402a86eb1ac607fc10182050046064c1f58d3907de1004016806b19d1138e2738db509c6363c12c824f2521138e2738dbd1ab636d411a810b24a6054c02a8047007e0b54271824d1ade02c4047873f0ffe1e343ef82f7053e03a4248852689c7042c2738db71b7a356c16a8db5046a494c0a98055007e138c04784e58092254a271c4e71a8e063c16a8b6b0c0e180c65184e309ca054c02a86e30e761cfc41287ff0eea1e340fb82f705e60b8c86f5193892203a26decdb509ce092c6b7809b241249f26dac10b09ce36dc27184e524a6054c02a8047007e36f46ad82431b6a464c6c79269011e1cec39f88250ffe1dd43c69195255d49a605780b124d6348a8c9cd5b05aa229c05280bf24d136d608584e71b6e36f46ad824324a6054c02a803f012e4ab404780af0162348c6b791731b1e0b546da8283063a36026dac4271b4e19d48c98db50b1e2d9a956c10b09ce36f46ad80472562363c18192ad232a351a958c7410fc2200439f87ff0f1a109c6db824324a6054c346869705aa0bdc179829f06124ac46b7830d1a4603a42a384aea563109c6d380971b6e0a0c32986750c7e163c6da4dbd89ce36f2957c0471a8e4abc6c792ad06054abe6a3818f0486328c0a980550dc60b540fb81fb05e60bdc30c82e30c0e437a6dec05f1b79))) (q (q (ReplayFast.packedGroup 6 0xf641858063005201a41ea89eb0a7a050a66bc42107021bac0238533092200fc66b832d066635ac8e48603071135ae3758d5d80c20fb26abc2350486091c69d805f19e1335e21086eb008e14cc248803f070a0e2c1d4859519ad34a611e82471a7900b60368047005a02bc694853d1a8746ec6904d2980da00b405780a91946016c05883d306160b5405380471a5633448ae83d899a309340524ca38a7a33421ecc3810d2a1a3408285bf0a7a348c6948d150c122d921e9c53d1a310c2e29e8d1719be3342082c6950d1a355a016c06d008e1bac37c802d03d60b541ec9111085e041418583d305ee35b48e78063041208bc54143d380c21bac036842f2222011c0f580fd0df61be465183d31ada473c03182090a7a08bc6908143024e270a651c6eb085e444407e86fb239e018c29e815d028627c2185c10500da011c1ec802d05aa10841858a75167f096c6d64a7580c21bac21783ed0676011c1f482d503d60ba437b86f907a6457429e8537088e110411783291946336c59f8a7504d22c8a66dc3a9074a3672651c6fb01fa050c6b58cdb1a320e94924430b80c21bac036842f07da0cec1f480fd0df63694200830b074a14f42208d2902864922082c6eb00da011c1ec842f0a66124403083ed06760cb41f483ef222200b4120815100aa00fc04787390e7a208c409872f0f52328c6cd802f020a34d417b8d6d239e0824035410587b20184375806d085e0fb419d9111008e0cb42998491005a090402a8151007e023c39c88230e7a204c3d48ca31b3600bc39d88250e261cbc0c7800f020a479a651c03f070a0ea41d285371b390f66036804707b213a46518d5c9a27096c9314ca380da00b41ec84e9082e0b5420e83cf07ae2d246518d9f04b6344a651c8a1008e105c6a183d31945350e02391bb05d21bdc6b6853d1a420ca469cc30d1661344e223864c87a71a5434682510c9a19441e98d4289d30e0420c8743253e07c21ecc02d00da011c1ec84e923fa3572274c3d900da011c2748d9f1a2634e46aed1bb1b4d344e12d92630ca235746b685a31a25367e0238ca29abb0934130914c9a7301b402384e9005a090402a8151007e023c39d88250eea0b5469a818f03f60f546518d391aba191c2238b4c9abb07540ec92849a73094427480472422328e8dd8dae89d310cc21b8dae87b300b4120805502a200fc047873d10261ea439d882505aa01b429080470dd61b8c1ec91fd194634ac29984910c0613a41c24603875214dc6d844e98eea1d4402a800b001a0cd408681fb03ee1414173860309d134ae214806c87b334e41ec8db704b607c21ecc02d048201540a8803f011e1cf440987a90e7620943ba875100da011c37583d91aba028c12d8d2b0a6534e669c9291005a090402a8151007e023c39e88130f521cec41287750ea207ac174806d008e1bac1ec842905e614cc12f8491070a0e2c1d583a90b1a191c29b8d998cc636e269ccd39049a35740f88db69abb00b4120805502a200fc047873d10261ea439d88250eea1d4403683d905e534e61c0806d0d2a1a3469c8db7086e355e128864d0ca2350e33285ba9a7300b4120805502a200fc047873d10261ea439d88250eea1d4403680470dd60f6421482f30a660944695c491070a14dc692c3a91b750bce023803f0dd610a42998491070a0e2c1d4858d0ca214dc6dd402d82a201b402a86eb005a0184888842f07da008c1798d1f2412497c101824b255610846de4d1f80c21bac21783ed0676011c1f483cd05d203f437d86f723d6355c21083a51ac645746d6853d088233640a182511a2e0ca40938d51061a27ca179c6eb008e10bc299849100c20fb419d832d00464444174803f05e6482492f820319ea092c047873d10261ea46de92ab007e0e141c583a50b2a350a179c6eb008e10bc03083ed065a0f3401f91eb05e61ea4409873d011e08d46d68d1e805b01b402382f11a4a00b42108743083a498402f920923b207546b7824b07a500b6692824902a201b402a8047007e023c39e88130f5200b491d8d5b1b321da691d833308520bce023803f0dd614cc248838507521da2016cd25049205440368d5d005a0bcc0368d2b1a6b011c8dd8d449a57011c8dd92a885e709240a8929100aa00fc047873d10261ea402386eb06660bcc69e8cd3014614cc24883850752335e29b8d4899a7017c10181931a550bce199803f011e1cf440987a9008e1bac69c402d80be015401f808f00da011c125923919be07fc101820503160bcc1e9802d1b4d0f4e2198cf0805b1cec41287130e72208c3978055007e34cc670802d07a50bce02a803f011e1cec41287130e72208c3978cd3005a07446a38cd706660bca669c73b104a1c4c39c88230e5e015401f8d3519a60ccc01482f385e6019a6aec24900aa054401f808f0e7a204c3d480471ab634ec6ae8d99a37635626aec047007e1bac1998d398b2a0e2c24884290a65349603682f11ac6017c9048d4f23021c566b1805f2412353c0e8927085e3054402a803f086e34e491d825b24c619346ac8d250e2a1ea4409873d011e08ec1784d39808e10dc2718cf325453496303919d1ab1181e1c084190c0d346e11d82451a7933ce12b92648e2b1bac02384370a66124401f871506660e2c1c2858d0752194412b87698a6e357238ac3810c0f46746ad44e3886e) (ReplayFast.packedGroup 6 0x7bc6b78ac522ba08ba474cd5104aa34ba2d8c3d300da10ac8f8825d1aea16c48a681d91a7916c6023825d0856194418391f10d2a1a341c085bb0566359a1e9c06d00aa00fc6b4815105e635e4124808f0e7e1ffc3ef83d31ada109c6b48151000a23a42928d7087a701b417980050b6248ec1e942f380da10ac00280470dd60bca651c6eb23452ce60ea91ca91d3011c8d34603808e33ca179ccf305e516c61c0868d0d2a16fc3758d3d005a35e21e9c6eb05e748f45ae406d800a011c375806d049a0bcc20b83d285e701b4126804705e60544668917309c714f408842f380da0934023918905e601b4126923b000a011c17b86eb07a702fc27142f785ee4a742138d8c85ef109c6ac42f380da0934023918900da093491d800500aa011c01f8b3902164684047873b0e7a209440987b70f52328c47485b109ca0bdc1e986030666127417948e980aa00fc036923b1672042c8d088e8967301b491d8055007e2ce421591a1011e33842148d9299c31cec41287b7085601b491d842909c92ce6036923b0856468459c4ca39aaa33a46c4849d1b1d2ce602a803f11d3023c39f87ff0fbe35323b4c4a91ab11d0e3758dab1abe36fc88882d5250e36ca2d8c73d10261ea439d88250f6e1d44036923b000a0154023803f0dd61394299849105ee0e141e9800b0b61139600280551b7e357c272849d1b65138e47980a4893b0ccc1f043d38e7a204c3d4923b0ed2356a088c15102a6364a082c005253901b6036824f008e00143758111020a02fc6c4810b014a351c8b0805f11d6182469d410580da0014088810b22c2093c0238303062a1bac0828d7f222202fc6c080a500be23ac3048d52820b0444036824f008e001437586950d1a0e0408291610b7e16544748cf0822301b4127804706060c5408884271afd0446036824f008e0c0c18a8d3f0d1a10ac34a83810b7e01b48b080050dd600b2036c3d3017e001402386eb0222042c674806d1b1a44446c783d9014a092c24e43d98dd6017c93d88ea80db33a40368d4082230f4c6a080050dd61a543468427085604446c643d3800a011c1e983d909c62ce48dd815d8dd6105c00280fd0df61d0c03083e922ba439c29e85370882050c6cd815d1b520ebc5074b398dd6105c023800501fa0e04210874300c20fa46c490e70a6e11041258cdb248e2ce21ecc4170dd60f649298dbf0842107469b8ca287b3105c08543d382a2015401f83d90852138c67a808f0e7a204c3d483d319ae34d41ec842902a2015401f804709c633d4047873d10261ea41e98cd70e72208c3b0853d0a6e46ec6908da901e605d40e88123024e34cc8e08ce087a71bac0238533092200fc6cf85371a4a0f4a1ecc15100aa00fc1ec810b19ea023c39f87ff0fbe0014375929b008e36446af8d9d817e355a6c8c1511a9b00142924715824e49521ecc42b19ea1c5421383d88e2b054402a803f011e1cfc3ff87df000a1bac34a868d070216fc38a8d4b1a9e35262948c7309260e0c2c78d4917ae0f2c6a64715800a1bac01680050dd64a6c38a406d8dd61a54346838100d936163d388250f6d355e02f824b0149351603083e89a5701344d14ca38dd61a543468daf0b7e31cc5ae8c770c6e0b5463c8d590496328a694c0b70149328e02f81ff04ef09dc052449da4fe35521ecc0050dd635145ae82d51ab248e40e88d3287a70e041c28389065a0ccc6b591c91b6d0446674806d8b7e00b62ca8c72800b011c036802d000a029c05780b101520c2c1e98ca3049e016c080c4290149001603680470dee00141ec810104b20c0c18382b30a7a0caa002c00500da011c088810107b214f48dd849c9a3b1d840bd449d9a8a34846b6814b093a35fa1ecc101000a1bac03680471a5614cc07e86fb0a7a093c29b80bf014a12a402d8d211b5233840a180f3024e20da088c06d1a5600b4674810b02020426674825d008e0c0c37b853d22b20caa080c00500da011c01691bb1b19001603686eb008e34ac2998491005a015401f8101021204446749195084235a46c8830b047a0ea40a580f3011e1ce439e882310261c943d4804f000a0e12088c381008e00b412d86510b464a0c6968d6882130404695802d00da015401f810919d2108466b8d290f52204c39e808f02960f4c29e81d51a2904261c0806d008e34ac016811107b2106408483a90c06364412e8d84821334ac1c0810102220f6420c806d0dd600b407e86fb0df2042404d825d04ae35a46c78d5522ba14f41f48cdd045e050c68e8441024e08244e3410987020422088c6950d1a08d408843d9870201b4695802d0d2a1a341ec83a91b22097408843d982020e0403686eb008e34ac299849100aa00fc1ec808f0e7a204c3d48385065a0ccc6b5929087b300b4036814b02120974185c53d1a39042634a868d022104061c086eb00da011c6958533005a015401f810105ee093429e810919d21d0c185824319a2023c1ec91891b1d33460a591891a390f66199824d0922011c01f873d10261ea41c5858d038e006c05f8cd0861748ec8c48d54821309349084101870234ac016806d00aa011c01f810519d210846ab8cd70f52204c39e808f0296040429e8d231a3a093c6c44101805a0e04695810519d2108402a80471aae00fc0368cd70f52204c39e808f020204240a587a510461cbc07e86fb079a)) (q (ReplayFast.packedGroup 6 0x50c30186070dc700146568cf91949181e0028cb48c07054402a86eb1aa2336468b8127015a0c340bc8a0113f61d9c1eb922a8b631cfc04744e98dee00b419481f1800a1bac6598cb5195a47bc16a81f0805b0014654802d09cb001465c402d805a001465f402d805a05640b380050df647bc6618cad253a32cc66f81430e2a329222dc00523de4a7465943df800a331a016c3df00be092c01683ed817e109c052402d87be017c125810b005a040605f8100805b1a3434a85bf000a1bac6588cc7197a47bc01643e9a36e01aa1efc10502164964185c0050dd61a543468cb1197232fc66382d50c122d6c8f791bb0b7e2d9465e42f389ce0014375929b197104866af84270d2a1a346ac85bf06164a22082c0051965011e0238241047e3502023c2f31aa900160828005008e096418381098566466a002d15307be04140028047049e0c0c18a8d00820b00149008109000a011c1f483ed24760bc459f8121029a04148a9853d19ed0486375911100c20014023845b0242341a22dc005008e00fc8a98cff231e34440588421011e1cf440987a9084a35ac010832d067634141d2925c8243048401091ec87d30fa41f6923b22a613a2225c30d02e50fb6084915307bd0fa68a9842b0212001467f83e904b619442d181e11a1d0fa608483df800a4a3a178d26725263542084c005244e011c375810b05e2340c674805d02420084084860923da363a084c2f10212092c6aa42f18216011c22583df2476093417884e487bf112c00280470dd60fa41ef806122220fb4683802102410fa60858cf508960014023803f0dd616c4299849107be0f3403083e907da0fbc0118021065a0cec89e8d051a2233ec8e1802f074a10841c587a50f4e1eb441188250fc21e7c389876b06b20d5c9128005244e18542a88ca1007e1b8c8c78cfd031e479400781d903a20a8c150845b22bd16c6346810b0d2a0e042df8cf508960014023803f0dd604142d883cd00c20fb4010832d067644f46828d1123860e942108387120e1ea4409873d011e02a48ae8cce8b63042c2259153008e367427442f18df60bc2274c00524b1112e22580a3021648ec8a984e5800a489c0238d111b1232da225c0a3008e36241efc10b22a600149138d1119f649cc65b430b9ac6165469d42f3848a34ea178c05d22de029405b80bb028d05768bb8724821710ac0854109800a011c3758d031aaa01748d48120820b05548a98d0c80db20343ce879b06250016002806d0dd601244d1406d80da04140ae810922c2465417b81d523b104260ae810500da011c37b863504ba0c0c18391f11b5a0424159832b0a7a4644178410985d2042417881d523ae352a178cd6f083635c20aec0050dd60bc494d815c83e30c34595415d820a07c492986eb23f233a46c99111084205720f8c2f1020a105c02382f31a26096c6d681f11b1a10646c741f1882e19340238dad000a1bac16a81f116b622741e880a508962d12179c2f30c060c2c17982f100da001402386eb0dee0b541ef853d06522cac1868d4287bf0f7c6d182f287bf041417981d523ad0c2e17982f1020a105c00280fd0df61bac20c841f07be364c6c7830b0a7a01848ae90e707d214dc220814319ba336c0938a0e87bf041420f841900da001416a83df14ea13a21efc1eb0dd61be46d9915d045e33941ecc20914ed0f4e928927885e3041403680050dd61bdc178925305ee0f4c210841d07b214f40ae8329249e44446c7830d24f10f66375919e87a7358c02f920922d10bde8d28d7885e30414036804705ee35541e991eb079a106c1788d5e87a7107c3038d1f1abd0bde20b8cf2820b01b41e9810505ee465459c42f7820a0f4c023825d060e47c417b82b323210bde08283d3158a49da0fbc42b0c9904161e9806d000a015401f86eb022216c491d9293011e1cec41287510eea1edc0fb82f7020a4a746748d8d2222363c1ec860907c20f7c005800d07de043c0fc8123040a082466e80b900fd041617b81f70222015401f83d300da16c491d9293011e1cec41287b70e72208c39780050dd60414674849d1b1e01848ae84250e823372082c10505ef07dc0888055007e0f4c03685b124764a4c047873f0ffe1f7c00286eb0dee1be46b18d551aa6139417b8d590e861da433c8d610caa31e23b4c3c10b520e6a3a1c00509221da4294874289cb16c491d8d5503ee044402a803f07a601b4949808f0e7e1ffc3ef873b104a1edc00280470dee0adc9289279065214f427291930a5107de0888055007e0f4c03685b124764a4c047873b104a1dd43a8825b11d207dc21586510b4634b20fbc25b000a015402386eb05aa2274089800903ee08242158651014a168c05c81e119cd23a612d923b085619442d1914e8b6323a40888055007e16c467a808f0e7e1ffc3ef8005158a34d42928d4a91d30f4c47480050b621a3434a83810b7e044402a803f19ea023c39f87ff0fbe1cf440987a907a61bac5628d4f1a762d6466b8d491a952d660518cd2958b07541e945b187a616c4474c1050c0707546a045b188560f4c0368603254104460a8814b061604421e9c06d000a011c37583d30b6235e48ca8d3d11d235b46518427158a354430481d91aea0f045e9804d133d2b1612a926491d3465469e8d790dd61a5434686f9070216542df8c7116b2074447481eb0c12) (q (ReplayFast.packedGroup 6 0x334e0b280a499a348d40344ccf82ce038a663d12d061d3316128827a99870944332827e9983027c0c44cbf80ce1cd465ec76702e932ee33b866f0e0532e612191b4996f18a43814cb58a361c0a659c69d053132c61278169020132be31490e096b705a45ad4cad899a117c1b14ca9865e0e12653c03b06ed1cfe0b2873e994b03940108394994705d40348ca1a38e1d8a638c82906f52f4e28386f496cb0b1415f86a096b7097487d443388660e525acd0b5084642c25a2c1690a652cfe06180d49673146c2444b2b884e0e52592c2950d4119c6338866b0e052b1604a8093060529de114870294eb008c1bc49fb832a06da477c47901ad23a641880e2912b104403e48698f361bd241ac339077a0dea419d1010ad920c60638298905f02e4206807c905b1de40fc482b8dea1e6c1884829867e0cf43504413806e08a4209807c8dc31c14370430b82560c2a413c4a107860e6a412c6d70bfd0c2e061830a87d3014c1f44823815646e2185c2410615206e02b923287c301641f0449d80b21272294c4230a51204e061923e901b014c91b480ba32a21a2400c00521d5013e01f804e8c1f1b94307460d8dca1832305c6e50c1515ae352856a8adb1a942b6410d80aa0432035c05300d507e602b81f8821f0154087411380aa044a1c3c043070d019e029806687bb01641ee438580860e121c5c04307150e260218388837b01040de43db80b20f6a034c05300d11206353848088ff1a9c23f447d8d4e11f20fdc05703f51b2635186c889d71b9c27542db8dd20b6a16cc6e905b11b3635186cc88f71a9c23d47ffa18643022b7c6a50add159e35285668ad31a942b4478590361e123f5c81b0fd51f96415880c8ef720ac3bd47d190261f423a4c8130e911ed6411925a8f3b208c3da479b8f3a1e6a3bfc79d0efd1dc63ce87708e9b1e743a647d98fca1f623e4c7e50f911efe3f287be8f671f943d9475f8fca1d7a3fdc80b0ff51fd640587f48f7b202c3de47b190161ec23f6c80b0fd91a2e41a868a8fe720d43f947e18fc220023efc7ff0fbd1f4e3ff87d28ecf1ffc3b3400f904a003a3d0c8250f411bd641986f4901f20c437a480d90521bd23f1c8270de91ede41786f48e2720b437a468b901e1a2a007c713001d1ce60a587388ed3109c3b447ad80be44723d4c70522410f9603083e48103016c040407d80b601f21f3c06107cd0fae03083ea8407017c10141fd80be07f2100c05f040113de37584f689f31bac27c44fb8dd613ea27ac6eb09e901ee02d807a80f3016c03c407f80b601fa3d2c05d2199046e02e811a8233017408c411f80ba047a27ec6eb09f91e7e1e682f28f23017c912478f800a46aa3c6c6b70f211df61a090fe8eeb0014661476b800a33023acc00519791d560028cba8ea30014658474f800a329a3a1c00519491d060028cc48e7f09748f0473d81e605d239cc05501860494086473190161df238ac4110a911b8e38790d28c07056407144e98c6208b222dc4d50d721b621ecc3d9024e0494751430b80ae054416a830b02190f66767812b1e690f5e0958f44861707ec685875485ef02f422942f385e6466a17ac8230e9d0bce925802c83e300841be402da2a605c427281f1005a48ec29e845a83e3001465c86f705e60ca4016923b03e235bc6918d5b061a34c20f8c02d05e61bdc19481f083ff06440db41f1a47600143758cb3196a32b40f883d705aa13a4186825b086e07fc5988b2b0c9a32f41ea8663164a3314221840d16460e8c65d42f3800a32e40028cbf021600b491d8005198e47f465941ff886a344a016c02d02e30014654402d805a1392047c6550b223252016c1710a7a001465f808f02e20bcc016800507be181c661841d1a360544273815900aa00140ff80b50312048c653852501861f8c087878f0eb107fe37588ef23be180a090c7ff0fbe1492047c005197e1bdc016832502e20bcc002812119620f7c1848041011e0b2c0ac805f0d32038c00f8201043a0a6a047c41d0c0e346c0a8805503fe027c00291ef1986477c047873f0ffe1e343ef82f50e6214a2090c12102b205c2090c17107b202d402d82f3005a097c052830b024105c6179802d1a361bdc194871502e2351c6b78d2300820c34059873902ce36ca0b8c71502ce1bdc016832905e61b8c69e8d1905ee35c402081708e2b001438a8cbe8e73348c0a880550dd6494c0478b9d166e1ce408391dc8e2b00b417986070dc61c5439dc00519591c5668d800519620f7c0a880550166010420e808f0e7a204c3d480050dd610a42998491237646b465e46e38dee00b419480050dd632b48f7929683ff017c37c917b03fd05c668d815100aa1bac2738b9d134605c4301c525011e484c3ef44e9800a331c6598cad0c120b5469c42f3805a0bcc02f82570406064c3038005195e32c2179c2f302b213a21ecc02d020a0f6430344e985e6059c27443d78df208bc0028cb30dc632d2179c005197e0f5c082853d000a0bcc66143d985aa00b437c822f000a1bac8f783d919490f5e0168d1b02a2015437586f70652180c69d8d3d1a2a0b5418680b3112a2cc459583d7011e1ce4411876119de05e2301c6f7005a0ca468d84e90c06041416a87150a6e00143758cad19820c345988b2b07aa2c94206844119762c8c8dd83a119791c5601686068c07010437d86f9045e) (ReplayFast.packedGroup 6 0x37646e081271bad370e6e18dc5025637ca6e1c12d024a370a948c62907cd4a3e3138582a463188c918528b84ea0caa167c6bb059e48e2944c62f0e054a1e22b847aa50b09ac1894d17865e345a7edcfdb03b6402a941c1cf03a23922702c1cf1c95380e70181d71c093ec60ec81e11f61377e7a98ddf03b23cfa940c1d503a23f926b8c62f036235c414b527f8ab216ea93ec32f07420e1293dc435072d3ed67dd81d51f6943ee0cc821b0f591d5e11e80ad2369000e89c81c480030b541048003021a000400490fa80071d5c8c587790e6a206c0018066a4f3139c08950fb846e43ea93bc3490d4149ce27890eca4e308fc0de526b86221b32934c1c700360292933c8170fd2159a3eac7d50271499635586c6a4c7117c930c6c10d4149762318378a4b70d4c92cc5510acd45868b0825d0c91495e1a9868687f30b9c1fc52358e0205026bcc55924691ef62c28583007635e21fcc62500ca1edc3de83f8a4ab1b042575253851e0a6a928c6370aaa182a927c63100ee08ba926c35d06d600920f8c01303e1492e31182e3034e099410a506d8072020272ed06d1cba0e9483852499c4a404c1d29014a48f1fc43b881e2a4871fac403523f8b9a241291ec6b724731c2436d52378a1203448f352358bd2160a919c5850d3a0a5a918c1a70add46ee26a91ba89f3018402e851309f148ae35b86daa44f134c8dd52258d3a06dc14b52238f9211ea910c6270e0547b631291ec9e273cb478981271d35487630b8884a427142c28288c8a397016c02f862f2395484626b8486a3b3016c02f827523b1482602d805d0a3a05128a6c5152299480631f87e1240547f679281271d2534be69787129e93016c02f8ee502563d226c4d1f11b1220728fcc69f05353df635191f89e5315442b44ec580be3df4762812702563ca2762cf7d00b6017c74b81251d8947e690a91f18bbe1b228f7c05b00ba14640c28142a3db186446651e580c2017428791e4a3d71ad415451e788ae12dc23e51e588c213ea8efc05b00ba05128eec5990d414766315822e901320243db51d78f6e1fb42b34f7d80b6017c02e8eb11efa04b478748b5916a224a8e7c22f0136024414151cb836208c28e4c69d05353b2602d805d1d6f3b2475b51a98d5e472277dcf5b02563bea764d1a91e5e04ac7644f818f161e0a45ac2eb11693ade75b8f80a3930aa489587218e4220828e2c06100ba119c27d51c38e3e11f28ddc6b90db946e600c809901c546de38e87b68f8b1f1438951ad9ade11ea8d5c7e90fca1a0c2b44eb79e2a04b475b51a9824a049c74e4ed182563b428d3c2530332071a8d2c191226a48628d1c24d227d068601c807c833f067c0d086a099af0ce466b519f883a0ccc2ca838a871316541c4519780b2106c3da4f959f320fcc7ca519383c240728c8c1610231463e05d918982b60292201c51708061c0a8c0d0e70a7e13da8bdc675063a09f28b7c24b03f945a633a842708a5457e2e9856f22b3436c364514f8a3245362658d4e8adb15442b6512d807631c2890c6a3218e0b8c90a511d85c609a487250ff8cb21a0638e881c855b075474a42a5854a1a0415643db89ce0f6a87dc20900ce488c91850eb849e09ea477c03511dd437e02f82550149433612c81c4a187144c0a250c188f2131a3a3c3af08f2013c3a380d6a16b032c18050b18076009282dc55f1e8b1afc3504f35812e02543264dbf8b1218b431780809b7b08dc0c6820703f136ee210858f070d36de0af80c501d536462168d909b6b089c142c0b700f909f6142809504f936ce28f8077028d36c61278306996332c41954daf93ca0b945934dad8a9e15a26d5c7071b5314543814da78a2a34926d2c515090d368e35d85f11b3f1c1436d4d9b88ce13da1b1c46106c5364e26c8d669b230d041cb4d8f8fd61fe21bfc7050e050dd61ba801706fd36363db8d898e3a19726c0c0b900f935fe01c84051af30cec1bb4d758db21a3c2c24d718d3a16226b7c7c9101d35b638387029ad31a3c36c4d678a1e11842444d338c2a34ca343c7c30fd2159c343847a9ac711842464d6183620a6a6afc5f30b05356e1b38d5988be122a6aac367091d354e3db87fb0c1d354634d85850b0600ec19e83769a9f117c2444d4d8e161c0a6a5c70f030a0c9a6a4c55d0049351e3e4881f22551f163e2847c9a871c343814d4186da123269ec55d0ab6009213bc46109e909c61388276862348741884d3b84d2084a69cc6110e051d6e8ea875a9a6f48543634d35832607f2699c05900ae34b2698c16b065134be40c912a9a5b15443074d258e1e1c0a691c51109f50eee19c83bb0729348601c807a9a37346c72182491c99347e09680669a3708f411d8e689a3314640a34d17805e0e941c3815d009d345668a9061075e416a68ac3a507524172689c2511a1f19a4215864a9a1b057c06281189a1718c420a44ef89de1e92682c0cb0231340e0af80e29a0315fc1bc837d0792143c2444cff88ce143429584f499f306dc146829888670ce4254843299ef046408e80cd09e933c613f80a308a5209625083bf01ce33c459545af879620922d5c5ab0b5e1a82679c5630d4133c615882bb19df0d141a186a099d320a41bb4ce7884e0e5a44ac2271129339618f870299c30c541278cda99bf0a2c14b4cdd84fe1c341934cdb817e488266bc3bd072d))))) (q (q (q (ReplayFast.packedGroup 6 0x56e0ad8140a76f092c9dac0b704fd4e86051809704fd4d4e9a98d4498eb1b9c3728c74a6af4d5c20a4c2786760f9a56dcadb0c2e186455a4adb95ba18946144ab1a742185c30c861315612ace56d86170c322aca56dcadb0c4a309a9d9c6fd0db106060c08328a763189c1bf53af88aa121a9d6c5bb0b6e10d41ca533f8c5a4cfa9d5c0fd09d54ea612d864ca74f1b9c63b53a58dce4df29d0d3a1184a189456c53a386760faa9d0c61d0c3e2aba9ced39d0c3e186c565539f8d5e2c729cecc830c462b629cdc24d0cf14e6635f85610d414e5e34d8691038216fa69bc6a31a6d4e561a6848ca727436c36353918c4e15642f28582a2471d7c891538f8a1e118401d848ca71b30f42818c02a2b318548ac9258a717188c3f25389a4b2488e91187eea70f0d541a98bb6a70b10946a25379884a4de29c1c5010a0e304a9c0c7eb0f294dfe01d837aa6fb11648d6537b86aa1a1a9bcc4471a894da69b487eea6ef141c3db4d498fe620521b8c58b0b0a0dc46a4525588ce49528d6c6a723594dd62f586da81f71f2c3a680fa81eb1f2c3a680f4a6e71af41c784aea6e313743d4536f806e020293bc34724ed1efe30a87be982f02fc13d480f901e188c3108aae901f2b2c3128c168f7f186430b8aac87ef019440787bf07ed2e0601b807a93ef2e0428589f6a6db0984116536b8c2e185450f53698f9212022b1c3490ac53cee7918f3b024e3aaa9b3c5590bca16129b2c42507cd35be6b78480a6c71af42da5361868210b41f3535f8dca154430a935da20215a29adc6bd0b7d4d6685f8488a6af10946ae430581420c129aac51b06de1232990c2eb26414d4e05080e2a6a3007c0108203014635729a2c09f01424d1299bc61b266d111622280a49a5b1854696534f8d7a12ba9a6c4d30d7212ba9a5c47f26931f243f7534786920cec2c153458406008c6ae53438d361a3c25753418bba1b1a99fc3651af14cf60af811ca67712d469753398ba6196299bc5d3266b1f94999c8170d994cc63e4847ea65f02fc141532d8d6e16d2995c46b0d414ca63438816a64f18dc625511786a6445a992c5bf0bfd4c8e1b28588a6430c44863531f86e206cc2c4531d82ae029298dc61b0de94c663098c88a62f09ac6c6515f86a6457a986c3530ad94ae61258282a567205c3634d538d4a354a933c5d524b5354e37286150aa2354a64ccc990c363212000c23b00010fe628583f89a0300ec6804cbf815632fa38dc41f0e3517162e292669f6b02cc95c4ca38156328a7d8cfb11f691d5e02987568e7b02bc39e44958d5a125209bc2e1026d425e02092b2a123425c848527982a649e292dc61524b50e262108388a2d302fc8b4518f849e463a95fc0bf23ed347e0188d1e9037090440d43e1883a0f8224ec419093914a60aa8528902703b4409480d80522032908c51524210abe0cd82aea563058c95f528b80624ac2922c25124894946386928aa1eb0564072456d8c2a15b2688c61324a1340e0628d02912b02e444a4d078e0e43d267dc0550dd6016468491111a0e015c67e923b19f6497c68886950d1a4c3298ac6eb023e008408e80a11aba058401652278e0e489a90ec62524394c4e37488a689df058c2774407880e0884988807d002a005c0fe80a307cd4c4604a809703fa008c1f3530f886e095c052530d8b2a16fc483530b89b21b72984c4cd090d4c1e26b930588c23692981c5c9034e188c6d65301849a072a97fc7e90ed90abe15781c8a5fb06440e452fb8c36159a344c68908f54be632e86810d994bde18e92d2a5eb02e403f5271831e49c26d7cdaf05ba0b844fb4fa58f8611f250ec50114393e267c48fa50c3a186c60b4fa59f12320c3108c249f13184c30b86151831125625a845709292876284850714393bee77d8fa49da3249449084bf12653afe75f8ed11f114bce28a84888d631ac43568c96a5e326142828924a5df1b0435f8398a5db2f9c31b8beca5d71afc2ac85b4a5d3177c2e68be4a5cf17842ef8bdea5cb2f9c1a88c22a5c7064c0db52e1809a26fa96fc50d08c213da09bc505026d4b762b08024a5b70ce459552d98b4249ea3d6c1990f593fae2bf803b036e087c95d4fdb9fb607547f552d7818a456a96ac27b0c560a0a969c0bb031209ec14192d18a32192638592a08c8f191c05186488e370154021849302a61c6c93e52cf8c42159a933c6ab0a9e499c36452cd8c424372965c51f028d4ae609692b8a59315fc963c28b05354b1628d848ca587140422c847a994700c465152c18af6180295fc4f102353afe09681251d7d4af631690e0a577151429f8702a053075481452b9841a019a95bc26905c60c4a06bc47301ad3fae0e88feaa56b073c72352b1825a4ac2959c057031e003a958c0ab00d1328e0968ca2a55f160c34d848ca52f4a5c1da52ad8afa1802955c81d0d994aa629f8670a54f07bc16b50a98d5a44aa1d3c3a7075a39aa848d0a9211e0ecc84850a9875e0ec48545097874a0eac1d49096a54b39ec1d08e70a5470e8472352a18c561c0a94fc03304120fa2299cd670a654a762a886150ad14a6e2ac85849c0b381471752978f66207a837c6010bfe15642c4482380aa208a2dec54f0acd16e62de868f0b713e161d4906e9d773aec7c2812b1d993aee09681251d75350622f851b1a814a4e28e848c9be7143c3814dc59b86) (ReplayFast.packedGroup 6 0x53c602d8061082952868488e6f29423a1a85bd0b7214e0eac742548fa906523aa77c25b0cf153b62ad83610b0500060568000a74b14049d25173a2e600b245ec4bd098a22f2a75d17f0e4d471628991c4a9af1afc2dd548986e65222a29d4d70362514ca3654e987d600b2a73c55d03561612a72c157060147168e29491004952aea558baca9c711a41a553e38d824f8aa70cffb1d0e074481654df836a527282dc28b20b5537615d86a0a9b707bc10754d98a56366aa6bc4470c4e514c6a686eb270a00b456287118e22181aa62d3850059517637486e516d54cae1b08463091940e635e932a9fc7189ca464ef38d3219c276ac76b0ce1083603094c4840f081c81c8ef304163fb2103ced5040e08347754ed59daa08247f14117822e5172930c46724c15356a2493baa99b028ca6654d382be0392a68c03b0b05533e13281e8a2db027c8b650eb85ba2a0a562cac521d5533604b827aa8a7514ca65c519030a051aa64c1930401531e0268e6ea0cb0584180502ba05639fc0ea9064a98b0cec01254b987d6156c19d8588a95f52bc12e91d0a8a7514c38694c50a3252e401b81b129615316313851d0e061a5c34c848d27b60a6c1b681b11b01530e0dd8be6a983409473781d520b952fe33c843f295d52f63868275045a0ca4a5dc255040552e6313870d0e061a548cd85891afe00b418a86071afe1c4401641f98c1207e2a5bc023003e1bac1809167014252d66b5802c868f0d1c1f253f3a94e523c9f953bd85c64ef2a59ce57209e075480c54538c4e514c6a6869927b652c62238d80a95f097432854ad82b20502a49d49315c552ae5b782eb164152a68e48588a66b1a8c99a54a785164982a29d453294b1a746b054a1874639daa48c5132941514e313949128a5528623781172942528e9e784faa943144ca3084f707ce045c8824115822a13daa4fc2df05c62cdaa4ed48b0531526e35f94830d4152661758b6aa92f173c5f354698672522a940d4691c2a4a047ec549581921a82a49cc9d03de2dbaa48d481105d523e360932aa91b47242c2548b851a0a3c012548986c251daa41c291290520be01c882ea90f0ac4350548589461264350547588ce5182a34d47528d1520e1498024a90306c4a36547fa0ae399c0ea9022a8fb096c0e3547ba08e421c16a8faea8f319fc23d5477a4a60a6c1468024a8eb076c0e78e24a8e7396ca38d05103aa4072a37c51d26b1353628c8d4ca8db0a7414d828b05a551ae0d88232a8d3401c9408e40a8cf14646b6546585260b22a2bd457200e076472054638a3e342aa30c51309e9517e58f82eb16d9517623784f6a8b71ab43558c62a8b30944141545783ae078471254558c3a3df2a29c1b10b11513628c8d24a71b268c2608bd698634e0c9c6493b927612d42618990953712fca264985897a262a49dc985097a30c249cc93b097e130c49c493b9536131449d4bc3957e130c4a14989931212fc261896c93132f0c2628988a89f513c25f9451898625caa27cbc7289b13144c749838882259ea268967097e13144c14967a89a2f1c2618966a89b12d425c8bc6a89726fc2608bf2a8931af42db4999a89251344cc44b3a89651344b984b31335513626084b71799512e5e38c370976263aa24cc35131a12ec5e2499992e212cc4cc5447999e12baa22c6ad18d1510e3578b1ea883180483a543f83d60f34307543d86720e62305c5510c15501e2189406a87714646c08146a87340b483381d51d0d50de3879401830a1464a008146a86b4ee43634c5d88b2115c62e54338dca3142a18c1a52859508e1aa9422a8031464a00456d8ada4b0aa17c411259550b61698296a8571c2c65754298fd2201485e54278d6e1c1c26e9136a84b509428085031801509661d85071821508e1a98bba8877112421d80a4a8431c3488f832aa83f1af435092dd8abe4b72a0ed39900494ebe1a693aea8370d7c246541980760de4a0bc023036d4aae9558568a8231854a084d4f899a353aa0ac03b13f5504e13381e88e5f1e7439752ab8fda4aaa794c1a71e521b32a08c6c71e53436c794540f85a60a62a06c7c92585502e3f88771217515b69a4856ca81316c43ef852280e701cc965540780c20292a02c51f27fd500e1a98c02a6eb1c1435d82cd26e9135635c84d50f514e7613585d70cb12b369ce86130c321854566540188221c0a9ffc62906fd4ff6372910124b14fd69fa865c80db01b432e524384d242f49fa830e95b3490c32e459784d62b62222c5550d6618dc0dd8596887310e4222447f88fe4d2492c53fb8fde1ecc1db480f90520de23dfc7bf101d4fe6677839ca6bf1a949af53f784b6000a9fac71d0f2d4fce23490e2a7e3177c13592f8a7df032407353ed84d62a129f5c2e30fc94fa616686dea7cf10bc6a253e584ce19629f1c4690d414f862ef826725f14f7e8b187a6a7bb0b3489a53db836a0a6a9ecd3c3007205129ebc34f26f94f56134865890070dac2c347f38fe6200a9e9c1910b754f463728c9ca79f10bc1f353cd8dca1f929e4c5592791357e3138d5ea79715642c353c9871e4d8a99dc6ad26754d9e3139366a78f189c2c553c5869e4b0a9e1c141028a02d403e53c1802a008c1bb4f458ab23d129d3c6e5274d4efe88884aea77b099418753bb872a16e29dcc6af0d562c6a306c5550c6e1832697c6a31a5d)) (q (ReplayFast.packedGroup 6 0x3d9631b86569e6f0b7417582d7061e07ac9b64f2785d63c7e37482dd21c93c7606394469e33069c94e449b89361df2001c25900053c561648165292a498c0724f1185be536a15ec6a10b7e44e415e4a75802a29d215ec259057a0712787c28d052d3c3631781b125353b8e31785849d97146c1b684869c3b523c0124ad995b215ba153c1bb054d38167658e051c393b2e76581d503a23fba765cfdf03b6403a6f9c6eb1be53b1e01b8d809d0352d419d802c99431abc8f848019d0220046504eb98c5a162a75ac45f26113a060968ca09cf304b40928eae8e3702cc38d425784ae080a72cc6b3037653fa72ac42707351c8e16b82eb0e4538f628d848e9bff0d449674df7817a152a6f8c6a70a121f926f6cded025604947654ded9d7204b47c14dd79bae3a82698cd311d2937a67528f1d024e3cda6eecf17024e3cc26ebcf33024e3c62698cf0d024e3c9a650cec7024a3ad2400c12b1efd1f6e40087da992704b40958f8a9427063c18548018b9e17642ef8c7c8fb71f6c64485cd18fd1f6e2e485d7192515ce2ed8c888a6702ac096928b194205f2277c1d51dc5066612e864c82f700741bc41798052019a06dc3d5142503660b5870f0a2a0364191854a81b314dc26b914d25b6120c0cc80ab02f600c418480db00a6534c8c080d9029605e43b1876122fe471ca81873900d2019c299857300861ed42778e5509ce39622b9ce7909ce39d2299c3cf1d02107c73a44ef840a200411a81ed09de38f42738e3889df07f400f819f0576039a06cc0ab229a534c0cc80db006205ec18484731bfe37dc0a781790eca1d2406c80c1058b0b2c07340db88e60c240558199006205ec076817d0eca1d2406d41998e1e05ec03194cb02d6066428a83230a96135c50c4199a29a534c8a6839f25b602ac0bd83090a2a13bc0a581790ec21f6c0cc832325be3da48738f6508364a320ccc199061202ac0bd8515229a13bc0a581790ec645fc1cf874f0a664b7c87382c502ca15cc07280c1021d14ce8a68537085205a4299419982f614548a684ef073e018ca65832325be06648738a470ae715cc1d58ded09ce37a22b9cf7309ce3db2191d14d0a2a14dc0b3848908ca03920ccc043061202ac0bd814b02f21d8c8e387610e9e05ac029870f0a2a152c96f84d921ce06646f68f6b0052106403383230f69066602183090156052c0bc87610e9e014c20f87b5046a15cc6f18245049209046ed8df11bba06642d181c68ae70c24055814b02f21d8c8e3802900ce0c8e102823502d60c8c7888328864705ac95f832289df0e7c96d874f0156014c0b5870f0612375c78c803f07520eac78e8f210a6e3c7c0a7841f02f21d843da82c51e2a3c3c193417b82d61c3c0918127025a54cc1cf914d25b634c40bd84ef1e3a0ea478c417b9a6254cc1cf914d25b605ec09181272a8204b428a84830a6e4b0478c83ab1e420b160b2951b01ca0afc16282f90032004c0109495087615cc1bc52c182c2048c08e84f5184f0fec6134d31a29a049c09694d31bad13be28a84ee82f705ac387817b064d13be2a584ef091105ee09181272a8254cc1cf816b0e1e1454aa1854b090605ec698953f0142109467b4d318e1e34c287dc59d0d4105ee09181272a8204b4055806302d63c7c6eb91811d6e3c6c026817a9e2332ec9608ce482f700fc0a7830902f61d848cb8f0f847609141208f111e1a3c3c87d8ce4aa87048c387816b0a2a54cc1cf81272a8210a4a9f8328aa834c540b8553f8e06102c65d953d817e114aa9dc3b925b554e6014804eaa6704b438785150e9e54cc38155358c3e186c54e5533aa664bcc26b816b229a04b4093870f0a2a54d2a9bc0930142114aa9ac40b0e9e534c6eb953501ca004c01083790af6160479081df1e1554d604980a102ca114c65d8328aa6705ac055914d025a049c091870f0612145424184650a9613bc6eb8f1d005203cc027872b0ece05ec0a480e4aa6354ac2a54c27884a309aa97c1192a4f004ca9342d985120b62a96c163023154ae0b380e8aa53015c02a8eb0aa4f00841bc42538332094c0e25525a9d6072c064809f01c5548e1268282a9a70314a695521885a0d041ce551f8c5608b2a8ec25b0395546e0b280e8a153130c2848d2e8e3f1c7c85454e78e0e539aa8cc50901a212026cfc2cd1b3d545e2af83910b751f7634d84f709f60d249e740fb81f61202291c523021e45fc3ee5515859644d2a89c2e10fc954461658cdea77f09d43868328a2531bac89450fda1fa4efaa87c03b0419543638384dd0db151c6a2b9470aa17139c7c955098c5218c413e54eba27207229fcc02b01860494057810f29d6013a15cc2af073a4fe401182b9039149f620f927caa0f10641998384aa0b0ee421955038186052c08752b1829e1cf23d1c0c525611d1e015874686b31e8c1ac42a785120a9a6afc3671abd440688092ceaa03142469b51c3a3861b1aa7fc28905d60a9aa7ec62b0e1a09d433c54f786ce35e27dac0311f69539e35c94f6a8c701dca31460b8c2a182a98fc631263d496630a9258a2d30f048b44d1f8156347aa6cc50d29b1045e2898116a4bf18bca73404785d200b4023925f19e94e2e352938aa3571a948d554fb8a061c4aa7cc16f0eb953de26986d8a9eb09ac872431186221b223aec50508b2034423e875d026d53ce04f80a10c99) (q (ReplayFast.packedGroup 6 0x16c02e8f2d1e120b5475b8dd903b20acc69848578136026402d805d01a23c2416a83031d6d20f603582cf117e479404d8091113620f4068816f1bb217640f0889f12163caa17ec8a70136026417e88b51d9120de03582cf07b221548f28849106e216443082dd0986216c42b828905d646a242ec06b059e0f6442a91e510923b1441b885910c20b74261885b10ae0b5e863912505ad216e8f288610dd60a2c989806b0bb2178c2e7886510ba219c31391cb1e8a35e499f8455069a236c8d64855917e216c762889710aa472c45781ef10f9215644b888310ee07bc45743d9859e212422383d910e6220c43b885510c62164432885f10d607bc16f83d51aa5220e03591d91155215643b88cb111e239c44f885511ed21de03585d9110521ce22383d900d6232c48982cf00d61764030805d11ce227c42588f7020e05bc1ea8f8690ab07bc44043d987b2189c22391cb10aa21dc43948858c4e210a43bc06100ba226455a888510ee0f540838d0910852266030805b113a226403288c911420f5467188429193017408381ef19d6210a44cc89903de233244ec05f00ba220444c810719fa210a440c06100b6017c02e80651dd23ac41ea81071141215602d805f10c623244408065113a3364421c70b1b510f6616791cb07b2218c440889d1d890f66167844700c2017c1ec883710b2217c435885507aa07bc7a58fb701da38e21ecc2cf00b6017476283d91086242446c88cd114222140688065020e3a3a484ce3307aa2ad2458c2e505ce0b8444b88b110ed231e75f8de89093016c27f88c71092051c43185031211231e02d805d23ca04fc66a85090a16111c4634cd590c2141c484c44710bd212622392129087212442183d510990f66030805b00ba0f644848f87025a3af2489c5d910c92426030805b00ba0f6478d49038a360db4a78490186ce3ad247dc51509ae3552465c06b0bb2232a47cc4d725e523ae3c987e511b747b490e8ab49157176445542cf8132024445f82cf031122fea8a91b89147228c03548b180d647648e588a3911e177c47c488f8bb201aa302c1d903c23cfa035c06b013a00742e0891929ce0e54a13839c87af1bac286870284f718c487041f58d261a742da41f38c3e4472035c88f0b8201ac0f991b903ea1aec04d809100b6017c6cf82cd050622fc36d41f5a3721aec0f9809d01360244008801b0b8209ec1458d9f059a0a5c0fa81b7038e193497542efa3fa3c2a176cec11ef204ac79242cf8a32477a0fac5c128e107ce2e082cf237103fe0ec81e103be3f5a035c06b23de22c4035890d111e07840ec803f01360244030805b00a2017c00d8103114a03fc13d888903de3ffc81b90351dca40cc0e383ab08320ccc05482ef05da16348d940ff800a026c04c805b00ba03fc969813e8207026c04c830281ff016c02f822f0c5e18ac451406b914a21bc486888f03be07840ec809b00be006c2e0806b038e071407f92eb020607cc44481ef2a220b2c8d2903083e7027404d91d90c99040e8e5809b0122017c02e827b111207bc7a48f9c81ff23ec2ed85d711821134489406b90de03fc08181f300d646e20f9c05b00be01747c78ed702563cf2081c06100b6017477083d71f3103fe02d805d1dbe3e5c0958f4280d7181444788eb00b601742e083ab00d63b647578cd505aa041c76e88ed062a479445888db0a123c7a035c333083218240fa81ef03e600fc04c805100320174054802901fe3e6c7c88f8d020601ac39991b11b2e541a081c06100ba0fbc7ca936d0af2535c68940ff81fe040c8ba48eb807e018402d805100be017480b8edb1f26405480080a9005203fc0818419066607cc0fa9174911f027404d805f0036223c8dc8903038e23ac484890d120a22948e5888903de194471548eb920646e42e089010d761c1c8a1489d913a07bc4754e3383de22741ea88989c5738ac2c8858f200538ae82185932009388635d8d9e9b4704ac7614903911e46e42e092eb1b46026c04889031baf545413d4da3a44a472c02f8da3121a229444481ef1c66099445882cb1c69242e8e5827a9207472c4474901a47e244a47acebb1bad223e447890b120223d448289090bae240a484c6bb0b82367a480c5c911fd223e485888f1212026c04e86510136006c0e680611c56017c7108e310b1e2402484c5931211388671086091c61489604e809b0c9939f60938174921724648dc86b7013a026c048805b0022017c00d85c1059e0b3436d86fd0e0a1934141932d045e489245fc6fd045d228e45f88fa910f221c48581ef114522fe2eb8912911f223c48c85c10d6e4ce416691b8911f22fc9c985c91cfa026c00d81c71c5206ec166888ea727172447d536d803a0044467837d07aa4794476535b88ce13f273ec5c11cfa4ce638386da9cfb027404d801b0d7619440e68e7d0b2238a245fc8f50bb6175c45f844d12050dc63168370a6131a4c14b52db8c5a160a960c62b06fd4a3637286170a161f92691c02108da348ca9684f4a4c74e4c92c51d78dca184c69751818c364ce286dd0db0ad5403e8bb87ce9fdf19d4300415d82ba541a7efc401017210942294f8b830a152a690c0b9081a34827c1c54f23ad3dfe30d861d18093dce30a93fc86231abc1884f6d8c8a19e216dc1ef05b53daea24935b071e18027b4d51d260219e26d1c2cd1b45) (ReplayFast.packedGroup 6 0x29c0528427085210947508ea71d46139c09087b9093a0a861018e96824310a475384251d46139c0448120801b3aac0628e8f02a216cc74a804100aa0b0c6648ccb0eee232c90185b1236a1c643ef91b111b2124421c8ea10b2a0e241c5800d066e0cd40de82a305423a6c3458dc1102a0ea41d5804d0d8e3a9475486d7136110e624880c51d1e008400c80dd09523a9c29484e109ce3a8c673843921d923660628e8f00aa0b0c0a885b31d2a010446592030e32008446c85950b223a845158ea891b316cc74a801f01ba080c74b9271053e03a2465c423084210747538ea11d4612a4a90477781ba1ddc35e86bf01d11dde75580c51d1e05442d98e95008203240638013003e3334350855904063a5c0c782d50eee206c10281b71d26069c5b1477780aa0b0c0608777237e462c9208113084210742708ea122223a8a2d9c8a1119516b62d685b30d41232e00f81c485872fe411a801f038a2fe44658eab04920b0a465cbf9046a007c1018e9704823a740e388d911952fe674a823f848e3aac06e842b047d28ae1e08b2a941b17e43ed8ea8938f0a449cb939892173a740aa8ea71d3a054474780c501ba2426072852b06011c8e39291770e4e0e7c1e083c707963a8474f8ea5065e1c8c74b818f212e030448482511d5610842ca838692131c8c74b8ce11d3a19d439587670e4a1dcc06e8cdb257e43c418482051d22206c079814d1d1e23240b9472384961c8a149c29301925372481c25123c1226e1978421074216341c387af0e5a00bc31f8e9111363a541e488b5913e3a6244dc32f08420e842c683870f5e1cb48d88043116a3a6405881db1d26463415b8e9d04a6226c45d8e96916b0e84017863f1d220374666824d25ed18fe05780f3009d0f261c086351b82333474a85b903a23a6c749917b03f308942a4419d848607e206ecdc101ba3a5431f8ea9033a3a7474d8ce11205067631f8ea901ba3a540a4809f048a057c0b381591d1e3a9c7488055015e06741e48e99116a347406e8e95008205248cb87b51d46108c20f8eab1d420f041a092d8916b0c2466d43c981ba0ab20cec0dd1d2a18fc7548ccd033a0f2475588b51207075474c48b58cc60f2ca9b80931986228e31892ba8f57089495d4723842e4afa31fc0dd03b23a52293c2dd0e45062e0cf820281bb03746e0809f033a3aac74d87ab0a4d037604f8dc101ba44fc0e588b51d2503764518ea91b8200fc0a48093013e16342d185a90b4e3aac750842102ca057c0ac8e9d1d1e3a441248055015e345c92092031d3e46fc3f0863f0ca603740e2825303163a5c40d820504ce09fc74c40dd813233340e088b5058203744588e929147370404f81df104f3a4c74d87ab856e4512293ce9303be076c75489031d311496249927d0a4e1f7c3d5419d833a0f2675280f3121506760ce85471d2106760ce8ea9013e333474d83c91d2a0adc0e588db038a169c24c913887930284484819d1d523a6c36b89c71d4202bc0a4803f02ca3a74124815f1d1e01542d887df236a46c40b38827141a1244292839f0792228c1c34a0d809a0e22292cea71d1e052405084df25be14942738ea31aba351419d84632589271e1e184a107760e5426f83431227145424648278b1a16544138ea0833b0674485c1591d2106760798e9b033a3a92484c42302ce3a9a0cec5c10c6a027c0ec8e95056e07140e588db033a12849b148ab91560712481c0a1013e199447bc5a30c9523ae10b827e91cf059407548db838a007c07342c385863a7246ccdc10b46077c75448d7818e525246ac3c11b8223360f08ea891973a6c8c68e929193048c08c48bf829a08ec3da48bb80ae09048da423f847208fc74c8d9d1d2d22d60e88e9b056e3a52458c829216122be21b864c915706440cd829a914f0c7474d48a3865e3a7a450c2b71d35227e0ea8dc0913b076c749489b91363a4430180c51d1e05448ab8e9c9137052c6818e8e8b3f167c8ee43bd877a4b62037c06f028d22664bc8a1f18162fe45c194f9168d225e3118621156920064008f12911f07840ed8ffa910f2e945b382eb1635220e58b8ba105d62d8a43bca9710e729c41758a8290db252c93a8960822b144c08a486ba2e64b4a1bec03b06f9219e200936090cb074c7f9901d03a2396a0e9c86503b2074c70a48659fb2077c71244ef89de21946e581d71b8d21960ec81e11db113be77a84ef1ba9218ea2b947290b33ec47018e0e90af074c0ec8e1e904700cc411434b8d3a0a54146828f069600f401246059bbe18146f781d51e8d181630281d71bb503fe702885901fe215c702885901fe384a430c861145613045064861897612dc505485f81e2370a42ecb0516aa0bac5cb485b96ae2c341758b9a90b338140ee81df03a6388a42bc1d71c2121565bf82e505ba278a099c1332495213617182e5138d212e3de8374909314242858bfa90770f540328f0487b31cc410942fd80b6017486142cf88ae12d423e406b859e20ec17e806b2396177c1ec483d8c5a240a41dc2fd114520de22c80d108f90f6602d805d027e21b44438ec485fb0b3c02d805d027e0b3c1ec884900d64c4c42a885d106e20f417e85d91096472c42681ef10750bf641e806b059e22fc17e88b123ca1a8c02d805d02de215c42c8dc30bb2178c2e781e111aa22ec46b831323964cfc4754859859e)))) (q (q (ReplayFast.packedGroup 6 0x1d022cfc6530d5e2c4414586ad18be18d479a94f318ee184c4d1859f17ae19b41658b9d04d6196440388190d9a130c8a68c3c8cdb23cc336825b089d19b635486af162223cc39f82c88b3f268c26286130d5631cc3578b110d5a317c31a86cd103a1c7432c859f059609ac5ce459f84c20a2c33694b32336167c431466d9346168c320c04d1cb5169e28485a68b3f12642cf460d8a12283a2d3c0d10f89167621284011a8914a637e8324893b09d419244398c5618c4229443788be3b2a20ac28f1ac10fde173862507ed0f76309860c879318bc2c443bd88ae0d54283847a870f004c9e14337835e0a6a161c6ff0dfa1054156c0b900f10a8e34e868f059106fe12e9188820302dc01b807d2382147c90f8d4304fd0376059849c818309346eb920e801b040405f8e990182003406e88a101c5048619c839482030404060812104b63aac0808dc1037e076c74981e11d523a6c1e083cb078e3a847528e9f113610da0dfc1011b8223340808ccd037e3a842d4876919ce0d1415192fd27c60abc74d42a3913a3702150d3dd0bf906fe6e081bf0202076c74984371d3506fe090825b1d56026c08085a70b3a06fc6e0800d01ba33340ed8e931d3608fc74f889b066e3a9211fc295116104860808dc103b6209a080ce9901ba14a47548101084e08fc74a81210cea0f0416191692a1209f46e08ccd03a23a4c6b681b10c0108fe12685a924d104862948ea90cea040421383c1055a3aac06e8d571d2e090c161916907de0a8438c83ff08163a8c74f841d0c120cc41ee87bb0fc21902080c2a10a523aa46668ea102020ab433a8eab024208fc22982c305460f241f784211b82092c74b871907fe102c7518e9f0c120e941ee8d85070d0a8e199832f1d460fb474f423f878e3a7c1978dc1078e3a7c01783cb1d4a0e7c21083870f5e1cb415141f988a60b0c3188d24824314a475486750242548c74a41218a523aa433a81011d42370411f8ea307da3a7c1d28ea10a523aa40808675047e3a8c1f68e9f065e0ab475584210542370401f8387236204840fc82831d3a3a4412580af07790fb61e3824787f6114a0fcc5291d5219d46e08ccd03a209f40fc8e92847f3a8429482ad1d561084754867505423704199823f015e3a4412383870f4e46fc141827d0496081474b818f0339091e6e083a90a8e3a9211fc0590a520ab475582471d42108475486751b8200fc090828304fa092c102890b1d2e480c304818f1059063612588ea82033a842948ea90146063466d852907da3a546e088a71d2202bc20b80a3013a00fc00680dd055a0404212823f1d563a9c751814f00b246d48d88d97233d0fb61f687011142094c907823087db14a405191f71d51063629480a31d5233340c6827f299a19b41f6418d8a52105c0518ea91b8200fc00680dd040a19cc33692d50436089474b8e9300ae063474d90f1062a3a440a38e9d015e053412092030ef2206c21c46738a52028c7548ccd0ce51c6666683ec8ce71c0c339828307db339474d42a18e323a542c685291d520fb43328eab0b2a3a841508d910cea45a4874842704fa0b0c68546658cca51621f6c5291d5219d438c8e950b1a14a475483ed198609fc75580a30b2a3a8466b82a10bf636448b482c30c5a1052150c52905410a8e31f82a287db1c6474a852904de163475480dd055a3aac2ca8ea1084e0fb41e0801d072d1c662c685291d5209348d191a7260219d466d827f046218bc2fd8a0d079644c22d9d511260114a66e081d903be3a547498e9b056e483a24ec23d236910e608c8e8e886f030415b92fc877b3a5c0a688ba866f039407184990946521a156c3bd1b820cdc74c8ea90856198c156809511ed0ef619b8e991d5210ac06e80c104b6168c934438986720ef219bcea90cc610ac66680bf04a20cdc1c4845305860f2674d80bf19b63394318827e8713168c74a8dc1073e0f2c1e38ea51d3e00bc74d92451d2202bc31f872303a23a4a19bcea90cc60cd621590ee8587145c22942a3914e3a420fdc3ab1b75044e05f89028183227c74a4049819603342d6400d801a0124755825b1d2a094445a4049854600340628e8f00aa032406382c3199a0cd474c824d1d2a03040248dc103b23aa408991071d41044e74a80410842490405783c91d210126060800d066a3a641268e9500820314747824f1d3a092c74b82d50546015416188cb2482044c75085951b8201244a84113801a0cd474c824d1d2a0314747824f1d3a092c74b82d5014600841cb83c11d5216445b340c1818a3a3c00683351d32093c74e824b1d2e0b541268e95031e0a8c05182c3018200848df917f03f6044c30484e11aba3a8a19ac89f1d2a370400f80c7019233340f08ea91d360adc0e485a721f50a8e00680a3018a3a3c00c814b02a23a4474e918f04b237041568e9885430f04754400d801a3a742d98e95113e3a646e0812183b23a6c6708ea8801b031474780c1003e0034090918b054610dc2188ea71d4649e416a82a0854700342d98e950192031c66682a30b3e3aa40ec8dc08547003400c80dd014a114432741218042031c064800d018a3a3c0a88055058616cc74a8041024216c400c80dd082e02941518ea7020222d2151cccd083e3a8405f85ab24f6235474c41218032037405391e0801b031474781510032007c06e8eab001a) (ReplayFast.packedGroup 6 0x37fa785c6a50c36131a784c2eb198e3962782cec31f0239620bdc6a51ee504de8918136802300440bd4ef58bd24a6a772c4c3098a282a76fca39097e286276ec61d0c363072115c1c7234e09341154d3d9a7a160a6fbc54b02b237da69ecd3d0366162a76cc05509ce106ca044ed782560002760cec1140d37de6fb81890a95335e2cd8cd69d970bac4154ec9993e09ac5d64ec5850608aa761c2eb05b13b0617589de9d7f08ac8d380fe815b02b41f449a7934e26a430a89b4934f186c30989a692fb25e430d897c848b0914120900083171a4c34c869f031513ee47584fa9d7b032c08f4ebb8d5e2c3275ac51b196d1ad635a8b209d63000c2db42c182960b026e0c61f27a9367e2878d9e9a4718846e041bf817a06fa41bc501106d26c60a589b087db10941f643e387c6348a755c6191e2139f600f8e7c800305440004ea983aa464a6e3c5151b8d36a63878da8914f1c344534ea78c6244a21c2c62707093a9610c93b6998b02fc6624ea38a36506a750c0a92a713a7e13a951e9d3b1af4a8b4e9b892649f274cc1252a05356e2668d5a84ef143c13b4e9780a654a221ac15f22a9066634686950c8e16ec21a86eb222206640164d29a27a4c5437d805d004252d48c78147049e34a20c9c1931fd53a5631594bc9d271a9c99d4e9185c6490a747c615271139f600994909c6b187c9f049998dd649824b3c967133138ce1489398858f0ce41a1848c858302ac73e4101844604020e6c02100460b0407180e7013e0e440e642c185820b1c6774179841205e2123c425048d38c60aa920099971c246654e2b84b2072a711c339230d385690d856e9c234ca43664e058fc6475416c42a78d660a9a701c40919c937a66ff835127f5377e2f7923c9bb74c0c9c092289bb3187432b48af8ab249fc2da825b115d068e0e081a29baf0a1c4084dc789b21222658c70f1962352a6e1d0ff0d913706283937a8b4f1a9c2d34dbb81a2470a6d4c5191f15367e9828c2704ed367625f93c4837f10ac0df4d9985ca53d26cbc2e50e251c86363872123d536163758461271e27ea24ec70d093914c664b8c9f0c6e327208ac531022935be17380650a16435c10a4d558d4a1a9c5e04d438ac2080a68ecc370986266a684cc2719fd11162e6844499fb093c13f80931b6133ae80082d52021338617f904899ab0b3466f4ccd8af617ea665c2d119951d6e08382e102de0bac09b875b05b1332e14b86930db9332626c910e998309ac8284bf98a9e1de2592c28b27e528363748289102127862ea85d317e5270e07788ee936303b49fc49518b465472485c3651d71240e48189c505ba270a481c2e305be278247bc6a71add23ae08c811f02c613d23e8ccef07291f3e04a8cc086e3007c01193c106e20dea05ac0b500fd131e3749512870b17cc2c24089898e1f3c3e891770eca0e14046808902e923663d38727070a022402748d585d62dfa466c0c30e8d0f6e20d83da919700dc0a243dd83de0f7223fc35508fd22ee14588b5a0b65072453c62b1be5228669e81b10791227e0d89476913b33bc1cc489b8bb22f8242bc1b1105b1c04a4494a8904f2c9436d481b88de11b48714807a91652d435048038c36457a3f0c01f002606da3efc6e905c234ba1a4c34907d51f1628d93fe8f7718a438590d28f731ee48178ffd03a23a323dcc8571c62077c7f047b385d605bc18847af8bbe47c4135922e8b0f47242c3477986aa4b3a3b4c69f27b51a0e34190dc8e5b15642f488028ce705bc935459f8cfe19ec28487c4832f167c3578b110516065c14d41e78bb2069c31182650ad24aac3f8879b0ee248a407981e8832f1aa43568c5f0d5e2c443558c7303ce31bc4d181a50cfa1b142ec87690f5e065c7b585bf0bda0e045eb84c5009a19cc1a987790e5919ce3bb856a832f23cc4d18c6f0bb20a2c33981a50d361a540cb8c770c2a1ecc0268bd701be22c49559211098630f23d9cc6f034a176463b929d0fe21dc430a819711e607a43d98bd70bda31e406f8267004a06bc56447b398de17640d284c525551ebe2ec94490b721a6c1c0838f18ee2f5c94e84c5009a1cb43bbc7ef0f660ed23b4c6ad18be1abc58886ab18e623cc4d18c6f0bb206940dc81c318ee4a743f8877103ca01345eb80e1089d19ce0d2855f07224f8c33985bf000a17040dc8c77253a4bfc0f246738abe0e442da41e78d5631cc3578b110d5a317c35487690372268c33985c10bca17a463c8bd7098a0134366881d0ede079c0f2826b034a54445ce46738ab2268c47985b51e1a0e3c5648bd70bc61314026867318f2099c366922d03cd19ce3a086728ed31aac63985590d5a317c35485bf28920e041c8838f0b822f5c3bb8769069a268c262804d252e1b323b4c6ab18e6179463c8bd70d5e2c443568c5f0d8a41bc3b486112a224fc45ce47778d5631cc2f28c790b8223cc2bf877721c51da625f87690ef3117c61e4777834a1ab462f846b16ba31dc30987690d9a205c0d8877b1592099c7884769896212fc6d28c3c8e5b0d341a98c3d09963692391c38f24fd167e2cf87230bbe31e2391c59f0bc619b62268bd68b3f1abc58888f30d5631cc3568c5f0b3e31e463b89a3229a30f426186cd102e1fa4336867318de496492d835517ae1c662218c128ce70a2c2ac93f326cd19b663b8d9909a22f5c92d8c6f0bca)) (q (ReplayFast.packedGroup 6 0x2fb42ec85510d8e465440b8bbd102218a422c912917ad0b6646a8afb06220b6223bc4b1016f02dc9794311968625cc23b84bd062111de14491a88623453c5e642d995f604a45a18be1178e2dfc38582dd224a2fb430a82d90bb2457a16cc5010a0e2f5c5de86eb195d04a65f9857315f61abc5788b430d0e11dc892812917c22fc450c89730c363cb48d984ff0a16141440b8bbd17ae1fdc3878461229a3a9c5e68aa717da12f4a0881ef034a34b492983cd09f504a657d8af116861a1c46a896b0252205c8d941298f160b645f88a1916fe3c2c094831095e315cc23b8af10a3a453c0c28db702812bc657d84770d0e2d0c28e88d515e212c457bc0b709112bc6357851d0d8e205c3c582d901fa05040b5932116fd1a1e3438af093c31c3c8fd468788ee482428e8afb0d5e2d0c5f089e105be2a9c89c834d22b22fb22e9c60101fd11de5f9857308ee174c8de912517c22bec5f88bc714321abc30d950088ef15cc343847715ee11dc5a185d30d0e2bec5e38b7f096a46cc5e6881729b21e2c76144779686174c6aa8be117e2186c8928afb178e1abc3638d37102e11dc5f645d38ba62fca57bc4b11b5214ac4b345d38d0e2d0c8de82df05ba2f845f88bc716fe2a9c2e98bbd0e1e3a9a343cbf30ae61a1c8de8afb0d5e355457b8be08d0f1a1c578cb4305c22862343c57317e61a1c8de8af095ef44945f88bc717ae1b1c30d850124292bc657886af0d8e2bdc5e38d55224a2fc48ba8bd695ef205c3eb87c3224a2f045e7850108b24b0c99a8bb3069a464c5ee4af19aaa449457c8af715e24cda658c18523de32c46d4468797e61a1c8ded451178d1a1e5f08b4317ae2f1c8d9881705be1bcc37886871a4611641a68bbd102e1f5c55391938a3e464a306c60d23fa282a4f0cbe113c22fc28d9c6c90d5e2bea578caf10a022bd25d9c819102e35548928bb30fca46b45df8fe5175d2f768d9953517b93c568de8f1517b947f62848505177d23568fe8aeb23fa235459151fd96860bac57d419f833e08028fbccef221146fea05930297b300ec85f47d58b9e2f62275c7d509d52f7e34f8da4976314142858bb09677140c504496b90aa2cec5ef8b79142225ac3d98af6a27312347f9846508c606bc0d480249e2b46f43098bda8b4707d414c45998b46166478a4bb3a27246fc5d95103a20605128f6c1a9217d478628e903705de4bcc01d925c97972f7c4b584bd17952f265ea8969097a2f22761c0fd1d85477e0e086012759149e0f7852682b705840ad40b78d3e503a03fc0b700fd19660d3930304ca1fc43b88658a3bb0b940b78312a38701d411851bf8c42186c5dc51bd8c2a186c5f4484d909a27cc1738a84a367188c30d8aa2a35b14042838bb0a34b0d5450450338fde1f2481951a38a12141c504519f856a546a23bc55124c611dc50645d38ba61bcc1aa91950cfa19fc91192faa32f0a2c3e851959a464aca8a1c4c32285464e03b9463028a0f349d551898c461854550460d8a0218327c6cf8d2539461e3188077046145d62809336a2bf1abc7965157a606069c1328f8d9f1a1fc28aac1a519a9450e6919332a27f02e422951398c3a18845ee51258dca2fb2891c4b11acd44765e6911b897a25ca887cbc528462f7a1dec77926920ef2881d4e5028d37661af87868d0302ec95c45dda68217743408dd891af235c072510185a20a7287fc70921f71b74878c6930531435e33d868523853e963428fa4a18706c43179232a17710e413f50b18c5a1b8a84bc6211fc9424e38791bca087187497c4ff39fe60a6a81fc29b0d3e4a4a81bc29b0d3e1222818d031053540d626180d11e2105f622c85a682ef05f404281768b7b17242de5033896e4a1a818c69f25e5358e2878d62a00b1c2c9105003a236136434892f29fff216409684ee9fd718dc6e045cb8b963faa7fdc4e1021d3fce34f848c865f01f409f416d82da0cba7f5c6ab0c2618dc6e14fe58dce53ea7f0c0771f3318c4119471f896a1c7c2848f989faf18842a791009f63053c0ba4fa9a19e4a4a7cec6b70db93e6e72292a31c913e6625a928698ff076c7164be59f3231fc2ed8be49f3317442e48bde83eb1a7434986990d3e16ec9fb81f49f2f00ec67c418b84aa062a4ebca5f05ce275a7cacfe50dae3fb27c8c0cd27851fce7b481bb1c5d19662e490ba8caf11143f986588c7318e432b42ef8a3a123a167c50901a20b3a176c2ed05dd3d8e7e58fa9024a3d8a7c7c05d26390bb6176812d024a3ab2000c12700013e363bf8eaa8ae715cc2ec92e70bc62f722b9cf8d0ae62fba7c6c5d725cd13b68ca802c868f13b421783469983177c6604f8ba5322b8256fc26504d62b7a7c3c6a50d4e311275dc6ad1d753e0602b805300b23ba27bcc4d71ee714542474f6ba17e1232197c32f1e9138769f18e1c9e93010c21091b29e871bac350846f88de11b40124049871a01240124f3f8a1a1c1c2958df69e7b18848814985896a2612796c6a3242d330e2f492ea982b017c9874bfb976a2fec1a98c148ccb19d405f8cc3085607e43324ec19d8227c2795d09d207e18248494cdd8a16141c5054165813e024c0b2815919ba45b2792c13f028e144c8324f13a26a0bfa1f1cebd0a220f8ca454ecd815e02a47664d3d8c5e17cc69e925f24993c46283835526d21de26ffc6930d3a16da2e3c5c70a9e) (q (ReplayFast.packedGroup 6 0x2b9634f8f1c94c3527c8758a9694bf298417182dd14bd298657282df14c127de4fb8a390a0e28a24fbc5090a16300a4fac9f70a12141c4fa4e31969a07bc6144b13884638c2536cb1314d218545364b138c32188c589523f8c32321a8fec28d053547169e990caa3670d545c54fd38dca295a391c6bd0e450e4e1c98fd2a34f06c48c4d4a51dc54616916822c97b7028c0e24bb7835a42fa44dc37306c200923b4c51d265640dc244846521c50e4e2f191850726226c024876895432edc54c861715412ede30c8625176d2a768c48a9d0c322f6a65ac6311969329e05c8b808ed31c2c28a85c10c4e4d9c9c881ad0e06329c346914d0ed1468e3888328948329042818a1e98171414605519785a6537a1c9c39324f146162ef8bf09edb3db416e82e314fd3db654982df16652fa6a798306954729bc17389dc944b28945f486191545307e41794ca944b184c30f8aa08e3f14242838a2487270e4c2f18bc68727012444d8393183e4e441a686c528a6178c38f4c1fa6ce06b49c8803b00d615642e086bd183e47f417f8e810d4211ac45843938bc62f1c44d85e327220d34362945307261c7e5e6871f14313576a9d85b887271704024889b0c4e4d9c38681ad194e4e4401d855900d61af474e8393183e3d0c8718d5d08d61a843a882f31b77075c3034d478a1a13ea653d20f1eda071262ec2dd05c629e216bc1ef05ad2c3e2808b0e8727190c1c985b8983f01ac2e081f50722522a607c5151ed52f8e2bc923e838f469c0e34ad38b9e31221c3c5cf070d206e01b81468ed3156493f833927590e1e1c392608383173c0e08c8f0c2e3082322c36d25b515764cc855d238901e604b807888f718bc692447199fe4d846dd43878c26187c56942fb936a186449f41c18c26187460f41098dca326a024c2fb22ea012408488fb17c504268ba82fb009245342ac851500d6170408486f905163d1423187692346070492d4109a2ea156435f806b0b8253dca7686450b064eb4a41836d038246cc084925480930bec931828b05f645d4362806b0b823c3423d86110df21c043168f45181e49d492d81c1053606d440d93a718ba11c402483872a2a240c2ef944518aa497450e8d2e98bb070c975843d0c99303e2e0855900d6465c5928ca7230911ee2ef917505f649ec2e0929b036a06b493a85590b061afc99f828b00d63d0c1a68c5505f6511462e925d1a8e4b0c23d8507181d49ee17d92798bbe178c5f852758d7e17041c792eb24fe10f49d4525b8ab21afc92d85b6a4bb12d4261925c915f4f2c1e2929b0e021bf49e5854b077222ba935c62f28d549a62e08586849b027c049827e838f071c126822ca4c7177c2e78c94a4c3323c30c8ad497c7178c36292e90b9e2f8a92ec5df132d496e35f94f311ad04261f58108a32f5444a3651858d7e465c8c252558ab20dcc8d15185a5d649fc0e1864ca2e71c440164ca7884e10ac97542fb889a0bea322c373194d0bee8ba82fb0c8a3f4a653c5c1255d191621f84510c4e1704a76806b0d7e4e449b385590076191405280e1072a4eb497581c10cd242fc8d18711100d0bee17d917503620bec8ba85c10c4e2b16a52858485f745d47e9806b0b821afc9c893670076329c010833d06720cec93f92eb1176190c016871122e6461456282fb2841329e2ac85c1088e329a8d4d1a900594916a6988c6a487071ca3e939a8c8b1afc32281c30b6d329e313928f194e161291fc4830d4148b65c0822ea4471b0422f91bc9f7b395c7aa80ed1f79487e871855b16494876a7e81bf09393f4e2f194969e17141c6974a218a0e2882546ca8d05be2cb2597ca8f05be2cba539c3d51fa5240e4818f0b05c20b9c53952178046005c0db521395ae0b7c5b3411588ce04520fec02303f91f562ec85e30fa919e638685290cf1480e6b1952f25bd480659594a0a3fb190c1c985b4a3f751d4686935aa3db0cdc8f651bd8d421bec24451b38dd6118435051a985e61c428d1d0bf293511c61c684710b5945d644d9129889a2eca88dc28b056a0a62084c10900593c9628e8f198d361222785c2e51205226e2f1889a9d87004c0388f248b3f0b942cf4a2da51a3f9451646ff8e021bfc33c4ea7898a2f3268ecd1d096a12f44c74e15884e1f422cfc0d10b3d2ece2ec8bb285d31ba41744dbb8a5649526b7c6251add169e22b85a699bb14242808a40995f0704a6b4bdd88de22ea5e7c6e5190d2f0617d80a49767177c6454bb185ca37c259dc469283d223e74394e1111e48648334af997622cec5074af1a34633745d74a0d898636ea4b5c3551c291c860948bf28d0f0d34188c4cb1ab10b66375850d1a4904a657d812906220b643438721223625aa390d14d0e422f845e68a0d1ace2f5a506ca0d16851c865a18be10d5e132c5e68a0d17ae229c55387210fd22fb42ec8f18941b1abc351845d0e4228342a88bec8d0f2f1c5f0945114322f1c35787210a121f0c4b9883701a22f5c24086eb06aa1a1a390c8170bb21b1a343c7bb17790c4616c812915f621545f08a190d5e44942238bbd0c42142c2ec8f2c85d30b7c9c542d985b204a41888afb16862f844b98bed0e420ba434384bd12d745345e64721830a27849df8261154e069c2ec8f8c8d0f0a24357914f179a1764390431185b204a457d86af16862f845e3828912e6130c38686a3224a) (ReplayFast.packedGroup 6 0x189c55649e986c2522a4e6c2d70d8a514c16b86270d8a0b4c0e0893d8be6361c6a648998be6514a16bc6af0382430c363881710421e2c3cd8a8d11322e8449e8a7913d20b5c4e64a798dda05bc9148a7891332a340e086c521861b94169862b0e162ab45968ab709fe143428b915f0c2e226255bc62b0e060bfc4418d7c955b466c4214a8d83821abc36290c30d8e205c3c582d3218e435c864919b151a1b940e08d4d0f7618448af8b4705ae2adc2838aaca1af1b14865c2d323364b42864c29d1f2e3ea2863cba121871abc36282d303821b1c40b87e903824a740d2829ca15b070436286af0d8e205c3f4929d21530694a364a4981a2142486b8df09447288c524509b8c32184c5494b938a0a140c5144b8f96da0b5c5704b2795122e4c5c783dd164d367e8af8d9f148124f649e92a7129d36de0748db729593ef607481591e0b3dc474380ed1fa90cbe0748db7012605641974d3d81d205647de4415a396105469e48a185ca0b8c4e0489fa4a622841e4869d066d162e8e5862f29da162c1b9889e95771a7c55d41298d8a04a25f2c2dd1e091f563ea8be49e7f134c79f46b58d5a1ad20bcc0a902f11a0e33d868286e3006c1b84b3196620e1e9048386a06f482492a47238bd21c8a3b4d2090ed13e1e28e90369cfb008473e47b38d463e1a1a5c69f069511fe310847e8ddb0b743d943f78a160fda291c1530a451a0e376868286e300541b848cd81e2233245fc0b3117d149620f85248e8f03c43a34857a396215a450d1cb1141420ea6f829c9f4b54dc0744f91a30e50fca3149eb9062039a4e7c9cf05ce0b7c4f54a7d85c227024e7ca7d05c2273a7bdc91f05ce24da598d20929112a467b58a9105be2cc27b5c2e305ba29f24acc4c512b128067b58a9105ce28027b5c2e305ca273a5c3cb8705ba2d2278eca3316620b845004f0b85ba2d52519c2e505ba27aa511c1c1144646545194ea38c56210a749c3a51d193a2e84d90ad074a3a2a6d1d0831cce0e9483e4da192f6142c4974a57838226e452b8b1d174e1ecc5b5480f866e203a6a7c3750dca50cc5e793871b4111de362847692b312e44ac4d319602142c4ef4bfd86260c3c5fe886c991f257c5c990a914053086904903f06b60a6a60fca4d0a0a31ba60ccc470a122932606c1a5272a15ba5fec16f1d812b1634f8ea315752b0601083911e392aee9aa948a90273ebc7b88fd510263a1a551d499061d290e5518a430a06288a551c5050a1630321b4c36913a342fc47c49979d763cb20e0d175038218bc2e0839383622b120e0d27b24c60e4c8ba8bfd0b82265c0e042cf96da0b7c57041c18bbe01241c99175038249ec2e08aa311f6317455d925d218e205c3e18c19127e27441678ac0983349ec0e082e714b5302e0d68f6a97fb45d402485c10d8a0b4c861927b0382177c7b64bf78e021be47c886a097eb0d348c94abb946a0b9c55d4bb7976e27a41738a78976f0b7c17089cc965b2edc4f482e516592ede16e82e113f9167e351859f21512c6628a8d4e962b30742858a4c95a713445fb41c18bbe070252ac1ad23f9293e39190c9279127b66288b55172e4a9c55f49b592ea12f45fa498585120b6a1c3d03f252606d45db41c183820e1c1c980490d8a02de26b851d016e40dc9798f790e1e0614a658697183e1c0c03784128dc7008407341158a5604520e0d27b038227b493d8da309860e4c2208c0b0dca49ec58a86af1f123c2c60c438d90360a161118284838301241c981c10d8a1cb41c686e3281d22ae616850718a91b8e1c385c10726265c0e0d27b15a62614372927b16322ff435784c30726012403585c10d8a0704697850711560d9496d890b0c5a1a542ad86e3232d265e0c2872d1e1a4cfca1d498b80460d0c86548ab8b9e30821c3cf7b11560e1a4c2d27b0b9e323a455c39306ce49a40da806b0e3f06b485f9210870f3dec0e0927b07260124a218387126228d452a8a4f09861b9499f871f1a5d0e1e024927b28863dec0e088ab070e2b4c28484c301a242a47d2912a870f3dec0e0927b072601242e0933f13160e1c4c2498ba4f61c7c02494431a6122ae7bd81c124f60e4c02485c1136a262c5fe86e50a123a4c4cb83878e464f2412d88aa838349ec1c985c1245a07041c381b1121548b699f8f0d15613e967d288169833176460c4f7ba4f617646454d9f8a56367a73cc0e708ca4bca6d1c5d9135127b62ec8c4293bb277452a89d114064a9c4f6438d80d617041c6472d836a1cb2698c1091a5d302e93d85d919050e360fa838d2915293e2ef8a4e948329042858c0a986730b42858a5a97fb173c4d74bf788ce14ac9b94985930a30cc2618996944314145fb4849a4c221245104b8d971a28cc2838a22971b14242858bfc8e3f1c7c5c64c5da7921c8c12d81f6949f173c5274b1980922c6258ac0490bb22c52584cb09097a251a585cb0b097a252258cc5cf16313106495850b12f12e365ff850b14692cbe315922d1d3d29ee59782e305ba29ea5a7cd311cf2368c7bd4b0f961e2c0a5a3cb4f0a0e2d1a546cc5d15192ade5818c41156e4a9c5c6527b889a0e4a93ccc47098626b293acc4b098626ca930c8491461496e1738a82a3e7008c00b91f29a1b34346cd52559f520a641adc36906b6522a875cb010a0e2c1208bcb8b05d62d3208ac115022e038a78ec469288d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c188834d24b226b2067c0f9065e0b5c357800f03821b1406782fb05ca0edc4c984b917950ede37284b10d8a18548ac8f2d069a14149828bc909722642067c32f019e26b207cc32f0d5e07044ad80f9065e003c4ac80cf12a90cbe197800f098613145e381c1001e0edc0cd832f09860b5c4f286af0d92205c35182e5251a110460143b7865e0aa4007432f801e12c4197838b836240c2197c00f098a04a435781c1065e1b2440b87e90d460e2c172928d076e0c44656834d24b230721dbc00f097a3184067c1c10d5e1b1430a8551019e4374143943087171abc0e0832f0d92205c3f4800f033612f416b86e509620e2c4f38311195a0d349b592591b3d0e2e35781c10d92205c3f482d707161bc400784bd05ae1abc0e08a3b0aa221cc86e432f801e1314197830f16fd0cbe00784c50252070435782d7001e12f419786c9102e1fa435183b7251a110c1888cad069a49645c14443801e12f435781c11732033c1448b28876f070419786c9102e1fa41708b2907170c441a6925916590cbe4fc80f913f90c3e0d88367113d0bee49384b912410b5e362948105ae1b1400784b104da0bec09484bf131d0bee16b86af03821b2440b86c5001e12c413686e50d4611344d3898f135a15448ac82fb08ea375a17dc6af0d8a1544a1890dc85af0b5c0e0800f0336130c36284b104da2d5216bc9610d8a003c258826d0553130c5cb426d8a3a2bda0cdc6af0d9220543c0828905d60aa207cc68722b1033e36488170dca1a8c2a8915910220d344e6400f801e033c58e40d38dd6143432440cf801e26e406980cf001e28cc52b40d383821abc36388210f36003c36282d3019e03e40698f6b033609b2069c0f9019e070435786c710421e6c0078f6b01a609b6a4c93bd0b2e0c3a069c1c10d8a0b4c00786af0d8e205c410879b019e03e4069862905fe35343c48d7c81a7034c13682d715964ef41758b5e85af348c5578b4905d64ef2136cab9277a0bac5a840f98d8a520400780cf21ae03e40e086af0d8e20843cd8c9b04d62a8a07cd0d7001e033c0e086af0d8e1b1416986f101f20b5c17d800f04da1bcc37888170382495c220812884db1bc413642d78d8a0b4c00790d70de203e406782d705f74fc464142d7801e070435786c7102e0b5c6918b8685af003c37880cf04db4fc462640f9838203e20cdc62723363532069ca872191033e5d3800f801e252c0e0819b0d9a20843cd80cf01a609949de91dd1d81034e0e0800f01a6033c0cd88a1138221dc339416d836a302a067c0d3001e1b1416981c103361b34410879b04da09f40b680cf04ca48a472080ed1e99033e537826b1982172c53585e9019e298a0b6c1c104da1b34410879b219205b49de8131110505b613e81c10d9a20843cd881d0e3a205c3f486c510ea29bc5348a6704d6330492c92672302172c82786010786297c31d816d209909b6362826d0c3229b430b812f14c909b60e086c504da189c49e945284db1b940e090c914e20b8c0989335161e2c0c37585070f762bfa0cdc00f15dd04c630c8f2881a71b14a4080d2825f110ca2940d38382003c06940f98d8a40dc09486010c81034e36282d30d9a205c3f4829d034a4a7458b400f8dca1b1416981c10d461abc363882110321e6c16b800f01f2034c13e89610262184c49a82e51b2e09ac09783128263070435786c710421e6c498893f05f60994914812f224103e600781c10d5e1b1c410879b04da03e4069826b12062ff207cc26d0c26003c53c81c10d5e1b1c40b878b01a603e44818a07149227b207cc6af0d8e207c3a5819b140e38d407c412f82623d3207cc6af150a013407b80f9025e04c48eb426d801e0b5c0e086af0d8e20843cd88170f16034c13681c113ba05bc376922914fd09b600782d701a61ffc53c81c10d5e1b1c40f874b102e1e2c3728a0321362a4c647819b16f6013407b80f9024a2614599419b8a2a135c4808e78801f066c240800f12c1066e00782d71379003e0078481001e0b5c5c780d3968e29e2007ca8d14f20b5c0e086af0d8e207438e87f5102e1b14169826d04fa426c5d58445065e066c1db800f04ce2dfc067c04d1c81003e24886e50d8a0b4c3518879151221ec43e8a85210618e40268021002e0cb41c881152336394c5458b3b0716116436582870f4e034c06788110aae003a1dbc27d0bfe2a3c1339050833713440cd904f04ce2a3a197c6c5076e0cbc26f8d3c865f1cb499f832e876f22b4371908284db29e40e086af0d8e20743d886c505a6472c6b89083069a0d741db416d84da05b4189419b8bd21c8c527819b035a50b25a3c6c529012ade0d8829c955b36cc340cfe10d02461a546ca790d8a0b4c54343b796fe01341db4a879f5248241b0908294f329e424090c305ae322a53cd0ad1741273622a921092af08c43c8823290e70694362946c8903184c9f842d783821abc36388210f361b1416b89cd290212044ab82e510e6250c1328bfc90e70b9435786c710421e6c0b78673245221ca4abc1c10d5e1b1c40b878b12ae4a9c4f849578d8a52044ea44818d8a0b5c4e6948103821abc3728a0714f2240c240893712ae1864a80448183821abc36388170f861b1416b89cd290211345038a7909021864372890303821abca808b9689032a14544850901a212041a78447150d29e636282d305ae) (ReplayFast.packedGroup 6 0x22844f289670ed6210451786270c52197c337829906ea19e434f86930516000c3908dff121528be06089851142279451748a189be0b444504985908203044c28a5514b3259c3b58a578cd6152252ac70d05a243ea516c985018221043158a2d145f259c3b58548945b2104315898501821c3416886dd0d1a15224c2c547018321044c280c10e1a2922060ca3b130a0b444b384df2a2a030400b803b036a09e6900872081832614420827504f203048e08a3b05a2137c4b3876b052a545465d8a2d1caa1b0c51794a112e649147de8a4fa4f6285a516c6690b7228b46ae8b2b0d1e4a3c8f94a3b930a21043868a3b1493467c1944a3b8cea2102519d1d9243928be2048ce8945b19a470a85b89443111c33792bb0dd64e141794a1b8efa0bca501c40906e927e6055917084173f6476d820b200127b61fe936493cf413482583a51c81279616890f893bb4e7c69b49dba82e0dea4e6d20f228e0c92485ce552941182630490b890832104362896709be545448549cb8e1e152c49e953708520ca48a484529383231ca608921124a0d3c49149bb9a2a075481283a5204d265e1279537060d264e1158f2b074a21d24c8d2e917dd261689a89ea92f333bc88287d0902309745f4431b8636204242bce3b1d12182473f484f9c6e39cc3048e6c8ae300ec14e422b9d0638fc3048e8c82db210442b816d0ae208aa332d091254915c625882cb1cf1121e387831d2a7e0e66214854a872b0b2c28a870f0c020db42bd8d251be64e8c01682bda29622f4229422b845612c428a870f23361c0c15e83951b4a1a7c2318465052e438c59585732122396a1cad53b0ae215cc7c28e5a8457213c25d88e082db210442b8515090e0e64115816d1fe5063607f8e2b065105b6224870f0a2a05b43a0870305960e54247848d0a8e118c23285332272438c0c64449859646e20c6c63307de11241ff8411031914ce34d86912389063697e8533031a344c79588750a623a4a299c60510b213bc29985310c8e0134746422b87323484332822b06c20dcc43d422b859654ec28a870f0ae61d04381840b0c6629d411581f5053508ae1158ebf1a2614c43dc4665984e1454332836d0b0206c449e91731a49199601d85150e1e15cc3a08703081618cc53a8011044a42fc24485470652463406cc85901b213ba1ccc2cb0c0219941cc8959a4a6039a49ec0bf19e10e6628a857d091a1a5c6924395891a0b1c348869b07320e549d680a3228905b6035857302da49a2493ce0f01b2375243ad0af21461824820466586c20dcc2bf887a890f1454387919b0e06199459584272a76118c243854706560c9c05f824f217519968cd82bd0e1e145438186652942151c1958327017e093c13f8443043607e42b9903d0856109483986091cb919968cd82bd0e1e14543818d210ae215cc83a8ef90a8e03647df45718b020d841b9829719be46e4a4542bd8e1e145438185ff0c0221d4858857d0ae2151c14b832b064e1a7c349866522d20af2136c35f04d921ee16591b928ed215e168870910ae12c443d86dc90e74bb45f8485785a213646c18872908312cc42084df10ae249c5e28971142e034426f8f5490af210426f8857124f0b2c485c70f01d2546c04f8093014205fc194876b03f209fa42bc8571082137c4858a55156e0804a49903a92171784a204857908226ec52c8c6718a6034442b484185a22102480c1a71f1922f605191d0915b0b4438491bb09ba44c44f548a1a1e248e243ec34f07f121ee346887290f32e9c4238c9c90eb15f42bd8bdf052d21ce16887090dba1adc34890f90a2a3694666870290af142422b847d0f961d3402680f6908f0b449138841aa2a27aa408c32b19fa0c9a3ffc0d10b87170c2a78f1088e3134423847f58dd6144c94447a7917a211c25c88408aaf1bcc2ab8a2114351e264a184bd15851e1e63084bd13591d2e26284b913251bc660284bd12f11bb6376850b0a06272a376c9c90a0a2aaa240ccdd1872141451744678a5633fc233848087ef0d341fb46e38d063cb2365c05f00b6473a345c6e922bd1a1e5fa92c28ce73424188464188be1e1a31dc619266918e62f48a4e8b2f14342958d0c8aaf185c5164481a6c24d3a23bd32b1fe60dcca3b44758dca15442b393af0d15110e42b91cb0362227c6b0932b06e6522a1b4cf7906d206a481843b78c5a41bc75c42d7a49a0f22136cabb0531066e23094a325bd033e1b68386801f033c4dc80cf001e130c628819b001e13140678b1917d9066e00784bd18ca033e067894b019e003c2618b050336003c26284bd019e070413682d7076e14544808afa876f131425e86e50962276c57982e506ce4c146d28b070d3614146af8b0b0c26265a16bcaed1ab62baa136c19b001e131406781c115de09b458c8afa84db131425e84b113b62bcc136850b0a0a2bf41b18b0684db0b9458486150dca265a0cdc00f098609b458280cf8336033c35781c105ae1b24410879b128621b49de42d792c2066e0e083b7001e0b5c261819b16a90ede00784c305ae2e5a1c5c36d1c790cbe258876885f70b94171891a84db003c25886c504d90b5e23b800e819f1b14a4080ce81f317cc48540cf819e0cbc16b80f9126a0bec30a89ac85f71abc0e086c9102e1b945d8898e81f30cbc4b040cf801e12c41c5832f0d5e070436488170fd2)) (q (ReplayFast.packedGroup 6 0x36430085730e821044a26426d8006063426f94cb04da0e1c221882e84db000c0c684df0a3a0614a65870f08920b2c06c86010ae61d04a26826d007229d46da88a10ba629dca0c426d8a3a40fc89c8ec6831b06340dfc2d121fd06360df818d000606149658db3105d06fe0c6800302da1da44b3876b037e1604a2641bf800606340b6826d2312544406c81be82db05b41ba801114ea3e1c5ec848884db000c06c86010ed206342bd89670ed651320facec7299506fe28c818513950636387800305de259c3b59401000603646d48429026b114c05c94ca81b3000c06c8135031a0b440df86270be248e43469466837f03640018135031a0b442b881bf06ea0dec849940506760bca0dfc16d05a2482414e826d0532506434c92c0831b000c26f81852996514c01c818d0a3a0504904870d1d6a0d7c1368db3296e06dc43d418d8a3a06140a094532a4e0634a0c92d122ce4efa0c6d453299600e40c28a751d2a52c209aca55026905b628e851f06e904d606c870d000604d4a29816d1f0e1274244416d8006514c06c870d12ce0dd43b58cb6826b0364001851d0a3e514c1ba40d9826a0364001816d05a22884849416d8006137c904903f030a532c89c881b296104d60018cb10006036409a89e528a61c34165816d05de259c3b592a1242e09e20b6c2cb0006036409a89e528a61c3481f89670ed61c0c39094a105361a7c349869d1976395432f8eb113c104d609a8cb1000504d606c800305a20bbc4b38ed481b31464001c1bf0006036438682ed02da121409a862706da48846f993a3233e00b209ac00305da05b4242818d026a03643868d212a76111ca0c94fd04ea18ac950919d045d05b6176818d00760364386800302da122434b84631d6a48841bc418d85da04d406c81bf0596000c1dd829b0e1a145434c953b0a8e32ec0fa818c85db06fc16580030a2a123423280e6858b176c6464135837e112400182c505da04d224ec69708c600ec1caceb506f10bb60d6857f036a303a09ac1bf058a036438682cb000604d428a82ed114e09d49508447274600b48be914b17010bb600181bf05a2112406c82c5026a00ec2fe870d0fc2485ca0c81ff25ba3ad434682ec826b000c06c816d026a1232176c663145616fa162c003058a12c481842c58b46000c06c82c5090a3bcc14d42c581b21dac338816d8a2a000a09ac6970ce1036606c801f058903660df82d1059603643908003037e112424e80d9026a00ec85f839505a20db40d88581010222ec98a81710e861d3c3a081c10256285a09ac003037e112416882cb24a6226c39040d9800606fc24e844905da00ec85f92f312161274176803b037e06dc0018295072a0b442b987410596223c318880f0d86000c17681bf0892127401d90bf090a0e54168890b0ae61d044478611052a06dc318880f0d5212c40b686c7102e1fa4606881d0ede549c1bc83390e1e29dca878225034a2f3c06c81b903ca13ec645804d14823df449582e1129d03665e784b10b7218d4a7984ef0c0a036429c92031482322c7be85dd026a287a176c2ed077740c400142ed800606fc165849d072a0b4448585730e8211242588485111e0a6c56282ed002e00e41dd81c901fe098418e8927009a200c0e895371a090eee34e869303ea4eb45ed83ba85db112414d8ac50596494c8fc82d1041a51a447581f5039203fc130831d1b6a249c026880303a30bb40e88b4e9217242c0e0816c9217127400181bf06c20dcc224887b0b0242fc1ca874111774bcc447c003090a34921cac2d10729168e00185151fe512760df80030892303c00982c5858a06fa0b6c30902da21e20dfc29d0006168c01d9515237212740df8f970b47000c28a89248a5307044c8449d86c252720dfc29d000606c40df870f093a18ac928884314661a3498585fc893b000c0df81b10bf633243ea87411b4e0894294914110c506fe0d4888f037e18ac928849d030e52ec2239184837f223c0d781a90362000c49189850df21bf4318852906560044a938379217e22ec19c89cd0b46242c30081bf0b71168e26c86010b452616001919b1b4d248e00189230e022496867848c9247223c001870f1b4e0cac34b85471b49242e3848f9c911f06c40018275044a223c91e85730e82369a447c00304ea06c430087090d6e4c2a2c8c12912e1163e2c785910b2641c22c7d0150b1e407a420cdeb1c1a04b46e94803926224cc8218922840f1c3c19440b5926224ac499891d124a1abc40140039406242c42080032a2247f44c28a2d016a03fc42080032a2247f44858985140628b405a831d13b6189c91940b58402259c26f921903924d9c3908447016a081c44785db24f62b3a516ce9f04ae53f2501c8410006242c516870d2a2247f44508e95140629244edc00312162614a8889db1081280e0018fe31081276e4b384df0e421dac3348cbb14065284213839b1bfe276a517d4e10bb649ec5b08c85159e26ac0f7804d1c7528b68fe870d2a222284432498585a24c2491c490b9476000c420890b19962962485c5471475228690c90cd0651030606092831c3607547f640c1a01a31fc7ee40038182261445089e512ce1dac4208679130a030451688a113ca259c420876b0006242c14a89db29420b2c39049db9656109c1cd939123e5242e01d89db0cf3189c2a44003930a) (ReplayFast.packedGroup 6 0x4ca5894ca80f319c4300402785a20b2c03c8315004e1bac0169111009604a41fd86950d1a1be42c18589241e111c0859324825300b437591110e420fec3ac875507463fbc3a040b5a222511c01090fc80974d4c01083ea804f01e401380b50095033e32387b8816b102c701404b804e42c40138079063e435405a802700f20b2c05f8129030e111c13f809f00961f84071404b80061284224804a816b02d43f080790596009c05f80e3013e111c13f40b5804e02d403c8315063e0c7422482d10596000c14d91fd0d262b9439088a1084e033c0c3c411081e3392067c28f0d3e356401e80cf07c61f5429c94e082530ffc1fe8ce4810342cc3049046804f02d401391a70101009e00180270252052626583748253009c03c81290f560202094c079017e009c25880b5063e0c7413082d10596000c184808104ea07e42b98425084e10ac26592bb19fe47f4308821b274e22842dc872113262e3443c89dd27724be451182e116d1020603c8027127a14fc65d404b86960a6a013c04b004e02d403c8315063a112416882cb0006124469084870e02523414a920f036a06b40d8857906be24f48748669229a14d421f884b223e45bc6818149010225cc0c38129154d061e40988c7149d020604085a31b8a0ea447a4081918e020485b818724f611da0c3c03f1f5e411c7ea9087216609040578ed88097000c22480b5004e161c14a81ad036a0d7c0d88079063e24f4910928f087e14d42ad83972685009e00181d105960b4439080b5030e01e405f80031ab20b2c90791c1062a0c7422482d10612046c2138453223e09d41398cbb0cd205243f092170a1a442c67383e50b6e34d496e8d03004e012c93d82070b460ecc6e242078102231c0268932809714e404088c71f5e3f547b8804d0096030c8b24187816a01e418f831d05a20b2c001829b0d260a3457288a1030e07468a68374830f1c846ac80bf084e114c13a8cbb22de4bd42868a2f1d7a061a05ac07908920b4400181d1052a02d40da81ad06be19d42ff41d1816a42c403c80b505360744103857b2575081e34e85890792189c49e41d180f20b2c14d8693000645a457241878b46036e0e88dc4816b01e41688fee8103215c06d407985a20b2c0018279010201e405a8695262a05c4303874f0e82061c18b802d09ca081c0d88d4125b653246bf81051dae1d0a103c3cd0f1e1d0439083a3184e1d520c3c6070dee0ca48a381d70ea102d604090b1016a020413c8321059643543f08602816b02048588207010209e418c90d506d901e60408279059602d40da81b10afe15f40c386eb0df6110c18b8603004252d403c9356830f02d4858808081b737ac6fe8e2d1c76374c5098e62816b0b4416586010e1a02d498a817101b60c5c01684251ad6008430140db8c0e0ca439d814b239a47a205ac2d10c021eec040c003229a020418b80b501b6061c37c86950f7a00b20c3c27901b606b40da80b5000602040c3829508920b44165835f25fa19e42a3854908a6160421384890237528484883a70cc9036e040831701b609e4001914d06ea02d4040818717020c5c16882cb0a8e152408d857308a6180c68184270fc2087c39086650471046e040817f0a92150c2a38279000645341ba80b5030e2e0418b816b0e1e0b44165843f2542197c2cb8d450fc2046c39094c9057a08ac1d6927b0766176c4278c8484570dd41158a9b135626dc4c694231e5508ae02684c1098a08ac62742bd847249ec2ed89ab149631b45b0875d188908e68338faf208e421c7b88ed71e0d02d613c8081062e150c05a857d1a4a036e37594c4816b0c5c16880030c02165ca628a5681031c3c1948279016a000c14a82cb036a110c22481ad06be020415e870f0c4e52fa040c003089209e414a80b5036a06b40d8808108860d7c165870f0652451c168857f0afa349428691130bfe1c3c9c284430652453433192a91a06456c0108ce7047225cc55380db025304a442f88f5169e003479d859500ca2ed206dc8c72056282406d8a0e84730bb42d189bb071904a650584c3142d02d628f82d10e1e0ca424e8279035213ec2b987410596000c8a6914702520dd414a81a50922329c2c88537016a126425084a31a063a2c35094d9069213bc42c804d0156053c7258e2f1c023a0c11c80411db102d68a680b48b2309e465382cb05a2000c8a6870f0652451c28f849d035213ec09485731a0645341ba85910a7314e42d1ced10982131462b45919ee23f5474380ed138104a62c881290c0a2f140688a16816b02d47ff86048a733d8c294c3af1b89147e168860104f21c3c194849d035213ee22894bb165d127613c870f06da0ca21afc55906bd122632388730a5241a474681d5205d11de2e88a5088871bdc8d143bb929606ec4d9438d9c92374c4208e3b041227521b6c7e122b50bb647a8dc5074a37b400682ed024e3c5a1afd03916760092176cf31074a3cca13cc2cb05360a3c301870f22b60ca2136c939157a13044a0418d80420dea06cc82d08ed033e35e8e9d25ba201a001c00301b2033c16891011a96424c127818d04464ed20c6c003019e063416890930a3e352c12791ef030a050c0b0843a831b000c06782d1212614640c2829d071a532a067c003019e061428c90931a9644d48bc8140819f063400184df04da033c001826d2996))) (q (q (ReplayFast.packedGroup 6 0x15ba2adc4d7206112d625a84bd097225ca25acea713351226051913a888b3f6c3a78e18862b00b418a919a852314640a041a38522068a1d3d4b9005905264da8149096a25da1c6c5e9115d0dae0dd8c4a85b74b0c52342cf90b623541c1888681f303e4409889e84e727dc13f84c3130224d44a98273137909fe4fb8b55180628e462a82738dd20b84a2a4115879636a207cd2c701f20dac9e5800f0bd2000a07ec5e918b903e607c86c5102603f4401945281fb1b14a2e80f91662070407e828b2a224f6c1398ab1022a34741d389990ab61572139d1c90e9504561c6945d022a141c61686cd156a207438e8b8b18463fac614411595621b3440e871d266a2a4453d8f651ed903f640980f916621b1400791c90e96162407e8701053609fc08a8d1c81fb204c07c8b3103821624380829b059e50d440b877b0f161bcc1438ab1001e061424494cb0282141c03180fd156a111413982db184911161338e3104250b3e558945d266a0b3c9dc9213088a0b7c386863716d509fe1478185028242d4832809f012609fc4f04445a4262b742228a7090274b1c1b543a794c249d46188812871b1b3440e871d102e1fdc1d3838d18a90dae8dc800f00060dac1ae947689134ee413c8c5509122afa419c70b07ad204e35588328dc72b6c99a459f8986167a07cd2c701f111f6133865c81f31b1423e800f00064cfc07c874b0d2a42c2345c9df160a252c81a84c30cfa465223ec95908fa070442087bf0d16204c37148419082496c4f84813a29a27da371c6e30dd23cb433e86af02fe069c53846e395d22a0c35781a70dc51a2e3df8bb7162a2d8c3458b1688fb2564409800f000611f4374884113ee47f431c93b915b620ca420c2df05c22752419cf2d1a5e173c93a447d93ee2d5457489f1169a2a0c35782e70c4a254c26180d108f9204e4ac800f1ab6000a407c50d09ed20266008065157911f68958d2f102e1f0c374868508fa2d52403c44d0005200e2f993c68fcf076480643058cf2440c01b83048f7b198c08d47aba66a24bc30c891a8ef3017c02d809101363b123a5c62d0e9616122dec8290b791d764d083d512fd1d3e7ed92b51c51165e56f8ba915be165a3a5d3230bfd084613382108e1b187c24446c3832a33ca33cc8cb27850a1601b82848ccb1f849294609816e000a302c7e50f0639622eec3d5189d174e5988a870ed20e1c14a8be28b7b0df414d45a393ae0b7c53e459784ce2a522c8c591148a140c51345918a16141460845638bd23c322abc6a3101114e6a5982950181147e0d3817e888b32846a4844489f7072497e8f0e889f09bc22742a78b7a0a9c3f344f9873e000a27ac62117fd13be1758d9889970d547eb44a3866e5272153c781054d12760838be48913099c6e14373a2060dcc9ec440f881e28141708b34862f326430a931885871bf416194f1062d096612c910e890f1a944194477870621d2237cded1bba0032221c5150a8e123a207c2e505ba27ba1ffc3ff0d5621221ffc6a31a6e1b1c5c68a1d102e20642ab43fd9332158c67f43e38c4627221e4c6c50e962f2a154c2a912c10eb633e817e874f2c9c5c8438d84f2370455f437380720c12139cb4b0a0e2d4a103c207152a081c139436d97d62eec1ea8bd486bf0d549a58778869703c47214349980e141c61a432b8a923462193cf591cbe03b47e04321a57614dc1ff84f4863f399c7e280ed1eb90bee0768f5a84c30bec130431b8636368a18eca0b234a284218dc31b1cbe0eac83c431b87620e8c7304317a4ee00920b0c31b062e058218dd0791cbe0ea483d431986e627a218bc3af07423982183c4f908de13da182d10300fa024c18042fb85be0b8c59a42bd81460c12130ca8105ba2a520fcc1f904c23222140c251050109e662a932718a109ce17289d284c3186c3108c2a84b30964622834f06a6306a12cc35106a63002115c88903de2292103c2e705c628120fcc61d0c36306a0e8c97d0c3a18844d4418782b223a20bfc6a526b9059617d8f7a82c3398c1d290808293130c4da4143a5e214242808928826b14c48b0410b8d4a1a9c621406f8d260f2c1e08ae4804f0a740d7949c8007009c8cd95150e1e009c0858003237201bc0bf843f223d01be0018275004e1c3c19381651b61000e38780270006489c0378135036227343008863004e01bc09a870f21aa08942a48997064d04d63878027026a042e085832a826b009c387831b004e1c3c193810b82fe23a2037c0270539012e300810a804f0b2c013806f009606142238129062a00b437d915d1a06050a094c1850e7604a44f08607102247a2094c14b22a605c2085c5730e81012e03786eb004e112416882cb0006012c016914b117a453c22986eb009600b418a8607062e1cec8a594530e420dd43aa810b0a6e1dd40a7873f23d1042e37d86f70ed6152c1d084a90eb101be0379437004d01be0378027289a042ca6582271279042e28c8cba80df01bc01382cb0006061428c870f13c20504944815b03ea0a6c08a90b480df009c001806f029205b2037c0270216000c4f08519030a112495d81290c66532c0378ec304523f7c0fc947705361a7421394e282530b44013810b0a3201e495d89e1030a0b2c968923502c20c1c12c81f501fd042e0018027030a146438789e10a9610a42958135289a0614968923520ca) (ReplayFast.packedGroup 6 0xf5e00182d301820af436b86d512b20c7434d855912260ab218ec2950d6e209c2d38533228a028c3e842ad92b20a5400182d301821adc8968959052a000c16980c10d6e3854060800305a61adc15e86d70daa256414a88610a66000c17f945d0b0e215446a856d055a14341eb861106423554001885515e21504415831d02de25344b784ef1289161e00187170a8e1f1495d84110b0d15b6a2e800305fe069442a8d5511aa15b430682ad05ee1f844fd8a9d0a82439408f80371d6e1b4a430c5330d42157c3dd86a1034a1f142b6850d07ae1f7406987e11a8e046405092908f8b000c38b8547194e161e68182ec8adb12c45f08bed178e161c2b68bd68e2f0bfc482454182d6150469c882a8da709ac50a42bd80060b4c06086b72232000c16980c10bce256415e800305a61b4c0608959052a1e3435b82f701d21c5c9f7809f01261c04350932f1a86461238bd52b1bed174e0ee81e11c2d169e350898b275914fe7e383ab1c110f9613e932f017e0f92167c0a30e2d0ab6892895516f22dec5b989f316ea186c2d340c18006030417f802d079a1394167878e8183030400c80e6818303044ac82ad00060b4ca02851925a2340c33c43279f923f3c1d28e0c8183256415680c100060b4c2e9870501ce14fc3f0431d92420c74193453f8a7e4a822e9c95900060b4c1568705018221842e987c52832145495048619ee6256400182ad01821eec47a88d505fe340c074809302b22e0444e8eb710c2248244ed07b1df60c72416d27726c91d2e338811a8ba71eec1ba458797c21d2c5de44b38a3a44e21f2c0a308710bde38390d4831b004c0c642ad8182000c16982ad0daa0bdc4ac437fa4ee0f921b8c5e10ba2176c63e42ad8182000c1698707055a0bde15e90d51f4902ee05d8282857b1f8407342ad80060b4c2fd87070db21a4c14d40c180060b4c06082ad0c4e0dfc204888506e10306156800305a6030415e86d70daa1b448d392bd0ba609f49e09115039208fc07f42bd81820ab400182d3057a0bdc2c0946685ef472414d85850d264eca15ec00305a63334a3340c180060b4c06086d7234e0ab4060800305a61b5436886d709b20af40da82950c5a33a215ec00304fa0bda060c2ad018206c431791fd1a42255a060c2ad00060b4c15e80c10b020dc42048d6c86e3445407340c180060b4c15682bd04fa030417bc371039203fa060c2ad00060b4c15e827d0d9e12cca9280c0857b0c6414d857f20050ab600182d310920ab415e86d70daa1b442c392bd28ce14640da81ad052a15dc5fb8f4306090af600182d311d20ab400182d312b239543838647070e212400192bd1d8e519c28c81470afa14f417b86d902360af4212869110e6518446a88e120fe3bf41f99084855b000c169882d0dae1b543688587052a0ab43d2c62725750ab644e8587035a06d4424800311d60ab495d862d0a8e15dca9b88271e861e9417f82ed120b3b0418d48eb8c8e000c424827d10e60bfc46a908b20b20784734482d80060b4c41688e98be21c146b4928e905b20b40da81ad11d6000c47488f59caa0bfc47a48e98c8e000c41681b5035a23ac43982ff11d123ae85f848a905b212400182d30b0e20b42f882ff04fa395447588f582c23b04436888710ba216c1c180d109823d9a475c64705fe21cc46a90591fee076c73448e991aa12cc844462d8c5a434a416c82d091d23868928baf15322dc45dc86a7235a07ca23bc97313660e0c4cd439d813a00741ce806b00c2017c486890511c211dc460422b8456243245ec5f90fb61d0245dc5e70db522be30f91b727c9229e12e85be914b1f6c2fc859704fa191c2989068913f1ba4541489b8dd609ea449d40506e90dbea37836f091d223e59c8379091521ee01b82ac8acf153c35285671f061fbc342933090f330bc1aa8c5690eb1d2ca01485f820e2d023a7d30312b909ce3758bdc845f017c02d822e80e701cc1bd4181801e01f62ec8003089a01f2094c461181901f62d1885704e601f43878519030212c465894cb14ee088c09441818b461b1442b82730aca3e2430481a50d9a4aac40b85510f8631443a78c2880fb215c13985a30a32061440d870f299601f4142914b0301216696b81408a3f188c28f45a38b46003a42bc4410005168e00184410aca168a345cba505ca294a2d1c5d9001e1a2c2d1850f034a2c0435790dd109f1544614468b900e3e222d1c00f0bb2168c35780030c42143c0d292cd0d92154440b87e90ade0d341aa868b075a273c0d481af18a224444e8468b971a4c1c52145a38006188428781a51a620eb42d181a9035e224c4e8868a8a2749e499a450f8d8a09cca3643078a260c1a0cdc50f0335068e2b081a2909306c444f458b8362162a409c4631bb116663758441270a00b421e8b4485c31afc2cc413785c204da2d3c4b70b4d200e2848a0c89d7141427547df84922c4a3c5d11b2a35156e3b491e088ff141c23f44c784ce35ba13fc6210c3630b2139c00301f244a43c580030ab6131c403951101f209cc13f86af160909ce4fb8273160230b44c08a29169a1abc76e84c30fbd09ce4fb86210d160d5470886af04e5131ea8880f90d462c5c5268b150d5e201c6458edd23e2205c2638b628f17061428c95111a0605021d6c683075a3cb23a7c50706aa51e48ca474b86aa0d445e3455d86aa)) (q (ReplayFast.packedGroup 6 0xfc05c8edb017a3ecc211814f0eae1ca40f0901d07960bc492480970126128465242f19c4a3ecc1788ea0857f065480980bf200e08f4712803f01723b6c0148053017a3ecc05383af0c7e1c9415f901b0846053c3da42bf814e02e476d80bd1f6606548098e2500520ebc31f82bf1f26049c4668f40857f1c9c8e38725032a404c05f90071c4a00fc05c8edb0052014c05e8fb3014e0afc45f9011018a0f141f9901709e210d21e2c0690246464215fc093012a0244210841d202a405c21d9272832b02fc803823d1c4a00fc05c8edb0052014c05e8fb3014e34fc290901508420f1480c83a90c7e1c9445f87b52022053c0a5901b1f264a040628091199e534c36082bf032a22c21e2c521202a108405f9007047a389401f80b91db6014c05e8fb3014e0f142f99241238e169a2c9c03b1d5215fc2c945f3817a3ecc2d7c14f0b5314dc80d45a79d524a042bf803b0b27164c90b82051a3e3d022c9c37907de4a2c7a04521aa761284a9d83b90866389405e8fb3203203cc24880bf200e08f401f80b91db6014c053901b0846053c8b594090246049c270933d1f2513b67d983659c4a0bc60768f4084af1c14915423384ce069c8df4231a48e4c0a10ec267034e175c7c6421785a2377c00141aba7ea481a088c569034a2ab2056c6b70d7a137a019c695006606c477140338df61bac09783ef040a08c491d82330356085c2bf821d2976095c6858cf5079a44443c791af0eaa5504303874307be10840198111015908ce34c86950d1a1a5c31782f1081a08cc1fd82f284631a5498f812f0c5e06c4118840d1b7d04be6d98447025e06c4340424ba68a44f2097d1a7025e17d4001412f80ee04bc31781b124d6461c8e4858904960d94001932e882b105400144e387f6439c6c9837487b702bc8b543918a42106c5ac42f18b121be435042d5895e11ac30142c38b821a8c2f985e50b4e2a8490a425b987630441a78bd4841b0cc41f983db0e5e01a20f7ce771f9e03b47b341c589060dea082c0571971023e01288290585010691f8ad08003008c0f78001011e0b543a880410ca61bac34a868d0dee005c0108023079a4444106878f0eaa0e8c2ce87410e8619d433180530c0e1c441ef85bf23a613942ca88870fbe0ca429e8774811f1bac8669379005900068cd81ef002e008401181c5011e191c0cc881104ae53cc79a85a109ca00b4082913d280e1d64106817104a21d5430383a11fbe1dac3a1854700021cea047c1c503de005c37586950d1a0084011808f05e61e7c888820d0f1e16fc3aa83a304b5023e0e281ef0c0e023c16ac85f0059023e1ef87510dd61a5434680170042008c1e69111041a1e3c2df8755011e096e1d087410b5e1daa0e2c0170dd60084011923b243243340e281050c0e0bc4272802d013e028c12d91d3079a083489e8d4507be1e3c3aa817107de010c2108fdf02a24a7c3a141ef8dee0cb4010802303de0b541c8923b0392254490c90cd038a16a408291a10b1a0f7c30384ed09ca027c3ac805723a6235489e8f491142138c0b843918dee00841c8881129e63cd4272802d280e2354128860306510e4634a868d00420f7c43985bf07220d04473802c85ab2fc434a868d0e820b540cc83df0b6e4bb216ad219038a181c12d865507bd07be8cd87c50b82008c44e875103de218441341ef80461f142e0889d0ea21bac34a868d114e48343c882f30f3e139408291110f1e235416a85bb0b2609d48ff81ef153d229e6dd87c4913b1bdc37c921929de0712430c5c10d2a1a340dc81d71d3a16ec50d86068f8b1edc3e287210e8217ac57d80230392530c3a8485f80060bfa413cae703762cf23e2c6eb0f8a2f54a298a1710be55023e2c5f10e811ede001800e8e2f1adc45d470d836203e2358cbcd0d621f541458be717c22fb45f9854f0c2a486c86e46df85fe404236ac2cd018117b635b93750bd617b2369c5df0e1917b638280c10db5174e25a8311289d169e36486ab17cd161e0248bf2836706cc0d580248adb15b42c38e7b03ae38a22c3c1e1205115b68318e4703b2402a2b1c00305a5157e9a393648a8351fc2a081e103b240222a0ce4303ae389a29fc04300b210648da437381de03cc6f1415b8382056a181c46111f1056e0c086bf02b50b1e28e8d67225e0bbc232837282b7111c0c0851d0aca1b14a8a946d02b61f846c2830482b71b140c0951528da069414591352412111c2b281a909660cdc85f834d225e12c40ad86a10a9a14fa0adc51d0d2a1bac3a093a30bda00b41bc918302b60c0c16388a68a7f436c366453380920eb2277c53f07460ec4705417b8c2a1a940bd935f0f6e0d340d287fb1f2112ae2b1800287eb1a9c9bb438786ce0e1a10ac6a50c4a1fa43bd87e524620fd410a44a585fe00b20cac4a509560652218c0112a4e29d411f4037806e29dc0db43d78d721b7a156c2ad07ae24da141c09f05050f5e1358265127d0ab6133826512bd0a0e04982828183000c16980c10d6e0ab434a82ff005a1df41eb86d7265a16ec218825b1a4e35aa1ebc003055a0bfc34c86950d2e0b4c06086b7237a13943b588d510da130442e42ad855a0c7628c8db6844b089413e42bd857a3fd482b81db1ccd0af62e98e4303be3f9a156c00305a6030435b82bd0dae1b544ac831d0d3615642af82ad07ae00ec1bc8cb513f5) (q (ReplayFast.packedGroup 6 0xfc05440898112404c2d4901920360e7c71283a90866405201cc089202616a480c80b11c4a00e404b83a9202a3484206849e816300248088249029a16a480c8027202e01647a08e25007e00ac05780a9a2a218fa044c009202209240a685a92032009c80b8059010b389401f83af015e454427140098b52406480d8027202e3d0404b81690852437c8008009202600d423c83311c4a00fc1d780af09c61c9439387290f3a1e841ab83f31db6016c5ad901f020a0f840a584e1086a3e4a005c0c31f250026712901b0b52406400483a9078900260578f410056406c0b480970852437c80085a9203218fc39391c700123b6c096806702f2081410590070016093c95f901c80131c9c8b187250ee63d040158169012e10a486f9001004e405c0ca805b105e34845ad82050246407c0ce800901a9018e2f58256804f009c03183bf010a126c80d406381523b6c0448fb31e8204b40319013006a009c0ca817507de38949248412810b009c2508084815310040448fb3004e219c0ba40898a8e009a042c027079a1df40fd819280c7148c013c027203602247c980631db640641e68e25010a02c4803840103a60a1480a83a90152048c29040a989263d040ca8d210a1e404c23c83c31d35009e0318edb0802009c00b93ce804f009c8098347085e3d040448f930186018c76d9019032a025c69f807b024623bc3a282f501523ecc09e8d451cfa1f74270810f02a240445b2860281533d0480c80891f26030c0ca88ef0e92059c123402780c6009c76d408980c63b6c04b842508020224091844a8113025c0318edb0802109422580631db602a480d8401084a406409d8fb307ce3d040ca832d06760d04809901508f20e842498088815313c42ce406380c602a4104901b03fa3e4c68c87a283fb02a47d9820920363d0409690190186052c0b382470e92270c0fe90130ec6439c8bf8ffa848f1d9412e40a9879a02a429e901a84130f34054ce25015202120e9c40104120f0480e8e250162401c14281d2841310048768341085a3f7c948883283f7151c7d981a1815e38920c9c3bf010b021480b41539e8205640af81931f65021680c8f411c4a0654042844107f638f480983af08f22592042c4251c4a025c0fd90e71ace06841f6824710c621941dc8285202a3b6c04281531f2507ee80c8f410056065480983af009e1c948bb8e9b26c240520d0c33b089a055c948884b06ea15e4432415d82ba013a0abce2506ca0f1c69f857f02ae1c2c33581770e05055e2bf803b078e055c1ba801114ea42fc6e3843a82af025c1f6857f078e3d041f78409081a3b6c0d08123025a04ac7d98f930a7a055c67b41a181523d0401580690e6a1d9c0d0843b0bf644347ce400b801638920bbc4090a2a0dd2005cf41006206542098ea1101a0fbc39287270e5645dc8b187670412002c06bcb3f1f25002e803820500763d040ca8177203e0944711901503f60cb400580d706f9094680f85c10af2309c80b8251202a0ee419c842729aa43a2128c33303f505de0ca8097085619a412882811f1e0c240bb8fb28413081410494c9200106862a382c11f65009e04b840500c20cec01381a08a47148c1fd8175057d148e1fd936083db151c80c41759c4a05d42128f41012e02bc0f6872b0ece0b04091812d1db6112e03d801707cd0b060ca85371f62406a0f6c0af1e8200ac80a8425032a025c027839f24920eac229833b21ce40742798d0106c905d67a081951f26030c092814b1c4a00ac05781750eca1d8c394917f009e043c0f6924882eb38940578f411f26052c092819502e907f67a08125203207f4712425d812e46642128f410ea61ce412e90071aae093c675425d82960654059817484ab0654128825d200e055480841fd9e8202bc95888cd2036404ca8290e7202a13841d489b083db138487341558166112a042c42500c23d0404b803103da3ecc2a381571f1e0b040428155202209548c780c52002401c10481fd1192019a0fed0190e6646c474d81fc8583406429281fd984e404a0f6c053083e010c7a08195012e053c055812d22d608d40af919882a73d040188053083e010c0ca80c302a604ac29090190a8e3ecc05582c1197e45ac3b18205046a45fc087873909c207b41f581fd200114867a080c3083e0654249852309c2439c8098e9b27be23ba276c42707824422271c02f0c7d13266908eda841b049c10640a78006109c0ca8d3f014e2cac72a834320b61322053c1951a7e029c14584c990da1b7a24fc3b92a76109c9138e2328a6114a24bd01f047a401a209cea101523342080c8650826040221dc6010ae64072210c19512e50f0e80784c886cb19d494042f182ba3a820cace25032a0d9415fc5471f65065680c80f11e81064e4d88f92814f0f0c24f849723ed025e0538d3f017e02e405e90071db63ecc7128053005200fc0ca901f057e0bc40ed804f1fb20e7c21083891d5252cc3318097202a49242c9857f0326471c300900109c608dc80b84192481025e0ca901f017e401c7128ea90cc6025c04a85a10c950e261d783b30752404c80e8389202910860a785af203640641d783a920260f16a82901485e31c9c8e38e25017a3ecc05c8edb017e401c04a8f41025a3ed468f81791fb2081469a9000857f02f42764195857e40642d482bf2032065405f90071c4a) (ReplayFast.packedGroup 6 0x50e0e081651da21eaa093c105024e3ce499e8c92824f1134001812d024e37bc7a38f2103aa3d4c8b6811c8053000c0e08e5b1f7e41dc0a78903005204b47ab402980524e9c50c804d0382050c7688cbf0c7624ba089c7411109023622694530006111c08286270ca6052c2c592f5011a0b4c17f94ab02263bda0a5c591274e000c1c9820715660534258814b02a6055c4d08c3b04b6034447b41579566081c0ab8971131a0d3c9d241579566081c0ab8b95178a2af4132816f009a4774655886882af2acc103817c82a725fc608817d180105369d3855f25ea05340aa815702a625fc5dd84c11801055e4d08c3b09822f520aac933142e130451b415382a609b40328155131a1a9c43e4155809a13042ee8dd082a725c45528beb16fa05bc03283d51d9d053655982070b224e9c0a5814d12e22f545f58bbb16fa05bc539414d95664e9c0a6815312fe05f460841538d4e4e9c1a7937d07f22b1a0a6c98d101201346e9414b8b22285c5228a2727ae28da09ec05b11820bb44374125a9a21612089ca5d15c60194617410f888e4f9c31391a90a750416313810523521522082c62710664de2080c68f0db603f671080c081af339c87483450b11035604d809d0ca1033e28586250e25031607c8bf2814f029c22240b189ae0da2056d0cf11f102ae0e09158801306ec004408d811a335448c808d01b1029e51e8383142d025ea66916d1aad02369ee8c9f123206b40da90bf122606b40da90bf06c24bcc242900526ca46a2044c6bb27d1021622c868680cf2ecc366404f963e2c6c31b8b1c806b0e549bf403189f60022015c63704d6195a013c02701fa00aca738066805700ac3238030805700ac13e93a121de16cc3dc4031806200d474681db1ff900d60f081dd1c3d00c68348e4d03be3fc2015d4e70c5e497c7718559038e03e429880ce804f47241c2400b86d62c12004c035009e00241dc90128013013c1cf8e25006a00247d981951a7e0f0480e81df1fb2002c3938ea11db6218c38a828480173d04018901908f206547128027202e0cc401a804f00560e7c1e0901d03be3f640048fb3012e1e848b1835707de0fcc76d8b81024604ec00588ee809f108402790131c4a00247d983af03d9019e07c8530809f013c01a8097084e019c0ab845280cf34fc0048fb308161522027c03521d254ec213901d00d60ce471280091f66056404680ab07ae013c033811310c5019ea6a855905461c82027c035084e407403580091f66463c431403580123ecc80a8e25006a3d0401580670246013c0139017202a0ccc0048fb3032a0bc446c8edb22c604ec06b406780ce00240c38fb280cf00247d9809702b254540c4404f892200247d9883121e900d61d481ec80630afc004c009029e009c80b8f41032a00c4809803500ce0214044839f077e389480a80af009e1ca429f40898062404c004814f004e405c7a081950112021c76d40898062022480a9249014d022604280971a7e128404440a780ce3d040189013006a00240a78027202e06540d0853f0e52013c71240899656005c21392bb082210e46c0408787e6328a042d019004e405c02c80312026002420d814f010a019e71280b1010e08d40189013004e405c004841b032a019c1cf80a7202a345c24990190796022406a901d200e01ac089858e814f0e7c04b84270782407403580d50149019e05884910062404c69f80670762492480e8427073616842d2901f0fa20924121901103164002033c031018a02c424890130012019c80a842716560e6c1a18913015a029c2a289130db6137a033c195010e08d4013901708360e0468b858d0112401c687901f0b1e18f480e806717e10356013901702be542c0a940b1810e3d040189013006a009c80b81951c4a02c406280d5202a49240ae40d5846a025c21384a116560e6c5e6801d0762334c80e90110b42092480f40c59c4a404c7a08195203211e41d78f7312c902c67a08031202600d401390170012106c0ca839f009e1c9439591770fa632a480a83bf21824062044c097047608dc11e90112002407c02f873e80cf19d433184968063022471280ab203a019c7c9803f0062009c80b80090836053c0b58059032a0f6c062815f00ba025c11a80a50856407c11e82490486401c80890010cea46447528d1881570ecc1d59019202a0236250953a80cf38940578f41005600fc0188027202e002420d814f00b2065404b8d3f09ce3a648c582f50e6a16c43b0823502e60c24131900719b6305c080820500ce3b6a044c0311c4a00240a78f41032a00ac057804f197a1caa01cc02b0c7e476c39e40319e82048c09684c88013009c80b901b0012106480a80312a0a404a018d01b0b52009c80b8009083a407c01890191e823894015863f0e561d9c39387a10e4a1dcc0468417012e11e4198835707de0fcc1e883cf1db626c402d8f9302c6305405281132002095480381231b7a2e047ec403180724062004c031203e16a480c800900730e2471240098062407c0049011029a16a480c901b004e405c02c8f41012e389401580af0c7e02a4393872b047609148e38767200e305401c81631db63e4c10c8125119a20bc8094039829a3d040ca812d1a3e05540b98205200e0c246624031801240440a685a92032009c80b80591e82092401c8edb006202ac0448e250153))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac128833b21f909468cd915b0059093e2a785c90a3d093635e8ac084971ad46354249849217242e689a8849326942eb89ae8397072c05182b8848f4814a9842458bea35d2116c253260208b2121c57f225908ee2378529118d08de30180c7207108d67159301064907361de898082b70004a5a4149896234740a4815b1ee505260e681491a3a12d411a84bd10a602c211ac8e5016105262a886e5029207043c4851f0f120604171951512c212f45cd41cd937212f46324195986e141c60441499a3a448c0a4415b8f0e0d9c25a414982b608ec0ca8503029212c411a81cd097a30220e6c1c112f625dc356823722b1056e0a484b1046a08dc2588235029208ec220911d098a12e40c087a7039a204c2b286ef0d8a17144ca815b1e4a1afc8ef423b829212c411a823b08821da41e4423b829212c411a8769032a140c3784237869a0bba0cac237096207040cb86c9102e1fa440a814909fe1a8c11d8195253a0a1c90d423b98b612f44cf4237829208d41978c59097a26720a4c93b0a06260c0a44235846a08dc25e89350a0a12f44d14237846a28fc2828c5e846b12d42588235097a1ab468e930506c60d341b38da10156310211ac4b11ace28fc2848c3682a3247c48e893102a224b20b2c2cd2a1a0592118c54f02e908665f8826727d908360d8829684171ba416e8eca831f0b9443491dc82a309ac7844133859a4dc426980c082574824259410d8c0e0e7c08686d529ce134c35c81331a2a05440958fe882a30e7c36a86b9075e3fb4095c295025504ce3038e131c92391414a83a11c8e04ae67784a709d90436383839f244e043436e86b71caa34547cd410d821a414472083b1209504362588f95244e0e7c4f38a2b1caa179c90b40c385c6188c3bd81332355017e83a829f00ba017c02d80611f5e411c78382b7056a40b4843947b031e05447b880c302560c2c08680810ea6478c06a858d24e1082635b9136840f18843f4896a83fb0124364418784d6061a015c6130b9a00aa0fdc5c904ca069c11841ed85ba18120efc1b119a90416277810482bb48340ae41dd8dd6092a0e2c33d0389076e33783e483a7109c90541cd8a3a0dba0e3d5150c1105f6171817c83430a7c0c0419d8ac232ba0cac61508e9064e35284ca8317145c19041318bb204c20c4d3670719061e30e865c82fb187c69d41798baa37a20bac50706bd01be145806e82e70b942cf41698db6059e166942702cb539c060415f8dd60004a74415da95e202a0accf691c5d055e12680e882ab0d746bc4153856a0c7a0a6c37504b214c484e414b859e54f2067c2e7019d050e27d8008824f179c78641259c821b5c7254113859a1aec145919b0ae231c2087cdcd0746373a082cfd11f960e9470740fd8aa2121a07dd51500f90376a88807c80f717d4a7340458a0e445c9a485c68053189c419844701ba00a403d80f9089a170407e804501f606c49d38a4313121b8a07dc0030362280206bc6f30225011608786e501ba00a4223807b01f215fc022838101fa17942e0844d020a000c0d892f51206044c06b82c301f6017417641138dde0ffa07dc105088e1134014807b01f215d406e8003001e0a2c0d892f5035a06d406b80fb01be387408f8cec81f7111c03d844d000603e40d886e5005203742e085e5021e240c16180d70d460114a2d86cd01f6205c6978383251a1864554410f805201ec07c857f089a174a07dc07b0dca00a42f285c1088e3cb430b8c2281bb00a42f8889881af03f401485f1113228e401485f11132111c03d80fd0bca170422680d70f92207c5298edf24c9035e06b8a29069e286206bcedf05b501ee01485f1088e30bc03d80fd088e00a42f89425089a226462b8a5d069e000c5d689bf28964b84054c0d102de03ea03dc0290be211345f940458052011433a844d005217946c880fd0be2111c082862708a2395406b8ce70aea005c44c807b23524aec6c891a908d202a425686a081530a5499e81cd100252cc046c1551dca3b42022c0fd005217c4226810f088e04142b2870b0226152c9bc86630cea146404680f90afe329c02280a91cea39dc7358dcf024e0fcc25f897481533b3406e8fcd2142429484f905f211a3c040a78423047a0ebc0178053015103760938d1501ba3b441d7933d1bda3d7a06ec0591d9a00fc8478f03214e3f3c855802f07e6053c1c8823d07d209944fc40458286049476680dd098a0114193908f1e06429c106933d1f5503760928059007e052c8478f03214e3f3c8559061005e0cc41f9814f07220d6406e414b898626245df83d5175d050e73a8e771cd6373c26284c307e62eba046c08d028639d473b836d0982315a0a1c125009a0db2092cfcd01e6427a046c98d12e225fc046834f1cea417c0ed908d0afe3fe2089c7590f490406001946c81fb4de431391a9108500a608781050e1600a407e851509b2152a07ec0291c42189c0808113089a111c0928377000200a4a73844d01fa1e9437041018052539c226870b0201049e4b4896d07aa258a089c02929ce1134313870b0202160a046c75d136d00a6226844728a6023407c81c10e1a4dbc3a0811300521e94a278f068053111c04680f9035a1c2c31381c10e821134001800f0516514c38681131aa23d1492181b5274e043c08280290e0613fc0938143057633a43d285d31e09) (ReplayFast.packedGroup 6 0x446088810d0156135462f845702fa043405584d518be12dc4d1417d9d1e31da0bdc17d015731ec0bd8c1306aa31dc0cb80aa82fb0434239856503322f5c1a985db030605f45238bd70e0a268c02681e50dae466c4498e5083cb07741ba8e7083bb18a43a090e0833304340cc81cf86aa1c620ccc10d09aa317c08884dd0f1a31cc2a785c9134640cc2b54183821a0d4c0be81830f8e1fb49868c76830712c41a99519134505f62ed87050f1a44cc6398b110a9e06ec2b587f10ee234ac0f2417b888e0432088c10d08e6111c618410d98f2043463d861b1346130c9f8410da74e31e4135861b021a05f4523410d98f2175c63b855104d6043430d830902f61bcc3838b5d12022b2486a8111000a1fc43cd8771240e07a48aa83d282f731e42eb8c770aa204340c1817b0a3e2b220c1c2dd16b905f61728df10f26059e8ee89a2828b0024564410d98f2175c1358c1306aa186c08681a515b1043663c826b2706186c3528cd516223c9c5ae4009973a081413e8c7904ca04340048d0720a217845eb410d84ca0b34588810d18e604ee0158c76821b268c30f8205284e059c5eb85c10bce013463781a703d21db43f4856f069a0432004c5c113461c1c913800918e61adca1386dd17ae01340924009a26a2c4409d800880fb0a7c03e8c7b042e05140dd8c7280fb0a7c03e8c6f0e1a03e456481a5030605f463985cf033200a463c419984ce48bc650417d853e01f463786af00064cfc0be8b5c8307000c357829f00fa31bc0dd8c7303721c8c62f85e901f21c3456481ad036a23cc4e88029187a31e43698ca10c6a20542dc87cd070212520bec70d1592304c31280f9035a06d447986e905be27440148c311efa31e20a2c2d1042e00c209dc0e9013e236a09cc13903aa078481641398fce419a063c2b1018e180a095cd0329a60ac44cc4123894e16b2073cda909a2000a06cc30f070e03648f2883d111221bc47688cf0456220206cc36701b206d438f408b8d4e2f4a03bc2df115d0166171824e80ab1a3434a8741033207042db853107bd014e2618952800f001c4874051869a04aa003c05500a6001c0e0805100af0694287405580a6001c0e0890f1a661fe440c87eb0d9a49642588149069a190446e84c310a1014e487800700ee0c2400781c100aa014c3fc87fd10321f640fe86cd11fa19fc35584b10292241c02b88d121a2119c47840578962001c99f8437118612fc46e4053800e01dc184800f00b2014c02b808b0c2623f4307867d03fa205c3bd817d0e1a222a045c915005223f2041c613279901de459800701f623f404580770ca6020c00388911942245203bc8b300ee022c003951500fa23f2045c029122901de4598083000e01f447e80070e1a222c40b877b0c3e022c0d280768117001c03e80f911f9020ea8a88b280ef014c02b821080a34a746c78d32800f08d4459800700a2222a003c00705ca0154029805704ca01dc04182130dde04e43af8799245101de03b800681071cc43cb9228800f001c438405180a2001c11a805500b2014c478887111660b9404588dd08b2020a045c917000e21c411a88b305ca0144478805500b2014c28a84cf11c61174041c4eb00ef05bc428406f80c617ac0b34051800e21c411a88b305ca245c136805900ae1c1c28682f72512234447e890f0a16354a01cc6a52635001e48b81230116015402c80570e0e1464003806f258209eca33807714ee08840288fa102763d2c7db808301ce41141cf80391c71020e26e84d30daa0a72028c06f0e0e09ec9c2870700de09ec73e80510a5a14ac07240518e0e01bc28c8a7700e24b04028808302760c1c011947681071464383854b09ba3f7a03bc70700de09ec03b8e971f024d8404193851f0101de03b805900a601bca33821f1da6086c77881cf24763b8203bc06f28ce087c10d805500a601dc7598ead2476073c757410fa70a4d94236880e80ef1c1c037827b26c201dc041c4f309e24d34a694077a68a4d44180406f80b2014c02b86eb19f601bc66c81dd19c501be67d94b70dd601dc93794bb040600b40518d44800f01640298057000e33ec8fa926c800f1c1c11a946700de020c08781450822048c029800700190516a6491fd0401001e7c08403000d043e9ee851909a636da041d4670a321c1c04184d30daa0a7414c86930db615f467c85471035020ea3386110246015402b855b0502020c08781450546101c7d18f9f075e37d20a2c51901ce1e343a594b1002e339a087d4670c22156c14080830a32048c0298147001a060c0038097021e0a1a073c5190e0e04ec1cc913e81070a5c1ba406f88824f7428c806f1a060512003c083000e014c02b8dc91dd61d1c773406fa7ba3604763801305361a4ca86806f01cd0a8e041800700aa01647d68dfb1e361d1c7d342978e0e15ec2c094e70daa4c2436d410f852e043c026883f04ca20e2087c05900a6015c6e88dc9021e10949888dd50cd6114a14bc05900a6015c9b08ee91ba21eb40ea8ee0850f01640298eed1de2372c1d293611ddd0a060298057224a22a443f88b9116e0b8c13283d907e907769a881dc84db4c5467d4235922e1c24168821727ba08d448380091121006600c802109461f82061c1a7018648a2131c2f9178109763ea85fd0e81096e2dd85bf0c86180212bc56119cd0956179860684a7)) (q (ReplayFast.packedGroup 6 0x7e1db8600803317f401485fe8023004400f80170d7e44d415b92c924fd00461458017003e00b414d86bf00220b3415a82b700321a5412d8e808033004416686010d7e1eec218401180761afc145919b1052090c1708019138e0044012402d85160a6400f8017056e16e4a6b833f0d2a00d401680030cce00f4a364035803e00b400b86bf0516012c14c82b729ae00d40bb8f1900bd00d600f8017051600b435f804b10520a6415b94d7006a040401d88a306f100d634d828b00b500b635f828b059a044c87b919b090632cc350401fa7ba0a2c14d828b005a00d42fd83710e8244d415d8829056a00ec896801106f2146c00f803b0bf60dc43a0800304fa27ec9718d85038a117c21a840d047205244524035805a00d49ee9135056e000ca40827d00aa15e407f4055805a00d49ee91350516007414d93dd056e01541498003290209f414582bb035a160411f809912324aec072943924462a6a01ac5ff0afe3352016c029005a388414587d50e8244d415d8829006a4dfc14d4035a26a0adc15d802d1c42005c145914d0069016ea0a829a806b1f543a0882929a6016c14d851d11961c2c01a405b8006016c28a870b064637da02dd4d30faa1d044148003090a1c2c950803d088e143ca93906d192e039487a80db22da029a01ec03b006900b696482a0803f06a431892bb26b1006e23b856c802300ec001801b00c2040c00881b7005a146c31890f3045e19dc365401d8092174464b4017802e0ce4977828b0006007402d80df019204843be86a1091200b200ec6950a9a1a6c00b8433003e0ce4977834d07020a2c001801d024250f43be94d3007a028c24485ad0ab213f4101801328ca0634a93945d111e0b3428d84b1088e0b3c2b98665249e13a40d2806b00ce205c40e87e90f6215ac1da8b2d183e4cd402689a680d70b344df8317191a30340268776803b128400b801f01be007466b8339072e1564977914d01121a54145805f800644b4a36401d8d2a0ce4977828b0006027400e401f802e0ce412b801f00b70ce4977828b007a129c25082530d4100f609080a101c900764588cd528d9005e145803d00460074010801706820d0c1a2805f005a016a02fc03d068a0d0c00b8021003a008c14582b52336016e70e88b51ca900f6977828b084e2cac673803d012602fc02d806b0942017c04d81c3094e037c71985ab004a097c03f8453033e06bc03a8f9880ff1c2c37f92a129920a6a035c28b094e441a02fc10d165600f421382cd00fe0294035805f123212fc2628311108901fe0708b2a80bb0b34080405b800604342138b2b01260b340ed807f00ba016c0308099013601ac4358cdb229a04fc95d812300bd01fe00181db017e04342138ce71656024c01e82cd022209f404b8cc5272219d465d89ed095212848fd84351086150c6a6844700fe0204091c23b01190206091808128f62daa088c4271656024c01e8111094e529a088c00303b6339c59584270ac2037c070802504e2355c0d791c3029502fe15a810c812735ac8d4403d884e02fc01e8711296900f659580df0122339c595828b007a129c45a403d822202fc05e80b901260244595810d059a0a2c01e921f104a129c68c8d5909da046411d808d2872048e02482c4807b02e401e4111856e04369778ce71656466c08680031e25043614581230591037697e822c81572e848d98b9680fb18bc01983a6808b292c12789d2801313640df4001815631ec9ee80ab18f601145eb88f3162201f45ce800915920374639800103761a7c34c86930d3a0a3c146803129d62d7417f829505d60b7472c82d70f0a31bc3ca85c9240e408c2fb8c7881bb02ac63d8045284e2f5a000c00915922c4403e8b9d008a2f5c47980dd18de00040588c3c81bb00246b08ac880132c4403e8b9d015631ec004806f18e606ec0fd802918dd02ae0cb810d18f202ac0d280dd173a09ac8f888170ef604440d88ac918ee3aac5ae411181ba043463c85df173a09ac0cb8c6f0c36362206ed51500fa2c42055c0f918de02ac06e8b9c815703e4637810d18f2065c362804517ae02ac13591f1187a2084610879b027504363368045822231bc086839f000631ec2f180450d9a205c3f4946d034a4a7463b4111821a31ec2f180450d9a20743b7839f1346013407c80030e1a06945ce94cf159104361cf8003021a04440938ac900de0022088c39f18de13e45ce8001187a04448a686d48223268c0268c6f09f22e740008c3d008a136472b410d9a5631cc086839f27ba2c440888c788277059c523410d8e0a04ec0868c6f18e61744022839f27ba2c440dd8003173a00c400080c102b230f435c86d708be1daca758e2c827731cc0868c6f0a9e051409d8ac8828b0114315863118f205e4609413b98e60434637854f0ba2011409d8c790c5237a4609413ba6061fc43b881a7282504361cf8003021a31e46398b9d028a04ec5884145821a077c0a24125824a3922088cc770056000c5ce410d9346013463985d10e0a189c2f8810d053e1fca086c5f11c422c42022c39f13464e3425d8c3d229a317a000c111015605ec0d2810d0612069c5648cd517ae0d4c23985650002304c1ba817d18be17b40228c7282fb2f5c26989a3271a531a000c2f705fe1a641e98001066e0dec6c54111821a05f40e7811082fb02ac2e4942718e5) (q (ReplayFast.packedGroup 6 0xb8c154403b83fa1aac02492750d9900dea8a801d03fa19ec33e80490d9a009400b838f0aae18d4661851f24f1007e0248bc30d99007622680068033014c5aa40179f16099c1358a96800f005c00e80190e1a001c5f0802502922f3435685c105162fb490d94108033001c0128bcd003a1ab489a82cd002e1704145800300321afc01b8bf10c0209f410c8a251b8603e42ac8635036a06b400f85bf0c0e25e40649106806f001c0148be1154e009400e8149000e04c45f64025800e2fb496381a5000e00945f09135059a005c2e0929d0fda20745f986cd229a513a01ac0d30001009689a82cd000e03140128559002e17940038003036209f410c8607118a2c92012d135059a006400b401f834a06e40ff8bf30bca1ab45f887af16fd005e9ee80070b0e007c00b8007003a2fc49638973224a00940d88be10c3600d41358a1923ba006c0b9879309fe14145e387e90252000201ac007005b000c5bf4025803e0074003801717e225cc001884d04fa08647258f53007603c436688210f364a145bf401f800e000c5bf9135258e005c3a08003003e09f411282230655007e003801717e209ac4b98e4b1ea600ec15b80f11f76151c09c401da7ba001c5f9401b8c361a94135818e802f4b1c0d28007224a000c7108017003606c45f080d3003a1d042238ea315f2007c5be8a17177609641728f3c803f111c0038bbd000e25cc00b92c7003606c45f0801d088e1d047518003003e034c57c81a5228618845b982e50a65007e50591431411006e0148e21000e25cc0018be117e62a9c5f685510059005e71092c7000e25cc001945317c2005c00d844725a2146400f8bf3004a218c33c8aa7005a1534095402d83ce2dfa012c01f000e4b1c7109453002e006c6a692d1242e000ca668661252233fc9dd86b0803f4b1c7109453002e006c96887e1088e1464182401d800e38842c3401b8d1a1a54375874104ba1d442dd81d72222095200bc28b252900460d38c8c800f001c01a92bb003644d40168035059a005c380801f00f2005c008802d0036007c38086fd0c2244d41668007034a12c401a8003033a151c0ed8037004a041468c865f085615cc00e94d70c9a1a6c2a680951226114c21c818b007a517448192ab09024cd200ec65f0039007e01485590afa535c975801d838607da00dc007005a00d4145801b003a4aec2bb9484803b44d4016800700220b3400e9217006a006c00f828b09321b0a01ec03d137d007601a9135005a001c0088017059a17f495d86110036151c188801d003e12c41458003035218ac318821f0452353c323882d07fa34640a6899301ae3c7499a401ba26a00b40038035059a004426f8515091a118c232803f003606a40d79139257644140488438807f06d40d6802921c64414048883d08a5006e0018007096244d4166801d007e1b3440b87e90022137c6b18515005a00d400b85fd08864aec08281db0036054c21a814110f60bb44ea803b061a27f498189fe8037000c0088017226a0b342fe8035000e4aec0ed84df08860414258801d007e1b3440b87e900360c6c4a1800300861d3c4ad4043861a11dc831401ba26a000c00b8035000e4aec0ed82b3003500fe0088007226a0b3426f8515003a00b401a89bf008600fc28a848d0d36000c3dd85ff04fa165c3228443007a3eea021c1b1227217f406a839c807f44d41668011000e137c6b18c75192e1454246846508c600b400b8003060a098408f859121ea4dbc09e82ed21c6011200fc6910d82007a01ec0030b2e15cc01dcf5301da392a012c2b70b71007e48984de800f44d41668011002e046c08080070cd64ab2003d13500220b3401a803b000e39bc6f285491c1203bc2e989be800f44d4166800328da00447b9801f0076005c08d8035226a0b3401e86010f7a19d4338866b106614ec2a18d150a32329c003808d267a08ea003c007007e004400b8025211e3d8484a8eff213203b40a7841f025a08f41ed403da26a007c01d8011002e046c01a82cd00062124014857d04fa010c2a48d1507520ab401280ed1ec1007e01d8011002e046c01a9135059a000c2238517003e1804424857d0aea0e2c13e854929e22c944b380251cde3d8482e80ed055900ee0088017023600d489a82cd000600ec7b98101008e111c28b8601109215f42ba827d0a9253c401e8b25055a259c0f74047a26a00441668017023600d401d8f7302020a2c0218029087e19c433588330bfa14ec2a185190d7e329c1bf80471cee382c6e78de7025a0232023c3af009a3f3c7b38f03214e427c0a780868087046c0018601029621242be8549007a0ab42cb84c503dd00f668a8e46803f111c00f403b87420e940088017023600d489a82cd0516040401d84470a2e18042ff8849036a06b42be85750c5a1afc2a494f11e8610d41498141011d00ee89a8011002e046c01a82cd051600ec30085ff2a6e06d40d685750d7e0adc46b85bf244a387201dc007226a010c0088017023600d4166865300521ef433a86710cd617f429d85431d1239242c68e85004a02cc3ef82b502c100d600880170eb21d5401a83a10ed500d637d8697226a0b3400880170eaa14dc2a3873b006a123426f40358eb21dd420f804301c2037c89e8251056a0adc0b8915d021e13943a183ef008e208a016c05d226900960088017064d) (ReplayFast.packedGroup 6 0x1fa4024862100a215ba047c0570d8a023c3db80b70b45023e02b80590c42012400c88170fd200fc0479515012e143c0d285690a9a36b41458c0d0df613fc35083ad0d7e1a2a047c51d181a308202cc09700ae00bc01f88d30161015e0c08097009200f42b28f890032205c3f480592a2a023c02b8568811f023c04b884e811f006440b87e900921b14854809480b3025c60180592a2a3c2c5cb4059851602640178337286600f404b80590032205c3fb87e9103201242b286a3212e1f94000808f1cfa314492c929d07e20694696860b0ef207ac13c81a304e5026601e809700b2006440b87e900921a8c28781a50d064a7404c8b8d0fc90266a8a8dae80ff025c287406995a60002017c0fb005d014e3578a70805f00fc01e8441005d00f6226803e805f00bc01e80690032207438e88170bb20a2c0298b97040e2e2a029c5d900a630b41038c5480a7014c85e8ab480a729841039433157e005c02940698aca00fc021d20900fd00f62ec86c50f6e02dc530803d102e1b343648bc30cfa19ec021851e807b00f436282d314c21a8c13e80430fca005c6b24043834243aa01ec6150c462b72017c5a314c200fc017844109ae143c0d2803d112e006440b87e900921a8c2b7834d260a00ec000403d807e11042b2803d0c42010a01ec6a314c2168c02480191032205c3f4802f007e110428781a50ade0264514402f807e168c051802f138a027422089f4805f028c01e8a6113aa168c00c88210f3620743b788170ef61fa40248623034e48c49de930324520994022924b0d0615a410a820f03c600bc05780690aa6090439b81bc8147168c00c88210f36205c02480a30186168c0528509157d029644f803f0032205c53085650d461f9422087be81472e5c2848a97013b006440b82e9166d026e35187e50cf61a143728fd32866200c4dc4099869a0d447f2802d260e000204bc441007d0256310855c80ff135c03f4093869e00b2048c0030e1e023c3fa851908f6105431788ad01223bd407c813500f902460d8808f8a32023c0c289e110b2424a047c003115a215c1378275011e1a3434a88bd0122024c08a83bf03ee16d2049c6eb27ce0c52048d1ef1b52113c2978598811f146469282272995023614f8143192d022666391ea810f340ca6c408181a248dc25b80f480ff0bbc7c3912f058e05b41ad91ec80f3201432e40758882001a035c1a923f9019e13581aa80c7226c0004061870e00fa02fd42718c50176288800080b721d401640598c3613d202ac6b70e0e05a201bd427006d014e0d382148097001c060404786a600b2022c1a7299d010e1f18a1e807b0a7c007403981b2001a018c9bf005a001c02694ab05fe393a016c0471432000c5bf802d007a00c40318bf1008a2f84383804323361c0c27f8973224a006a016c003000e23540018007007a1b5402186b909a6011c79f804b1b5625cc001804710aa00f479f94e7005a44943068bc70d4e00e45918b3d13c601142f5816f1e2a20aa01cc003008e215401c803d1e7e014c02a80d1143100e601e8003008e3cfca73802d224a2f445bb8a0f008a17ac0b78be100722fc202ac04700062dfc3ad8a1880a7011c003800315d6276457a816f01a204da025c697016a1292023c0070006010c01e946711aa0bfc2724045806e00f201cd2850f3600e2018cbe7005b000c5bf804b000e2bec0168bed008e1634021803d224a06ec015803117e21b540148705229a01145f090e1178e17240c98bbc8097000c5bf82dd168500b650c804b05ca00b2025cbed0aaa012c0238043224a001c57d805317c21a9430a87e50fc61e4c8ea85c902fe06940018b7f1e6e2d0a029c00715f62fb40148bf1000600ac5bf404b809600a45f8802d154e09a41718309008e1634892864710e61734457827d1aed012e0238be1005a449402c8aa6808f16340038afb0376001c00184ff008600f40188d6d008b057446a84e48087010c01e86f90e024b045f88003008a09ac5bf4045808618bc001800711aa00f45f086a50c6218440168bbd16863c7c28185070002364c5e34043808601145f08bf10bae000c10c827d007a001c46a82ff2092415c36b8f4f12e60d2c82a404580062dfc5538bed00862f845a18265034e00f47c691570b822f9ca7385ec80871c0401e86f927622fc4001827d0432001c46a82ff006e191c9769058807f000c003800e807b001c3db8bf280771b9c28287e4806f179c38394e70daa1c5a019c517006611ea012c02511f6001a012c0290e1a001c89a82cb04fa03e42f4933f0e5a06b414585590d7e006440b80490d46005c6b98025006e240c55887e4806f001c99f851929a619e2012cc3113ee0bf47a1401f8032205c35193a70fc9006602486cd0292453401d8025009200dc0009515003a1b3401e84c30a02007c4de8961003249e200fc01f2a2a007431780f901be055436581b2807b007c46f803d0c5e03e406f8155036500f601b803d088230c201ec0492a2a007462a8c47172e1b3400cc03d05ba006201ec26b0c3601240fe867b0d46363200fd51503fa19f402486cd003e00ec01b8001186214045cb8abf289e263c99f81e724f100de02486cd15a6513a00fc0490d9a007c261803e803f00ec00f803d003a00dc62a403f8076007c01e801d137a00de30f8036807b545402486cd003e)))) (q (q (ReplayFast.packedGroup 6 0x4c01f847f007900fe22c845700d20142019c00f0022194c019403190ae003a00ed515001d00460308807001f00440308049001e010403580cb012e2ec43c9826b0119003e065800f006200fc024805900a601ac00e80250a0e1a9c03f803d01061e4c95b816b012e0fd43fd808b0efe09a475583dd017e1afc0d280070312047200ec06b00a6025c16e85070d4e007498b403f80ea003a018c01100c1003e029800f00d500762e085d7234e0322007c02f003a024414482dd013600441698031011e01f4280800e806300442838503007e09ac007c031001e022403480ae81230bfc04d801101960b4c6bd80a31e3d007617f809b0022007409782d3088218042b9906a803b004405280250a4e00f2008c053003a024401487b30196026c00880cf016a00bc08d80408023432c0084091806a00460358091014e00a43d98025002209940248097019602dc04c90d8816f140407287ba8123029c02c80250092141c01480c9002202dc04880cb81960324069c6150079032e01480610c2600f2048c03d012e03f2043c1050cb901fe171806a80fb01fc1358086806703ac0d880eb0c5e034c048870f00fa14d4019407da51201f404e9160812310f405f85ff0222039a019c09101d600cc0098647020203ec0658d60820302740808f231eea139c7b7411d80220092075c5f90fb6039e009809d0c8e3dda056c45902e900066818000802702b400188ad0092000c4568013018a034402040138a32061400980e729a60502009c537002502e621781008027061438780b90652532c0c285190282058c38783991a52513444a8013121102e6a6580b90e1e14640c283990282058c04891ef04c604742208d81002603fc07c80ea823b32c40df8562815b201c28a800308823de426b88fb11f202b481886910d2e1a7c2328449116206a43198d248237041c06b4119a6c21292016c3a5005904561d4802c82270ebc016404d809a00b2088c5d10059043e2ed802c821b13040164109874200b2082c5e10059040e2ea802c820313846a240ff89c20c0207dc4e1023d000627b800081f314ac00040f58a1a0002072c6eb0001010e47d804281c30b7478440df8c364e7206dc6d1026501f6375807c801300240e340858a020212039c07306e903662e6823281af1ba470240d5800e026a069c2d90001033e06980cf0882000c060c007018200c2067d14d019d034e020850b00b1033e0208509009102368ee80c4801f003c04640c9801e323201cc00f007100c600780308023003c00840c5801e26fa061c00f049502fe0078c96816f003c43c40b5801e103a059c00f03f102be0078348814f003c13040a5801e165a051c00f1d91027600785308137003ca554099801e524a04bc00f27a102560078918811f003c6004087801e2e2203fc00f185501ae0078bac80c3003c64f4059801e30ba029c00f16dd01460078c6a8093003c62b4041801e297201fc00f18a500f60078c9c805f003c5904025801e2b8a00fc01f15aa09ac547401f84ca099c5d140198c720644391400f812e00bc386800f003e00bc014803f08e20094a8a801700322b7457085cb15ad0066007801f007e00bc1818adb0032205c01486a3007a2eac08488ab27d500f60178029002e003c00c8adb103a1c740e0865c801f007c286800f0a56340c6cd400f805e007c286800f0dd611ec024803d005e007c28686eb001e11ec0208ebb03820524363881715b627dc420809a803f00bc3868001005e03e401481c100a2014c00c801f102e223456e8ab515c21f0c3fb83d51a222b5c2ac802500b200fc0308b2509a22f0c6dc40598afe17a4188802d1b3a2afa029c051005e03e40fa800e803f00bc014801f05be2db400c881d0e3a2b6c0e0847c803f00bc0288adb003e0184618405195b600044208b93003e00045c98841005e03e456d93a7034a00a40e080510d463cb4357944313be131c580405180a61bb47964041805e23ec01f403d9b02532a017c02f007a293402c807f0ce601440178ad1190e016403f845f179e1a8c0008041183a0f5401f84cd07ee122a020c08700d6014422080410f6d021e02c807f0a0a19cc000407f80fe00fa020c019103200bc5e786a300821c4a03fc14900b2014401e84410a1e485c043807f0335021e01784410a1e4dbc00083eb190e2b4460e84d7107501fe0178bcf038205240288059088200f428786a300fe058c08e8d850d521b1c40c8ad1019e307203fc051007a0164220850f0fc201fc13b811e80ff014401e84410a1e485c3f083e701420462035c051007a00bc5db405980a200f40178bb7038200bc02c806b179e00bc289406b807a00bc60c405980a200bc0204051807a07040178a4d00a2311c02c814918c21ab436388170f8648dc4d64059807a014401f80590032205c3e1802f188e29344d69279106e0004569806b05160ff202cc02f00a2311c01e8a4d03822c5c35789ad24f21b1c40b87c3106e015e043800080a300bc47f80b1007d00f6028803d012200bc5688c8b04ce2b340e0802f19161b140e3927925f1014604b803d001e006440e871d005e070460e8ba1030e322a024c1b501f100be07d81810092006440b87e9012e00bc28781a5253a206402b808f08c2000402c86a31e3a425a017c02f034a01fa017c0590302006402b802f102e) (ReplayFast.packedGroup 6 0x402412491a70201005e0958017010a034400480b101ca0024065831c816302cc00b80090196036c02880b11cc648140768fc2816703dc13580cd01fe02cc095854100f6002409685cd01a904b6725804d016a0304902412b80120232059c07b001202cc97e829a81ff03fc0048d03052103fe07b826b019a005c04280d1001202340728fb901da390a07bc00901fe04ac07b80cb240903de03b80f71b6604b41428d18825b002492980e282570024082808d0a820af4004812980064bf207fc017010a034452d40858196036c0588062800f01040034063808202d400482470a32001a028c041012212dc04a40378fae1f0c0428062805b06ec03440258056319200bc025005a002401280170196000c06d80370d1a03ec07f804101960234094812b0d4e12dc04a805101d63dfc6ca8b0d16ae06540f6412b8082023401c864704f2422a094c0410bae173409484b7187d03fe00b80db0d1a03ec06580370176000c004808d004a3d6c020803901aa035c2e1805481d318dc02f4025801202340828025019b03dc00480cb01d1005e00b80cb019a01dc01f80bb025603fa066c0cd00ee032c05d80171ea604a4095c12b096e3d42095c04100ee00243c580391e9d04a62e68050824f099c0674025804a3d3a082d45f00c903fe0658c68819b032c01f40b9809a041408c4043819a03fa020d14d007e23e405a80430d22010405c404380e2145402183c7091d0496038803c8247408c98092fd0579012e026810d1cce01c4731403d809a00f2007c04b001d031e063800e8227072c00740db8226003a05ec0db001d02ce157800e816302cc00740a58162003a038c071001d01f6004885e80f7003c05e812300fa01ec29e8071014a04940e9800905aa00fa092c12300fa04942138127001203ec42f815a824f049c007812300fa45ec30381250b36002411b803e824f048c03d8016824b003c091853d00e20294092800905a90496091807d007d048e2a380a5016a02e2090c0f71b61047e05a854a819b03348934007800e28e202ac055160104760048602822f001c518404b814e012a008c039008e035a006c0110019007e008801e80ab004408b400380aa000a037c06f0005046609280028157004405541158412000a089c16500050426008815081b7036c00141038022052a080c011055903f6008822481f70bdc00140f780220a0a075c01110b5039e0088a6081cb004476040d78022220a06ac011110d034e008886c819f004443b40cba9ce000a064d46700050316a1380028187135400140c188b6000a05fc7a9000502ee26e800281731b6400140b58e0e000a059c6d1000502c63678002815f1aec00140a78d72000a052c6b70005028e00890c4813b17dc001409b80222e2a04cc01113fd025e0088a06812b00445cd409180222e5a047c0111709023600882fe811700444af408980222582043c01112b9020e0088b9e80ff179c001407d8bde000a03dc5eb000501de008827c80eb17d400140718dae000a035c011152d01a60088aee80cb00445d5406180222e8202fc011174d01660088ba4802f004400b405384f6051c38180711b69014600194e700bd00d600880348093001c51a4043a29a00fa020c003229a136c01fc04b001d00f60868e628017187404340078022000c0048b05000e12445cb82e5001e012ca13800b00720a943c28795240e113462a40398022217201bc0030c5e1c1c007804b0362137412240358f9e02ea019c003009a00b46f086d71bd5001e0038505006230da003c033188e000c61b807b000e000c0088c3700f600a45cb82e510ba00d41358105240e1e5c38e803704f2196a01ac02918a900ce0088b97006630dc4c7801b80621b9c00d4033986e000c00782cd09a600c40088003172e2c1462a878d189612745aa403180060044269870701ea03e46fb402f8006004435c869701ca129408c80b9095d00b6082804d1bdd009e0879230804b3d740f08de2803b06ec0274019a8524c0a009c013003239840899080803304240168e62802741ec72f811520f100464238002801f0024001922713d500362e4888280134f74001c00f229a002400191cb11f6212418c804b0419000e0048029001e002447d80390006029413e82d300223382004c00d089a0024007800d0026010a006c00d001d004e0078441001b000c8a680c0801300240068041000602d405980c90d4a033c04b86f50f360314001816f01460c4a006c00300d50026004800d088e00940018441019201ac03081031d21004600180d4801300240648441021d0026029800d001211043008441000e00bc0208003016a032435280d3019e035c0838034801b000c22080d48013000c0078441229a001c04d82ff009641aa001c00f00060254058800f00120104001844100b2004c97a802500ca0032007c00f0022000c0198049003a17342eb80bf0192004c0629515005e0064061805123ce12dc3e087cb0f021d3407b81d905560a24029401d803a01243538031004a00cc0138010803b003c001803d007e17a400e8019002200c401282670ca601a4009800e80d3055c7a9403f8022194c04e403d80620324008802504ce014c480803c804f025c03b8052803300642f480268067003c42b80490a0e0162018c0330062012402c800f0956032400885d70006)) (q (ReplayFast.packedGroup 6 0x540768011001603347888441185900560068009000600146ed80110d4a2c7c570813904fe04fc1058b6c801b000c00680111929003600780591902186c13585d7002a01e40078c810bae00340878d23184600dc56b8c91043a2d9a00ac00f190201644d980f300260b745b340138bae09ac30d806c801b003c005810f00b232044d98a530a1205bc0408c630186006c64a40038016000c06085c10186002400684b1022a004c00a801d0882340c0958017013e0284297864f023e346c1e383c10a3203d400f8e071c8637e472f8e650e36398200bc00f00120034258812b01c604d400b803901ae01541aa8e0901de379200ec00b001e000c00e8009001a12c401780a7022a0474063802108d61b0c14d401d8882002a00ac00b002a110400580c3006a002400684b1005e032407e92530239005600580c30012048406085c1001a12c408a8441005e005400e8017003f002401c80e508b20344007800901aa035c1188054803b002c06180770a32014a00ac00900ad004e001800b014e002400684b1022a023406984e52a4a0eec71340038012004ca95800280270024046800d0962004c25b80eb240a005a009c00d0962018a001c00b0012023400680110006034c732899b09260f047304011889a002a006c00b0176002c006809d00250036005800d1c5a00440048115002a0cd4016801c802b002c0068e2d002a39dc00881151d12165402c401d8016003c00881150106000c052800d01221dac29c801f011e05041aa8e6e801b002c0088009022a38aca8e8e631d12035400680e900c90056005800f002200243b58115003a4c040e481131c56392400a80c10186398c09980851cde02ac31880dc803b002c0088115003a016200fc00b0006170408a8011010e02443b58119003e04e46f580d1013100767168011001200b2009c00b00220454001800d00b100460058013002202fc0578115011a0354731401380220036007800b017e02bc04e8e87002600347314013801602fc057808c802300440958e62802300240058115020a03541358e49066a4c047448e2d0c6e06ec58e400f80ea002e004800f0ca6000c2e08071001600e4069810d009a004403f801301aa09ac05c8045260200747164011801e194c00880b28027003c329800300fe002400580d5001e194c069804d0072043400180710c8e017c31b8e888023003c329800300e2002400580d30072043402685c1007e01ec03f824d0022024c039803301a20392005c0130112004c4a9800f04d60b7490387970e3a002c4c0800f0ca6000c01385fb0026254c16e80230d4e1ba403e84e5001204f4084850903e603ec4a14027801e194c01180030b8201fc013861b0151009e009895305ba003c32980030b82019a011c12d002701f4272800f0ca6000c038804d007a02441358e4300ee03ec081400f80fa002400780910026000c08281250115004e044809100de016c014800901aa00340698011021a01340498131002603940688deb00e237ba009c143016a50aa007c02300de009c011807b007e01f40048003020a1704038807f021604c4009859b001e01240518c330062012c4a9894903a2046c498400f800601c4004807d02be003c01f85190192047ca9b9235008603e2013c02300f601f4004806f020a1394013942f026d009e004802300de041400185c1008e0122011c07d0012008c01380d509ca010408b942b024d01060048023004e035402089b300b701f405e803c804f002402d802702220414023c04b1379009e0148009022202a4023802700520444054862900fa002427281370096254c49a894b0cb22f944a1810700ba1922025c07d009502a603e800901ae012c4d6402781a601340868027019e02dc05480e50272050c05ac0710ed5016e03e8009007203342728629026e001a011c0b50046033401480090072036c07f80cb0202016c31082a6804702d403e80090046000c0828071007a26f2011c009005204c4011800d01a60044026810d012739c40388e6e804700a4098807d0012044404980471cbe41f403880130cea339c829802303aa07248104093822201f400480930376048c038803d1359024e098807d0012251c57f804d0126397a05ac00901aa01f405a8127025e00a4026812902624b9472f40b58012035403e8041005204c405a8e5f009a26ca05ac0930275010600480d500fa000c09289ae806f02d401b401180820042024c0410091014e05a805280b7010402d4143816a0772055c0410155045605a8114828301042de4073808201ca09fc0411155042e020810a827b02d495e413b80822fea01cc041007104e605a827a826f02d48704135808207c2099c0411069030605a80c0826301041ba40918082024208bc041022d04be0208986825b01044c74129808230fa093c0411891043e0208c4a8203010460140ff80822c1207bc04118a1036e0208c46819b010462a40cb80822d52022c10d008902ce2fd8002816305bc0404075805201d40014045809a046419a8e88804f043c01392ff008902160938104802f005c1b98f2f01e2381a00bce6305f63f0a001c009010a005c069808d000604a415e40038012000c9804085802e00240698085016200240908017000609241dd90228163469c03b40858006002400b83bb0012023400b80d32046) (q (ReplayFast.packedGroup 4 0x110400d803080070034001800500020054004801304d6186c00385c90a9e1a9400c801d0ffe2fe41aa83bd147e1fbca068030803b002c2208007003a02c4514401984d6186c00386a5000603c425b8019003b002c2208a2918120b948ee803100761e4a00cc0070b92153c283835502ea159c22c82e5006228fa00ac00b000e17242a78089012e034400a8051088200c4056809a802b0224004806901b201ac04b80070ffe03ec04d4001801e00342e480090006001400a801d0002006404880690d6606ec06c806b0272026c055850717f2348c3f787830f921a2415540198b9209ac00f8019001229c40708a82803f194c2e480090272007c07f8b011a46201402780de803f09ac01580e116d5007600480890027252c01589b88003002400280f301e2004c25b8001161a009402840138012024407f802b01ed00062e4854f00121464064800102ea004c04d80690c62036403540138026007431880e6803b0024580802b18510006004845508b203e40004015801a17242a780090006001400a80170022033458f89bd0cb203c425b8ae118d204e402b801b815a30b200bc00b011201940618050802b002c00685c90a9e000c0028017002a024403280c3285602541de809a802f002c4de812d018650ac0e6899a802b00342e4854f0006) (ReplayFast.packedGroup 2 0xb018a00340008011001e002458b8061191600ac6434001801600342a785c90002001c00180050112005c04b80d11e22110404d40058006001400889bc800b000c00680010b92153c002801114b50016005800701a205bc040801118d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33765 : (runProg 6 (evenMask 217) (s33765,get4 s33765 0) p33765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h68 h74 h75 h76 h84 h90 h93 h94 h104 h112 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s33765 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4987 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z1954 104),Z5715,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2718 u84 84),(R Z6777 u68 68),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z298,Z4224,Z7778,Z298⟩,⟨Z1232,(R Z5233 u93 93),Z1232,Z1232⟩,⟨Z2162,(R (R Z5856 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u57 Z2941 57),(R Z6871 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z603,(R Z4696 u117 117),Z603,Z603⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5463 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2354 62),(R Z6256 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3207 126),Z7016,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z798,(R (R (R Z4858 u63 63) u76 76) u127 127),Z798,Z798⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨Z2605,(R Z6548 u28 28),Z2605,Z2605⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z7597,(R u65 Z32 65)⟩,⟨Z1112,Z5007,Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5744,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),(R Z6806 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4408 u93 93) u117 117),Z7820,(R u71 Z331 71)⟩,⟨Z1352,(R Z5254 u117 117),Z1352,Z1352⟩,⟨(R u75 Z2224 75),Z5890,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6894 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4739 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1651,(R (R Z5508 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2401,Z6324,Z2401,Z2401⟩,⟨Z3339,(R Z7066 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),(R Z4881 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5642 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2645,Z6623,Z2645,Z2645⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4004 u76 76),Z7671,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z5030,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z5775 u117 117),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R Z2851 u63 63),(R (R Z6829 u28 28) u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z387,Z4508,Z387,Z387⟩,⟨(R u75 Z1381 75),Z5282,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2257,(R Z6016 u68 68),Z2257,Z2257⟩,⟨(R u121 Z3060 121),Z6932,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4782 u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),(R Z5530 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2493 112),Z6416,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3388,(R (R Z7097 u28 28) u74 74),Z3388,Z3388⟩⟩,⟨⟨Z958,Z4922,Z958,Z958⟩,⟨(R u104 Z1850 104),Z5666,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2666,(R (R Z6713 u68 68) u74 74),Z2666,Z2666⟩,⟨Z3707,Z7453,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4084,Z7714,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5209,Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2908,(R Z6849 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u75 Z538 75),Z4616,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u62 Z1510 62),(R (R Z5311 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2295,Z6076,Z2295,Z2295⟩,⟨(R Z3123 u122 122),Z6965,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R Z5575 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6488,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,(R Z7148 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u20 Z989 20),(R Z4966 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1897,(R (R Z5697 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u20 Z2685 20),(R (R (R Z6738 u28 28) u68 68) u74 74),(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3756,Z7500,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7579,(R u1 Z15 1)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R u104 Z1961 104),(R (R Z5724 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2735,(R Z6785 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),Z4248,Z7793,(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5237,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2185 u74 74) u122 122),Z5860,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2947 57),(R Z6880 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,(R (R Z4708 u63 63) u127 127),Z615,Z615⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨(R u62 Z2367 62),Z6272,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3303 126),(R Z7053 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4864 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1790,Z5606,Z1790,Z1790⟩,⟨(R Z2611 u122 122),(R Z6568 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3589,Z7303,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7616,(R u1 Z36 1)⟩,⟨Z1121,(R (R Z5011 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2812 126),(R Z6811 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4423,Z7828,(R u7 Z335 7)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5259,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u75 Z2233 75),(R Z5968 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3018,(R Z6899 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z656,(R Z4743 u76 76),Z656,Z656⟩,⟨(R Z1656 u94 94),(R Z5512 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2427 u63 63),Z6348,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3353,(R Z7070 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z895 90),(R Z4891 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1827,Z5650,Z1827,Z1827⟩,⟨Z2649,Z6640,Z2649,Z2649⟩,⟨Z3645,Z7375,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4020 u76 76),(R Z7688 u28 28),(R u20 Z158 20)⟩,⟨(R u7 Z1149 7),(R Z5043 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5780,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6835 u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4524,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1389,(R (R Z5291 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2266,(R Z6029 u74 74),Z2266,Z2266⟩,⟨(R (R Z3093 u28 28) u64 64),Z6937,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z705,(R Z4810 u76 76),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6436,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3415,(R Z7107 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4926,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1858,Z5672,Z1858,Z1858⟩,⟨(R u20 Z2670 20),(R Z6719 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3713,Z7464,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z269,(R Z4105 u117 117),Z7732,Z269⟩,⟨Z1197,Z5216,Z1197,Z1197⟩,⟨(R u121 Z2123 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2914 104),(R Z6855 u68 68),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),Z4632,(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨Z1553,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1553,Z1553⟩,⟨Z2316,Z6100,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6976,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4841 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R (R Z5581 u93 93) u117 117),Z1753,Z1753⟩,⟨Z2582,Z6500,Z2582,Z2582⟩,⟨Z3501,(R Z7155 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z4973 u93 93),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1921 u117 117),(R Z5702 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2695,(R (R Z6742 u68 68) u74 74),Z2695,Z2695⟩,⟨Z3776,Z7514,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7588 u28 28),(R u65 Z20 65)⟩,⟨Z1099,Z4996,Z1099,Z1099⟩,⟨(R u104 Z1966 104),Z5730,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2772,(R Z6793 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4367 u63 63) u127 127),Z7801,(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5243 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R Z6886 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z623,(R (R (R Z4720 u63 63) u117 117) u127 127),Z623,Z623⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5487 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z6292,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3318,(R Z7057 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z840 65),(R Z4868 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5613 u117 117),Z1805,Z1805⟩,⟨Z2620,Z6588,Z2620,Z2620⟩,⟨Z3614,Z7321,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7633 u28 28),(R u1 Z40 1)⟩,⟨(R Z1127 u94 94),Z5016,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),Z5753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),(R Z6817 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4464,Z7837,(R u7 Z340 7)⟩,⟨(R u75 Z1370 75),Z5265,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2242,(R Z5980 u68 68),Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z6920,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z665,(R Z4748 u76 76),Z665,Z665⟩,⟨(R u1 Z1666 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z6368,Z2440,Z2440⟩,⟨Z3373,(R Z7074 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z908 90),(R Z4896 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1834,Z5655,Z1834,Z1834⟩,⟨Z2658,Z6660,Z2658,Z2658⟩,⟨Z3656,Z7412,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7695 u28 28),Z194⟩,⟨(R u71 Z1165 71),Z5049,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6840 u28 28) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z453,(R (R Z4551 u63 63) u127 127),Z453,Z453⟩,⟨(R u90 Z1433 90),(R (R Z5302 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2273 112),Z6044,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3107,Z6942,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4821 u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R (R Z5547 u93 93) u117 117),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3443,(R Z7124 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u20 Z973 20),Z4934,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1874,Z5682,Z1874,Z1874⟩,⟨(R u20 Z2676 20),(R Z6725 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3727,Z7472,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4119 u63 63) u127 127),(R Z7753 u28 28),Z290⟩,⟨Z1212,(R (R Z5221 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2131,(R Z5828 u117 117),Z2131,Z2131⟩,⟨(R u104 Z2921 104),(R Z6861 u68 68),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨Z561,(R (R Z4647 u63 63) u127 127),Z561,Z561⟩,⟨Z1574,Z5444,Z1574,Z1574⟩,⟨Z2336,(R Z6136 u74 74),Z2336,Z2336⟩,⟨(R u62 Z3192 62),Z6986,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z775,(R Z4847 u76 76),Z775,Z775⟩,⟨Z1757,Z5587,Z1757,Z1757⟩,⟨Z2587,Z6524,Z2587,Z2587⟩,⟨Z3515,(R Z7168 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z1034,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1034,Z1034⟩,⟨Z1929,(R (R Z5706 u63 63) u127 127),Z1929,Z1929⟩,⟨Z2703,(R (R Z6747 u68 68) u74 74),Z2703,Z2703⟩,⟨Z3783,Z7521,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7593 u28 28),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z5001 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z5740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),(R Z6799 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4380 u93 93),Z7814,(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5247,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u75 Z2219 75),(R Z5869 u117 117),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z2960 121),(R Z6890 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4732 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1639,Z5500,Z1639,Z1639⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6308,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3326,(R Z7061 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),(R Z4874 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u67 67),Z5619,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2640,Z6600,Z2640,Z2640⟩,⟨Z3618,Z7326,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u76 76),Z7639,(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2057 104),Z5762,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2828,(R Z6823 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4475,Z7851,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1376,(R Z5273 u117 117),Z1376,Z1376⟩,⟨Z2250,(R Z5996 u68 68),Z2250,Z2250⟩,⟨(R u121 Z3047 121),Z6924,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z676,(R Z4772 u76 76),Z676,Z676⟩,⟨(R u65 Z1689 65),(R Z5524 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2487 112),Z6400,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3382,(R Z7080 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z917,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z917,Z917⟩,⟨(R u104 Z1845 104),Z5660,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2662,Z6696,Z2662,Z2662⟩,⟨Z3666,Z7435,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4068 u93 93),Z7704,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5054,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2900 u64 64),(R (R Z6845 u28 28) u68 68),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4576 u117 117),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1470,(R Z5307 u117 117),Z1470,Z1470⟩,⟨(R u112 Z2280 112),Z6056,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3118 u122 122),Z6960,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4829 u76 76),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1735,(R Z5561 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6468,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3449,(R Z7137 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u20 Z980 20),Z4954,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1888,Z5693,Z1888,Z1888⟩,⟨(R u20 Z2681 20),(R (R Z6733 u68 68) u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3739,(R Z7491 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z294,Z4201,Z7769,Z294⟩,⟨Z1228,(R Z5229 u93 93),Z1228,Z1228⟩,⟨Z2151,(R (R Z5836 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2926,(R Z6866 u68 68),Z2926,Z2926⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),Z4684,(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨Z1584,Z5451,Z1584,Z1584⟩,⟨Z2345,Z6240,Z2345,Z2345⟩,⟨(R u126 Z3197 126),(R Z6999 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z782 u48 48),(R Z4853 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1761,Z5592,Z1761,Z1761⟩,⟨Z2596,Z6532,Z2596,Z2596⟩,⟨Z3524,Z7293,Z3524,Z3524⟩⟩,⟨⟨Z1046,Z4982,Z1046,Z1046⟩,⟨(R Z1950 u40 40),Z5711,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2714 u84 84),(R Z6770 u68 68),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3805,Z7546,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,Z7571,(R u1 Z6 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4988,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1956,(R (R Z5716 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2723,(R Z6780 u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z302 7),Z4232,Z7780,(R u7 Z302 7)⟩,⟨(R Z1233 u84 84),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2164,(R Z5857 u117 117),Z2164,Z2164⟩,⟨(R u57 Z2942 57),(R Z6872 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z605,Z4700,Z605,Z605⟩,⟨(R (R Z1603 u93 93) u127 127),Z5467,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),Z6260,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7018,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u112 Z799 112),(R Z4859 u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1773,Z5602,Z1773,Z1773⟩,⟨(R Z2607 u122 122),(R Z6556 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7603,(R u65 Z33 65)⟩,⟨Z1114,(R Z5008 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),(R Z6807 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4412 u93 93),Z7821,(R u71 Z332 71)⟩,⟨Z1359,Z5255,Z1359,Z1359⟩,⟨(R u75 Z2225 75),Z5930,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6895 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,(R Z4740 u76 76),Z652,Z652⟩,⟨(R Z1653 u94 94),(R Z5509 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2423 u48 48),Z6328,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3341,(R Z7067 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z859,(R (R (R Z4882 u63 63) u76 76) u127 127),Z859,Z859⟩,⟨Z1821,Z5644,Z1821,Z1821⟩,⟨Z2646,Z6624,Z2646,Z2646⟩,⟨Z3635,Z7339,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4008 u76 76),Z7672,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5032 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2068 104),Z5776,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2857,(R Z6830 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4511 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u75 Z1384 75),(R (R Z5284 u63 63) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2258,(R Z6020 u68 68),Z2258,Z2258⟩,⟨(R Z3069 u127 127),Z6933,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6420,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3390,(R Z7100 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z961,(R Z4923 u93 93),Z961,Z961⟩,⟨Z1852,(R Z5668 u117 117),Z1852,Z1852⟩,⟨Z2667,(R Z6715 u68 68),Z2667,Z2667⟩,⟨Z3708,Z7457,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z247,Z4092,Z7716,Z247⟩,⟨(R u20 Z1187 20),Z5210,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2117 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2910 104),(R Z6852 u68 68),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z4619 u63 63) u127 127),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u62 Z1515 62),(R (R Z5312 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2299,Z6080,Z2299,Z2299⟩,⟨Z3124,Z6969,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z746 71),(R Z4838 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1749,Z1749⟩,⟨(R Z2556 u117 117),Z6492,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3470,(R Z7150 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z4967 u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1902,Z5699,Z1902,Z1902⟩,⟨(R u20 Z2686 20),(R (R Z6739 u68 68) u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3757,Z7508,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7581,(R u1 Z16 1)⟩,⟨Z1082,Z4992,Z1082,Z1082⟩,⟨(R u104 Z1962 104),Z5726,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2740,(R Z6786 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4251 u63 63) u127 127),Z7796,(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5239,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z5861 u63 63) u127 127),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2948 57),(R Z6881 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,(R Z4712 u117 117),Z618,Z618⟩,⟨Z1609,Z5478,Z1609,Z1609⟩,⟨(R u62 Z2368 62),Z6280,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7054 u74 74),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨Z811,(R Z4865 u76 76),Z811,Z811⟩,⟨Z1791,(R (R Z5607 u63 63) u127 127),Z1791,Z1791⟩,⟨(R Z2612 u122 122),Z6572,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3591,Z7305,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7619,(R u1 Z37 1)⟩,⟨(R Z1123 u94 94),Z5012,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5750,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2813 126),(R Z6812 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4448,Z7829,(R u7 Z336 7)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5260,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u75 Z2234 75),(R Z5969 u68 68),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u57 Z3020 57),(R Z6900 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,(R Z4745 u76 76),Z657,Z657⟩,⟨(R Z1658 u94 94),(R Z5513 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u112 Z2428 112),Z6352,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3355,(R Z7071 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z897,(R Z4892 u76 76),Z897,Z897⟩,⟨Z1828,(R (R Z5651 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2651,Z6644,Z2651,Z2651⟩,⟨Z3647,Z7379,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4028 u76 76),(R Z7689 u28 28),(R u20 Z160 20)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2072 104),(R (R Z5782 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2874 u117 117),(R Z6837 u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4532,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),(R Z5299 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2269 112),(R Z6031 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6938,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5539 u93 93),Z1706,Z1706⟩,⟨(R u112 Z2503 112),Z6440,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3437,(R Z7112 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z4929,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z1861 104),Z5674,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2671,(R Z6720 u68 68),Z2671,Z2671⟩,⟨Z3715,Z7466,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z270,(R Z4108 u117 117),(R Z7739 u28 28),Z270⟩,⟨(R u20 Z1200 20),Z5217,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2125 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2916 104),(R Z6856 u68 68),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4636 u117 117),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1554,Z5431,Z1554,Z1554⟩,⟨Z2320,(R Z6108 u74 74),Z2320,Z2320⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6978,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z758,(R Z4843 u76 76),Z758,Z758⟩,⟨Z1754,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1754,Z1754⟩,⟨Z2584,Z6504,Z2584,Z2584⟩,⟨Z3505,(R Z7160 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z1023,(R (R Z4975 u93 93) u117 117),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z5703 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2697,(R (R Z6744 u68 68) u74 74),Z2697,Z2697⟩,⟨Z3778,Z7515,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7589 u28 28),(R u65 Z21 65)⟩,⟨Z1100,(R Z4998 u117 117),Z1100,Z1100⟩,⟨Z1969,(R (R Z5731 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u62 Z2774 62),(R Z6795 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4368 u63 63) u127 127),Z7806,(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5244,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨(R u121 Z2957 121),(R Z6887 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,Z4724,Z625,Z625⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5495 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),Z6296,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,(R (R Z7058 u28 28) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),(R Z4870 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5614,Z1808,Z1808⟩,⟨Z2623,Z6592,Z2623,Z2623⟩,⟨Z3615,(R Z7322 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7634,(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),(R Z5017 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),Z5758,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2821 u117 117),(R Z6818 u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4467 u63 63) u127 127),Z7838,(R u7 Z342 7)⟩,⟨Z1372,Z5266,Z1372,Z1372⟩,⟨Z2244,(R Z5984 u68 68),Z2244,Z2244⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z667,(R Z4749 u76 76),Z667,Z667⟩,⟨(R u1 Z1672 1),(R Z5518 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),Z6376,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3375,(R Z7075 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z909,(R (R (R Z4897 u63 63) u76 76) u127 127),Z909,Z909⟩,⟨Z1838,Z5657,Z1838,Z1838⟩,⟨Z2659,Z6664,Z2659,Z2659⟩,⟨Z3658,(R Z7413 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4048 u63 63) u76 76) u127 127),Z7697,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2079 104),Z5786,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2878,(R (R Z6841 u28 28) u68 68),Z2878,Z2878⟩⟩,⟨⟨Z455,(R (R Z4552 u63 63) u127 127),Z455,Z455⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5303 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2274 112),Z6048,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,Z6953,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5548 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2516 57),(R Z6456 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3445,(R Z7126 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u20 Z974 20),Z4935,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1876,(R Z5683 u117 117),Z1876,Z1876⟩,⟨Z2677,(R Z6727 u68 68),Z2677,Z2677⟩,⟨Z3729,Z7475,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4120 u63 63) u127 127),(R Z7757 u28 28),Z291⟩,⟨Z1217,(R Z5222 u93 93),Z1217,Z1217⟩,⟨Z2136,(R (R Z5831 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2922,(R Z6862 u68 68),Z2922,Z2922⟩⟩,⟨⟨Z564,(R (R Z4648 u63 63) u127 127),Z564,Z564⟩,⟨(R Z1577 u63 63),Z5445,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2339,(R Z6160 u74 74),Z2339,Z2339⟩,⟨(R u62 Z3193 62),Z6988,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z779,(R (R (R Z4848 u63 63) u76 76) u127 127),Z779,Z779⟩,⟨Z1758,Z5588,Z1758,Z1758⟩,⟨Z2589,Z6527,Z2589,Z2589⟩,⟨Z3517,(R Z7170 u74 74),Z3517,Z3517⟩⟩,⟨⟨Z1038,Z4979,Z1038,Z1038⟩,⟨Z1931,(R (R Z5707 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2704,(R Z6764 u68 68),Z2704,Z2704⟩,⟨Z3784,(R Z7529 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨Z1106,Z5002,Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),(R Z6802 u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4384 u93 93),Z7815,(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5248,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2220,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2220,Z2220⟩,⟨(R u121 Z2961 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,(R Z4734 u76 76),Z647,Z647⟩,⟨Z1640,(R (R Z5502 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u126 Z2391 126),(R Z6312 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3328,(R Z7062 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u67 67),(R (R Z5624 u63 63) u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2642,Z6604,Z2642,Z2642⟩,⟨Z3619,Z7331,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u76 76),(R Z7648 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z5023,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5766,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z2829,(R Z6825 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z368 71),Z4476,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u75 Z1377 75),Z5274,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2251,(R Z6000 u68 68),Z2251,Z2251⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,(R Z4774 u76 76),Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z5526 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6404,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,⟨Z3384,(R Z7081 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z926 20),(R Z4901 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1846,Z5661,Z1846,Z1846⟩,⟨Z2663,Z6700,Z2663,Z2663⟩,⟨Z3668,Z7442,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4072,Z7705,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5055 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z5792 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2903 u40 40) u64 64),(R (R Z6846 u28 28) u68 68),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R Z466 u26 26),Z4584,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1472,(R Z5308 u117 117),Z1472,Z1472⟩,⟨Z2282,Z6060,Z2282,Z2282⟩,⟨(R Z3119 u122 122),(R Z6961 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4832 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R (R Z5562 u93 93) u117 117),Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6472,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3451,(R Z7141 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z982 20),Z4957,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1893,(R Z5694 u117 117),Z1893,Z1893⟩,⟨(R u20 Z2682 20),(R (R Z6735 u68 68) u74 74),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3750,Z7494,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z295,Z4203,Z7772,Z295⟩,⟨(R Z1229 u84 84),(R Z5230 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2157,(R (R Z5837 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u57 Z2938 57),(R Z6867 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4688,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1585,(R (R Z5453 u63 63) u127 127),Z1585,Z1585⟩,⟨Z2346,Z6244,Z2346,Z2346⟩,⟨(R u126 Z3198 126),Z7005,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4855 u76 76) u117 117),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1762,Z5595,Z1762,Z1762⟩,⟨Z2598,(R Z6533 u28 28),Z2598,Z2598⟩,⟨Z3528,Z7294,Z3528,Z3528⟩⟩,⟨⟨Z1049,Z4983,Z1049,Z1049⟩,⟨(R u104 Z1951 104),Z5712,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2715 u84 84),(R Z6773 u68 68),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3806,Z7562,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,Z7577,(R u1 Z7 1)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨Z2729,(R Z6782 u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z304 7),(R Z4240 u117 117),Z7786,(R u7 Z304 7)⟩,⟨(R Z1234 u84 84),Z5235,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2173,(R Z5858 u117 117),Z2173,Z2173⟩,⟨(R u57 Z2943 57),(R Z6878 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z606,Z4704,Z606,Z606⟩,⟨(R Z1604 u127 127),(R (R Z5472 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2358 62),Z6264,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3301 126),Z7023,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u112 Z800 112),(R Z4860 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1787,Z5603,Z1787,Z1787⟩,⟨(R Z2608 u122 122),(R Z6560 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3575,Z7300,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3868,Z7608,(R (R u65 Z34 65) u67 67)⟩,⟨Z1115,Z5009,Z1115,Z1115⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5747 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 Z2792 62),(R (R Z6808 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4416 u93 93),Z7822,(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5256,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u75 Z2228 75),(R Z5956 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6897 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,(R Z4741 u76 76),Z653,Z653⟩,⟨(R Z1654 u94 94),(R Z5510 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6340,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3351,(R Z7068 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z864,(R Z4889 u76 76),Z864,Z864⟩,⟨Z1822,(R (R Z5646 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2647,Z6628,Z2647,Z2647⟩,⟨Z3642,Z7366,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z156,(R Z4012 u76 76),Z7674,Z156⟩,⟨(R u7 Z1146 7),Z5034,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2069 104),Z5777,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2858,(R Z6831 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4512 u63 63) u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u75 Z1386 75),Z5287,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2262,(R Z6024 u68 68),Z2262,Z2262⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4801 u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5534 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6424,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3412,(R Z7101 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4924,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u104 Z1855 104),Z5670,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2668,(R Z6716 u68 68),Z2668,Z2668⟩,⟨Z3710,Z7459,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z267,Z4100,Z7719,Z267⟩,⟨(R u20 Z1193 20),Z5211,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2119 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2911,(R Z6853 u68 68),Z2911,Z2911⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R Z4620 u63 63) u127 127),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u62 Z1516 62),(R Z5418 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2308,Z6092,Z2308,Z2308⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6971,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4839 u76 76),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1750,(R (R Z5577 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2560,(R Z6495 u28 28),Z2560,Z2560⟩,⟨Z3471,(R Z7152 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z4969 u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1919,Z5700,Z1919,Z1919⟩,⟨Z2693,(R (R Z6740 u68 68) u74 74),Z2693,Z2693⟩,⟨Z3763,(R Z7512 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3832,Z7584,(R u1 Z17 1)⟩,⟨Z1088,Z4993,Z1088,Z1088⟩,⟨(R u104 Z1963 104),(R Z5728 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2741,(R Z6789 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4252 u63 63) u127 127),Z7797,(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5241,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5862 u63 63) u127 127),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2954 121),(R Z6883 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z620,(R Z4716 u117 117),Z620,Z620⟩,⟨Z1614,(R (R Z5480 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6284,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨(R u126 Z3305 126),(R Z7055 u74 74),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4866 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5611,Z1794,Z1794⟩,⟨Z2613,Z6576,Z2613,Z2613⟩,⟨Z3610,Z7307,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7628,(R u1 Z38 1)⟩,⟨(R Z1124 u94 94),Z5013,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5751 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),(R Z6814 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4452,Z7830,(R u7 Z337 7)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5262,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u75 Z2235 75),(R Z5972 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,(R Z4746 u76 76),Z663,Z663⟩,⟨Z1659,(R Z5515 u93 93),Z1659,Z1659⟩,⟨(R u112 Z2431 112),Z6356,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3359,(R (R Z7072 u28 28) u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1832,(R (R Z5652 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2655,Z6648,Z2655,Z2655⟩,⟨Z3649,Z7384,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4036 u76 76) u117 117),(R Z7690 u28 28),(R u20 Z161 20)⟩,⟨(R u71 Z1161 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z5783 u117 117),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6838 u68 68),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),Z5300,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2270,(R Z6032 u74 74),Z2270,Z2270⟩,⟨(R (R Z3097 u28 28) u64 64),Z6939,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4814 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨Z2507,Z6444,Z2507,Z2507⟩,⟨Z3439,(R (R Z7118 u28 28) u74 74),Z3439,Z3439⟩⟩,⟨⟨(R Z969 u67 67),Z4931,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,(R (R Z5679 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u20 Z2673 20),(R Z6723 u68 68),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3716,Z7468,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z271,Z4112,(R Z7747 u28 28),Z271⟩,⟨Z1202,(R Z5218 u117 117),Z1202,Z1202⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2917,(R Z6857 u68 68),Z2917,Z2917⟩⟩,⟨⟨Z557,Z4644,Z557,Z557⟩,⟨Z1555,Z5434,Z1555,Z1555⟩,⟨Z2332,(R Z6112 u74 74),Z2332,Z2332⟩,⟨(R u62 Z3181 62),Z6984,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z764,(R (R Z4845 u76 76) u117 117),Z764,Z764⟩,⟨Z1755,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1755,Z1755⟩,⟨Z2585,Z6508,Z2585,Z2585⟩,⟨Z3509,(R Z7161 u74 74),Z3509,Z3509⟩⟩,⟨⟨Z1025,(R Z4976 u93 93),Z1025,Z1025⟩,⟨(R Z1923 u117 117),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2698,(R (R Z6745 u68 68) u74 74),Z2698,Z2698⟩,⟨Z3780,Z7518,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7590 u28 28),(R u65 Z22 65)⟩,⟨Z1102,Z4999,Z1102,Z1102⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R u62 Z2777 62),(R (R Z6796 u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4369 u93 93),Z7812,(R u71 Z321 71)⟩,⟨(R u90 Z1316 90),Z5245,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2213 u11 11),(R (R Z5867 u63 63) u127 127),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u121 Z2958 121),(R Z6888 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z629,(R (R Z4727 u63 63) u127 127),Z629,Z629⟩,⟨Z1637,Z5496,Z1637,Z1637⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6300,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3321,(R Z7059 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),(R Z4871 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u67 67),Z5615,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2632,Z6595,Z2632,Z2632⟩,⟨Z3616,Z7324,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7636,(R u1 Z44 1)⟩,⟨Z1129,Z5018,Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z5759,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,(R (R Z6819 u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4468 u63 63) u127 127),Z7839,(R u71 Z362 71)⟩,⟨(R u75 Z1373 75),(R (R Z5267 u63 63) u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2245,(R Z5988 u68 68),Z2245,Z2245⟩,⟨(R u57 Z3034 57),(R Z6922 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z669,(R (R (R Z4750 u63 63) u76 76) u127 127),Z669,Z669⟩,⟨(R u1 Z1674 1),(R Z5519 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6380,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3376,(R Z7076 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4898 u76 76) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1842,Z5658,Z1842,Z1842⟩,⟨Z2660,Z6668,Z2660,Z2660⟩,⟨Z3661,Z7421,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,Z7701,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5051 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R (R Z5787 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2885,(R (R Z6842 u28 28) u68 68),Z2885,Z2885⟩⟩,⟨⟨(R Z461 u26 26),Z4568,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1461,Z5304,Z1461,Z1461⟩,⟨Z2276,Z6049,Z2276,Z2276⟩,⟨Z3116,Z6955,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z725 7),(R Z4826 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,(R (R Z7133 u28 28) u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z4936 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1879,Z5685,Z1879,Z1879⟩,⟨Z2678,(R Z6729 u68 68),Z2678,Z2678⟩,⟨Z3733,Z7484,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z292,Z4195,(R Z7764 u28 28),Z292⟩,⟨Z1223,(R Z5223 u93 93),Z1223,Z1223⟩,⟨Z2138,(R Z5833 u117 117),Z2138,Z2138⟩,⟨(R u104 Z2923 104),(R Z6863 u68 68),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),Z4676,(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R Z1578 u63 63),Z5446,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2342,(R Z6168 u74 74),Z2342,Z2342⟩,⟨(R (R u62 Z3194 62) u64 64),Z6990,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z780 u48 48),(R Z4849 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1759,Z5589,Z1759,Z1759⟩,⟨Z2590,Z6528,Z2590,Z2590⟩,⟨Z3519,(R Z7171 u74 74),Z3519,Z3519⟩⟩,⟨⟨Z1041,Z4980,Z1041,Z1041⟩,⟨Z1942,Z5708,Z1942,Z1942⟩,⟨Z2706,(R Z6767 u68 68),Z2706,Z2706⟩,⟨Z3789,Z7537,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7595 u28 28),(R u65 Z30 65)⟩,⟨Z1108,Z5004,Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2786 62),(R Z6804 u68 68),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4392 u93 93),Z7817,(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5252,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u75 Z2222 75),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z2962 121),(R Z6892 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4736 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1649,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1649,Z1649⟩,⟨(R u126 Z2393 126),Z6316,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3335,(R Z7064 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z853 65),(R Z4877 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u67 67),(R (R Z5631 u63 63) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2643,Z6616,Z2643,Z2643⟩,⟨Z3620,Z7332,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z3996 u76 76) u93 93),(R Z7650 u28 28),(R (R Z87 u68 68) u74 74)⟩,⟨(R u7 Z1139 7),Z5027,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R Z5767 u63 63) u127 127),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z2832,(R Z6826 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4480,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1378,Z5275,Z1378,Z1378⟩,⟨Z2252,(R Z6004 u68 68),Z2252,Z2252⟩,⟨(R u121 Z3058 121),Z6926,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z693,(R Z4778 u76 76),Z693,Z693⟩,⟨(R u65 Z1694 65),(R Z5527 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6408,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3385,(R Z7095 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z943,(R (R (R Z4902 u63 63) u76 76) u127 127),Z943,Z943⟩,⟨Z1847,(R (R Z5662 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2664,Z6704,Z2664,Z2664⟩,⟨Z3675,(R Z7449 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4076,Z7708,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5056 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z6847 u28 28) u68 68),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4587 u63 63) u127 127),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u62 Z1504 62),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u112 Z2285 112),Z6068,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3120 u122 122),Z6962,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4833 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6480,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3454,(R Z7143 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z983 20),Z4963,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1894,Z5695,Z1894,Z1894⟩,⟨Z2683,(R (R Z6736 u68 68) u74 74),Z2683,Z2683⟩,⟨Z3752,Z7497,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z296,Z4204,Z7774,Z296⟩,⟨(R Z1230 u84 84),(R (R Z5231 u93 93) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2159,Z5854,Z2159,Z2159⟩,⟨(R u57 Z2939 57),(R Z6868 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,(R (R Z4691 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1600 u93 93),Z5455,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨(R u126 Z3201 126),Z7008,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z784 u48 48),(R Z4856 u76 76),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1763,Z5596,Z1763,Z1763⟩,⟨Z2599,(R Z6536 u28 28),Z2599,Z2599⟩,⟨Z3531,Z7295,Z3531,Z3531⟩⟩,⟨⟨(R Z1072 u117 117),Z4985,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1952 104),(R Z5713 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2716 u84 84),(R Z6775 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3808,Z7566,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R Z7578 u28 28),(R u1 Z12 1)⟩,⟨Z1077,(R (R Z4990 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1960,Z5723,Z1960,Z1960⟩,⟨Z2732,(R Z6784 u68 68),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z305 7),Z4244,Z7792,(R u7 Z305 7)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R Z2183 u122 122),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2945 57),(R Z6879 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,(R (R Z4707 u63 63) u127 127),Z609,Z609⟩,⟨(R (R Z1605 u93 93) u127 127),Z5473,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2365 62),Z6268,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7032,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R u112 Z804 112),(R Z4863 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1788,(R Z5604 u117 117),Z1788,Z1788⟩,⟨(R Z2610 u122 122),(R Z6564 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3579,Z7301,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7614,Z35⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5748 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2809 126),(R Z6809 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,(R (R (R Z4420 u63 63) u93 93) u127 127),Z7827,Z334⟩,⟨(R Z1363 u28 28),(R (R Z5257 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u75 Z2230 75),(R (R Z5960 u68 68) u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6898 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,(R Z4742 u76 76),Z654,Z654⟩,⟨(R Z1655 u94 94),(R Z5511 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6344,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3352,(R Z7069 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4890 u76 76) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1826,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1826,Z1826⟩,⟨Z2648,Z6632,Z2648,Z2648⟩,⟨Z3644,Z7371,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4016 u76 76),Z7683,(R u20 Z157 20)⟩,⟨(R u7 Z1148 7),(R (R Z5035 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z5778 u63 63) u127 127),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6832 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4516,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u75 Z1387 75),Z5290,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R Z2264 u48 48),(R Z6028 u68 68),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3092 u64 64),(R Z6936 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4807 u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5536 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6428,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3413,(R Z7105 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4925,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u104 Z1856 104),(R (R Z5671 u63 63) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2669,(R Z6718 u68 68),Z2669,Z2669⟩,⟨Z3712,Z7461,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z268,Z4104,Z7728,Z268⟩,⟨(R u20 Z1195 20),Z5212,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2121 121),Z5814,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2912 104),(R Z6854 u68 68),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),Z4628,(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R u62 Z1520 62),(R Z5419 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2310,Z6096,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6974,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4840 u76 76),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1752,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1752,Z1752⟩,⟨Z2581,(R Z6496 u28 28),Z2581,Z2581⟩,⟨Z3472,(R Z7154 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z4970 u93 93),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1920 u117 117),(R (R Z5701 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2694,(R (R Z6741 u68 68) u74 74),Z2694,Z2694⟩,⟨Z3775,Z7513,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,Z7586,(R u1 Z18 1)⟩,⟨Z1098,Z4994,Z1098,Z1098⟩,⟨(R u104 Z1965 104),Z5729,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2744,(R Z6791 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z317 7),Z4348,Z7799,(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5242,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5863 u117 117),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2955 121),(R Z6885 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z621,(R (R (R Z4719 u63 63) u117 117) u127 127),Z621,Z621⟩,⟨(R (R Z1628 u28 28) u64 64),Z5482,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),Z6288,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 (R u112 Z3306 112) 126),(R Z7056 u74 74),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,Z5612,Z1799,Z1799⟩,⟨Z2619,Z6580,Z2619,Z2619⟩,⟨Z3613,Z7320,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z7632,(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),Z5015,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5752 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),(R Z6816 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4456 u117 117),Z7832,(R u7 Z339 7)⟩,⟨Z1369,(R Z5264 u117 117),Z1369,Z1369⟩,⟨Z2236,(R Z5976 u68 68),Z2236,Z2236⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z664,(R (R Z4747 u76 76) u117 117),Z664,Z664⟩,⟨(R u1 Z1663 1),(R Z5516 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2434 112),Z6360,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3372,(R Z7073 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z907 90),(R Z4895 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨Z2656,Z6652,Z2656,Z2656⟩,⟨Z3651,Z7393,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,(R Z4044 u76 76),(R Z7693 u28 28),Z163⟩,⟨(R u71 Z1163 71),Z5048,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z5784 u117 117),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R Z2876 u127 127),(R (R Z6839 u28 28) u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z444,Z4548,Z444,Z444⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨Z2271,Z6040,Z2271,Z2271⟩,⟨Z3106,Z6940,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4820 u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R Z5545 u93 93),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3441,(R Z7119 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u20 Z971 20),(R Z4933 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1873,Z5681,Z1873,Z1873⟩,⟨(R u20 Z2675 20),(R Z6724 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3725,Z7470,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z287,Z4116,(R Z7752 u28 28),Z287⟩,⟨Z1210,Z5219,Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2920 104),(R Z6859 u68 68),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z559,(R (R Z4645 u63 63) u127 127),Z559,Z559⟩,⟨Z1556,(R (R Z5442 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2334,(R Z6120 u74 74),Z2334,Z2334⟩,⟨(R u62 Z3191 62),Z6985,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z770,(R Z4846 u76 76),Z770,Z770⟩,⟨Z1756,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1756,Z1756⟩,⟨Z2586,Z6512,Z2586,Z2586⟩,⟨Z3512,(R Z7162 u74 74),Z3512,Z3512⟩⟩,⟨⟨Z1032,(R Z4977 u93 93),Z1032,Z1032⟩,⟨Z1924,Z5705,Z1924,Z1924⟩,⟨Z2700,(R (R Z6746 u68 68) u74 74),Z2700,Z2700⟩,⟨Z3782,Z7520,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7591 u28 28),(R u65 Z23 65)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨Z1977,(R Z5739 u117 117),Z1977,Z1977⟩,⟨(R u62 Z2780 62),(R Z6797 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4372 u93 93),Z7813,(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5246 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2217,(R (R Z5868 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u121 Z2959 121),(R Z6889 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z632,(R (R Z4731 u63 63) u127 127),Z632,Z632⟩,⟨Z1638,(R (R Z5498 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6304,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3322,(R Z7060 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z847 65),(R Z4873 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u67 67),(R (R Z5616 u63 63) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2635,Z6596,Z2635,Z2635⟩,⟨Z3617,Z7325,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u76 76),Z7637,(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5760 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2826,(R Z6821 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4471,Z7849,(R u71 Z363 71)⟩,⟨(R u75 Z1375 75),Z5271,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2246,(R (R Z5992 u28 28) u68 68),Z2246,Z2246⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z675,(R Z4771 u76 76),Z675,Z675⟩,⟨(R u1 Z1675 1),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6392,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3378,(R Z7078 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4899 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u40 40),(R Z5659 u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2661,Z6672,Z2661,Z2661⟩,⟨Z3663,Z7428,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,Z7703,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R (R Z5788 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z6844 u28 28) u68 68),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z462,Z4572,Z462,Z462⟩,⟨Z1469,(R (R Z5306 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u112 Z2279 112),Z6052,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3117,Z6959,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z733 71),(R Z4828 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1734,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1734,Z1734⟩,⟨(R u57 Z2525 57),Z6464,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3447,(R (R Z7135 u28 28) u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u20 Z977 20),(R Z4952 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1885,(R (R Z5686 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u20 Z2679 20),(R (R Z6732 u68 68) u74 74),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3735,Z7490,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z293,(R Z4200 u93 93),(R Z7766 u28 28),Z293⟩,⟨Z1224,(R Z5227 u93 93),Z1224,Z1224⟩,⟨Z2141,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2141,Z2141⟩,⟨(R u104 Z2924 104),(R Z6865 u68 68),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z4680 u117 117),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R Z1579 u63 63),Z5448,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2344,Z6236,Z2344,Z2344⟩,⟨(R u126 Z3195 126),(R Z6992 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z781 u48 48),(R Z4850 u76 76),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1760,Z5590,Z1760,Z1760⟩,⟨Z2593,Z6529,Z2593,Z2593⟩,⟨Z3522,(R Z7172 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z1044,Z4981,Z1044,Z1044⟩,⟨Z1949,Z5709,Z1949,Z1949⟩,⟨Z2709,(R (R Z6769 u28 28) u68 68),Z2709,Z2709⟩,⟨Z3803,Z7538,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7596 u28 28),(R u65 Z31 65)⟩,⟨Z1109,Z5006,Z1109,Z1109⟩,⟨(R u7 Z1995 7),(R Z5743 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),(R Z6805 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4400 u93 93),Z7819,(R u71 Z330 71)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨Z2223,(R (R Z5872 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u121 Z2963 121),(R Z6893 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4738 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1650,(R (R Z5507 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u126 Z2394 126),Z6320,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R Z7065 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4879 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨Z2644,Z6620,Z2644,Z2644⟩,⟨Z3632,Z7335,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3999 u76 76),Z7665,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5774,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R Z2850 u63 63),(R Z6827 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4496,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u75 Z1379 75),(R (R Z5276 u63 63) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2256,(R Z6008 u68 68),Z2256,Z2256⟩,⟨(R u121 Z3059 121),Z6928,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4781 u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1695 65),(R Z5529 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6412 u28 28),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3386,(R Z7096 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z956,(R (R (R Z4903 u63 63) u76 76) u127 127),Z956,Z956⟩,⟨(R u104 Z1849 104),Z5664,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2665,Z6708,Z2665,Z2665⟩,⟨Z3677,(R Z7451 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4080,Z7712,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R Z5208 u93 93),Z1177,Z1177⟩,⟨(R u121 Z2112 121),(R (R Z5795 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2907 104),(R Z6848 u68 68),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u75 Z535 75),(R (R Z4588 u63 63) u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u62 Z1509 62),Z5310,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2292 u76 76),Z6072,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R Z3121 u122 122),Z6964,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4835 u76 76),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1743,(R (R Z5573 u93 93) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6484,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,(R Z7145 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z4965 u63 63) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1895,Z5696,Z1895,Z1895⟩,⟨(R u20 Z2684 20),(R (R Z6737 u68 68) u74 74),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3754,Z7499,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z297,Z4207,Z7775,Z297⟩,⟨(R Z1231 u84 84),(R Z5232 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2161,Z5855,Z2161,Z2161⟩,⟨(R u57 Z2940 57),(R Z6870 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z602,(R (R Z4692 u63 63) u127 127),Z602,Z602⟩,⟨(R (R Z1601 u93 93) u127 127),Z5458,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2348,Z6252,Z2348,Z2348⟩,⟨(R u126 Z3202 126),Z7012,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u112 Z794 112),(R Z4857 u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1764,(R (R Z5597 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2602,(R Z6544 u28 28),Z2602,Z2602⟩,⟨Z3534,(R Z7297 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z4986,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1953 104),Z5714,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2717 u84 84),(R Z6776 u68 68),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3823,Z7567,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33765 ok33765)
