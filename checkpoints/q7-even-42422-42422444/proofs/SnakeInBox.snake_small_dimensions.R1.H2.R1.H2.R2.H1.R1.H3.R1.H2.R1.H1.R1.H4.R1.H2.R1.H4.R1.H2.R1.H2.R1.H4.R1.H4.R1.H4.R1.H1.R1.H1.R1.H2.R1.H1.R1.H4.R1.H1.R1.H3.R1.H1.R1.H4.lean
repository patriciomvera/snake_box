import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s24741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084324429206577840156) (lf 57349) (lf 57349)) (node (lf 12349489300) (lf 9150611981338590085174) (lf 12349489300) (lf 12349489300)) (node (lf 121510733373595) (lf 972878683709308936) (lf 121510733373595) (lf 121510733373595)) (lf 3187075)) (node (node (lf 253969) (lf 117659287601196) (lf 253969) (lf 253969)) (node (lf 1017928978064244931) (lf 8486529200181396406336) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859683) (lf 7674611231267590848538) (lf 1859683) (lf 1859683)) (lf 3506491)) (node (node (lf 14564139159) (lf 119860995244116) (lf 14564139159) (lf 14564139159)) (node (lf 15705137346) (lf 1053968763756265548) (lf 15705137346) (lf 15705137346)) (lf 9224444023324234498218) (lf 3457393)) (node (node (lf 125905692565637) (lf 1053936877918847020) (lf 125905692565637) (lf 125905692565637)) (node (lf 972894631594852500) (lf 104463000838156) (lf 972894631594852500) (lf 972894631594852500)) (lf 811059) (lf 1026920777309929483))) (node (node (node (lf 1597603) (lf 7379562406379015110684) (lf 1597603) (lf 1597603)) (node (lf 9076626847213796245654) (lf 123151745384506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 8191020978444014092300) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (node (lf 1026937276696404162) (lf 8486457146985404858440) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778806341) (lf 101166210400294) (lf 6778806341) (lf 6778806341)) (lf 3260743)) (node (node (lf 85232590957989897410068490) (lf 126458467762266) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7449747535) (lf 9150593983432754987092) (lf 7449747535) (lf 7449747535)) (lf 15906726117) (lf 3391869)) (node (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 1108004270019068054) (lf 936833392740794394) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 958549) (lf 1053947873035026443))) (node (node (node (lf 11074183301) (lf 981870486714155036) (lf 11074183301) (lf 11074183301)) (node (lf 1414163272303001626) (lf 1117018059967332410) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510338127) (lf 8781415867995595816972) (lf 6510338127) (lf 6510338127)) (lf 3277079)) (node (node (lf 10537312403) (lf 16643981370) (lf 10537312403) (lf 10537312403)) (node (lf 48933703852103) (lf 8634103157169387765832) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 104465416372272) (lf 61029808136231) (lf 61029808136231)) (lf 3473749)) (node (node (lf 10537361549) (lf 131957099724906) (lf 10537361549) (lf 10537361549)) (node (lf 131956429430984) (lf 9150639020528540401750) (lf 131956429430984) (lf 131956429430984)) (lf 16040943847) (lf 954848888546885643)) (node (node (lf 1062944631225090188) (lf 7896071254737473241142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900407449987498056) (lf 1130525563669954602) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1117028512710705334) (lf 1053958868151468043))) (node (node (node (lf 221195) (lf 8265123215508996046876) (lf 221195) (lf 221195)) (node (lf 175926223011888) (lf 1053947873035124800) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401457348696) (lf 8781559983183671934988) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195179)) (node (node (lf 10256777031044682629126) (lf 123158724870216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 114912455598217) (lf 1117009263874179148) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121098313) (lf 972891881070067792) (lf 8121098313) (lf 8121098313)) (lf 3408225)) (node (node (lf 2885984291) (lf 8265006130714777223212) (lf 2885984291) (lf 2885984291)) (node (lf 14430134467) (lf 9150621013826612281444) (lf 14430134467) (lf 14430134467)) (lf 132507057660081) (lf 15704342539)) (node (node (lf 12953460909) (lf 1116992771199696950) (lf 12953460909) (lf 12953460909)) (node (lf 16711885013) (lf 138003609010270) (lf 16711885013) (lf 16711885013)) (lf 2056413) (lf 94568469331996)))) (node (node (node (node (lf 548869) (lf 8412490002516081475612) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 1008911876090232890) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1071961174046523400) (lf 120410684874907) (lf 120410684874907)) (lf 3260675)) (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (node (lf 55531042054213) (lf 9150639008433912496192) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 909828290133966874) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 14563844233) (lf 128657088397396) (lf 14563844233) (lf 14563844233)) (node (lf 44535388921925) (lf 1117024657037197388) (lf 44535388921925) (lf 44535388921925)) (lf 1941613) (lf 3424627)) (node (node (lf 1324087979878400006) (lf 8265096202707324796972) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 52232775721031) (lf 138001461182484) (lf 52232775721031) (lf 52232775721031)) (lf 2023651) (lf 5100748811))) (node (node (node (lf 4630585349) (lf 8412580074508629049372) (lf 4630585349) (lf 4630585349)) (node (lf 1515703) (lf 136347495530554) (lf 1515703) (lf 1515703)) (node (lf 6241755165) (lf 8781325796003048243212) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 1026937276495052932) (lf 8412679177889687191624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076771388835266596) (lf 999900283486847014) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244363)) (node (node (lf 14631010459) (lf 125359358771296) (lf 14631010459) (lf 14631010459)) (node (lf 6375989319) (lf 9150666041026793046100) (lf 6375989319) (lf 6375989319)) (lf 15906676909) (lf 3506557)) (node (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 1130496976098770982) (lf 53332287348821) (lf 53332287348821)) (lf 8121147479) (lf 1008916274136809483))) (node (node (node (lf 188423) (lf 1080949679992700956) (lf 188423) (lf 188423)) (node (lf 4362575931) (lf 900825483691229248) (lf 4362575931) (lf 4362575931)) (node (lf 6376087583) (lf 8781442889593360089100) (lf 6376087583) (lf 6376087583)) (lf 3244315)) (node (node (lf 14295474325) (lf 117660629778496) (lf 14295474325) (lf 14295474325)) (node (lf 48933166964745) (lf 8855473093253559795784) (lf 48933166964745) (lf 48933166964745)) (node (lf 135255434215590) (lf 12752191558) (lf 135255434215590) (lf 135255434215590)) (lf 3277145)) (node (node (lf 14832345229) (lf 7084369473998944649260) (lf 14832345229) (lf 14832345229)) (node (lf 131956429430984) (lf 9150593986731289870426) (lf 131956429430984) (lf 131956429430984)) (lf 7584211025) (lf 1026906483658555403)) (node (node (lf 1564849) (lf 900819986133090358) (lf 1564849) (lf 1564849)) (node (lf 14564384981) (lf 138000521019440) (lf 14564384981) (lf 14564384981)) (lf 140754200477912) (lf 1053959967663112203))) (node (node (node (lf 15944059559941) (lf 8412724189696705167388) (lf 15944059559941) (lf 15944059559941)) (node (lf 17248559295) (lf 8412670166292385923136) (lf 17248559295) (lf 17248559295)) (node (lf 123710025179345) (lf 104465953882132) (lf 123710025179345) (lf 123710025179345)) (lf 3391789)) (node (node (lf 14429905047) (lf 131954818023496) (lf 14429905047) (lf 14429905047)) (node (lf 114362699776136) (lf 1026940568519524428) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076801067) (lf 972885284402954308) (lf 61030076801067) (lf 61030076801067)) (lf 3391845)) (node (node (lf 11476967587) (lf 900814488574951468) (lf 11476967587) (lf 11476967587)) (node (lf 8043744303020015894674) (lf 9150639029324633423974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1085498367919390896) (lf 864785690750451723)) (node (node (lf 131954281685164) (lf 8486457137089800208438) (lf 131954281685164) (lf 131954281685164)) (node (lf 16711885001) (lf 138004682096710) (lf 16711885001) (lf 16711885001)) (lf 140754267504860) (lf 109961632350236)))) (node (node (node (node (lf 548883) (lf 8412535038512355262492) (lf 548883) (lf 548883)) (node (lf 11437512780695877238806) (lf 954873077803057210) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224362949183415074970) (lf 5534689831825006821388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3482023)) (node (node (lf 5435957261) (lf 12214288438) (lf 5435957261) (lf 5435957261)) (node (lf 97926681115941660810297348) (lf 981894675969966152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 8191291202118238208026) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 1777849) (lf 123159664394326) (lf 1777849) (lf 1777849)) (node (lf 51132727140365) (lf 8634040113371674230868) (lf 51132727140365) (lf 51132727140365)) (lf 7315742765) (lf 3408249)) (node (node (lf 126456052375714) (lf 9150548925446248644652) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232641372183) (lf 1130496975293464602) (lf 52232641372183) (lf 52232641372183)) (lf 2056403) (lf 128649974464523))) (node (node (node (lf 4630683653) (lf 7896107269240841109532) (lf 4630683653) (lf 4630683653)) (node (lf 16711622839) (lf 1008923970718318650) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 6272640659568023879692) (lf 15101305045) (lf 15101305045)) (lf 3178773)) (node (node (lf 1220629) (lf 14227767354) (lf 1220629) (lf 1220629)) (node (lf 98531217821732469624815622) (lf 8412697192288196706376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129757741858980) (lf 8191327237512327004198) (lf 129757741858980) (lf 129757741858980)) (lf 3490125)) (node (node (lf 15944730714125) (lf 136354475212896) (lf 15944730714125) (lf 15944730714125)) (node (lf 53331750395977) (lf 9150566962934502342742) (lf 53331750395977) (lf 53331750395977)) (lf 7584211047) (lf 3408255)) (node (node (lf 90673421238059478307602444) (lf 9150638997438796218412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526963769431) (lf 138001461329958) (lf 66526963769431) (lf 66526963769431)) (lf 974903) (lf 117653516156939))) (node (node (node (lf 1188959098322862084) (lf 8265096193911231774748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4362575901) (lf 8265042170506912530496) (lf 4362575901) (lf 4362575901)) (node (lf 123160269373654) (lf 936849886958714892) (lf 123160269373654) (lf 123160269373654)) (lf 3473693)) (node (node (lf 10537312389) (lf 126456722931776) (lf 10537312389) (lf 10537312389)) (node (lf 5973286981) (lf 9150666034429723279432) (lf 5973286981) (lf 5973286981)) (node (lf 8121016421) (lf 130854635896942) (lf 8121016421) (lf 8121016421)) (lf 3440987)) (node (node (lf 6375596055) (lf 864785690750566444) (lf 6375596055) (lf 6375596055)) (node (lf 5704933443) (lf 9150612001129799385178) (lf 5704933443) (lf 5704933443)) (lf 7584194609) (lf 622603)) (node (node (lf 1958059) (lf 8265042165009354391606) (lf 1958059) (lf 1958059)) (node (lf 136903762043081) (lf 1130534360165761072) (lf 136903762043081) (lf 136903762043081)) (lf 140754200232120) (lf 1053962166686400523))) (node (node (node (lf 81000834017446539126980612) (lf 8855464061865049227292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4765294659) (lf 8412679173491640680512) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 104465953898518) (lf 123709890961617) (lf 123709890961617)) (lf 3359031)) (node (node (lf 10134659209) (lf 14630469708) (lf 10134659209) (lf 10134659209)) (node (lf 1663051) (lf 1035951066443415628) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535279146) (lf 972888582937837642) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3391851)) (node (node (lf 12013887651) (lf 8633977040986658373676) (lf 12013887651) (lf 12013887651)) (node (lf 102762974726248130400632900) (lf 1130480481410842632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974965) (lf 1008900880973791243)) (node (node (lf 1499315) (lf 8412679167994082541622) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625001034) (lf 1130534361910591562) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 17249018097) (lf 119857237147676)))) (node (node (node (node (lf 1335429) (lf 981870486714007580) (lf 1335429) (lf 1335429)) (node (lf 135802505322647) (lf 1026930672914726970) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 855765302456254476) (lf 6241869909) (lf 6241869909)) (lf 3211529)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 125908377215173) (lf 7896161336625625464904) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 828755801064947750) (lf 15772442819) (lf 15772442819)) (lf 3342661)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (node (lf 100344827939107644646129676) (lf 8855419056655101018196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315693645) (lf 3539321)) (node (node (lf 15772000427) (lf 9150566939844758159404) (lf 15772000427) (lf 15772000427)) (node (lf 122610110881943) (lf 1130511268944838682) (lf 122610110881943) (lf 122610110881943)) (lf 1728691) (lf 963875879145439243))) (node (node (node (lf 13221568645) (lf 8486403079600620503068) (lf 13221568645) (lf 13221568645)) (node (lf 16711688377) (lf 1117015860944044090) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 1243039678521843716) (lf 15301640250) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 44535120453701) (lf 8634085142770878251080) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 936853187506864170) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 10478164998020038606860) (lf 136354743648356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101553310987325458780586000) (lf 9150593984532266614870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13503521126143666995278) (lf 3539327)) (node (node (lf 97318390243469) (lf 1026920777309962294) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 1130525563401519142) (lf 66526426865737) (lf 66526426865737)) (lf 16712130743) (lf 128649974611979))) (node (node (node (lf 1188989885118226438) (lf 9150539909450900865052) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1581121) (lf 954868679756578880) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 972881982512627724) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 1237015) (lf 13422395464) (lf 1237015) (lf 1237015)) (node (lf 48933703852041) (lf 1026937269984591948) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121016393) (lf 114361557975110) (lf 8121016393) (lf 8121016393)) (lf 3244383)) (node (node (lf 1843393) (lf 1116987273641410604) (lf 1843393) (lf 1843393)) (node (lf 14698586323) (lf 8486529217773582450784) (lf 14698586323) (lf 14698586323)) (lf 132507192107185) (lf 15033171979)) (node (node (lf 1450033) (lf 8855337975369133785142) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 16845881414) (lf 136904298930389) (lf 136904298930389)) (lf 761917) (lf 1080987063388209163))) (node (node (node (lf 11543879812) (lf 105564659515436) (lf 11543879812) (lf 11543879812)) (node (lf 14161584323) (lf 9150566950839874437184) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 828753601236353050) (lf 15101272273) (lf 15101272273)) (lf 3359035)) (node (node (lf 1515671) (lf 15704342604) (lf 1515671) (lf 1515671)) (node (lf 99740291233317385788735498) (lf 1035953265466703948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900137643) (lf 972891874627551302) (lf 130307900137643) (lf 130307900137643)) (lf 3285391)) (node (node (lf 125905692565667) (lf 981879282807177260) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311307415701) (lf 138001461084168) (lf 119311307415701) (lf 119311307415701)) (lf 974947) (lf 864791188308672523)) (node (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 104465953783816) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17248952513) (lf 128653330300956))))) (node (node (node (node (node (lf 90117) (lf 7379472334386467536924) (lf 90117) (lf 90117)) (node (lf 101167016476820) (lf 9150620988537844842550) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610245066955) (lf 882809989696618504) (lf 122610245066955) (lf 122610245066955)) (lf 3195139)) (node (node (lf 647185) (lf 119858310889516) (lf 647185) (lf 647185)) (node (lf 1613893) (lf 8855464081656258527296) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 8781415875692177211418) (lf 6913040483) (lf 6913040483)) (lf 3522875)) (node (node (lf 1220745) (lf 123159530176596) (lf 1220745) (lf 1220745)) (node (lf 15705260235) (lf 1080990361923141708) (lf 15705260235) (lf 15705260235)) (lf 9224444023324234301610) (lf 3482023)) (node (node (lf 15369281669) (lf 1080958476085723180) (lf 15369281669) (lf 15369281669)) (node (lf 990909030104334484) (lf 138001461116940) (lf 990909030104334484) (lf 990909030104334484)) (lf 679987) (lf 1080963973643681803))) (node (node (node (lf 106663500726404) (lf 7822284264148849655836) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653869361651826838) (lf 125351037075514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 8781316788803793485836) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (node (lf 954873085387358340) (lf 8634031099575349706824) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693637) (lf 909828290939273254) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 120407060603027) (lf 128657491050586) (lf 120407060603027) (lf 120407060603027)) (node (lf 5302214727) (lf 8855464092651374805076) (lf 5302214727) (lf 5302214727)) (lf 15906726061) (lf 3416479)) (node (node (lf 26941055131661) (lf 8486529189186280128556) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568621101206) (lf 999883787524096026) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2023543) (lf 1080969471201902603))) (node (node (node (lf 13221666949) (lf 1008892084881031196) (lf 13221666949) (lf 13221666949)) (node (lf 1414163272302936090) (lf 1053968763756265530) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510338079) (lf 855780695619272716) (lf 6510338079) (lf 6510338079)) (lf 3326231)) (node (node (lf 117108525670547) (lf 109964048269376) (lf 117108525670547) (lf 117108525670547)) (node (lf 5436416071) (lf 8855464086054305038408) (lf 5436416071) (lf 5436416071)) (node (lf 135255904018658) (lf 972881984928546864) (lf 135255904018658) (lf 135255904018658)) (lf 3490133)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (node (lf 15034097864) (lf 9150666042126304673878) (lf 15034097864) (lf 15034097864)) (lf 131957436268774) (lf 963856087935844363)) (node (node (lf 1062946280693858444) (lf 8265006136212335362102) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509781) (lf 138001058758704) (lf 123709622509781) (lf 123709622509781)) (lf 2039929) (lf 1080980466318344203))) (node (node (node (lf 352267) (lf 8412697168098940895260) (lf 352267) (lf 352267)) (node (lf 106115691389105) (lf 1116998268757835840) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348688) (lf 8781587004781436207116) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244331)) (node (node (lf 10256777044238822162438) (lf 125357748158536) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 119310502109321) (lf 1008923970718318668) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068057160) (lf 999917876880851032) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3440993)) (node (node (lf 2886000675) (lf 8412580083304722071596) (lf 2886000675) (lf 2886000675)) (node (lf 14430134419) (lf 8855491123045232099428) (lf 14430134419) (lf 14430134419)) (lf 141303419117745) (lf 16643981323)) (node (node (lf 16174686381) (lf 7896161326730020814902) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930377) (lf 138004682752110) (lf 136904298930377) (lf 136904298930377)) (lf 2105581) (lf 100066027552796)))) (node (node (node (node (lf 155659) (lf 8633850931400998748188) (lf 155659) (lf 155659)) (node (lf 1396146124410372118) (lf 1026926274868150330) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9224371956933029675210) (lf 936823494653034504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443)) (node (node (lf 9961593097067841011718) (lf 128654404042796) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 55531042086981) (lf 9150666030031676768320) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 936849887898239002) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 14564139157) (lf 131955623329876) (lf 14564139157) (lf 14564139157)) (node (lf 44535388921869) (lf 8043744303011894837332) (lf 44535388921869) (lf 44535388921869)) (lf 7584194667) (lf 3506547)) (node (node (lf 1324114368157466630) (lf 8634031084182186917932) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 52232775720983) (lf 138001058545686) (lf 52232775720983) (lf 52232775720983)) (lf 2023635) (lf 116553870163979))) (node (node (node (lf 1409392645) (lf 9150449837458353291292) (lf 1409392645) (lf 1409392645)) (node (lf 16711622839) (lf 1008922871206674490) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 6272586616372495335436) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 12013756563) (lf 12885426234) (lf 12013756563) (lf 12013756563)) (node (lf 1026937276696404100) (lf 8634040106774604464200) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 125909316706469) (lf 1071957877524906022) (lf 125909316706469) (lf 125909316706469)) (lf 3375437)) (node (node (lf 119857237680274) (lf 126458870415456) (lf 119857237680274) (lf 119857237680274)) (node (lf 7449731143) (lf 8265123247394833252438) (lf 7449731143) (lf 7449731143)) (lf 1957999) (lf 3539325)) (node (node (lf 90673421238059478307651620) (lf 8634112148975479734316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106603593) (lf 1130500274633703462) (lf 48934106603593) (lf 48934106603593)) (lf 8121147447) (lf 1026930672914726923))) (node (node (node (lf 319495) (lf 1116978477548535836) (lf 319495) (lf 319495)) (node (lf 4094124077) (lf 7822320312737077985344) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 104465953816588) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 1220741) (lf 119859653066816) (lf 1220741) (lf 1220741)) (node (lf 4899528713) (lf 9150620998433449492552) (lf 4899528713) (lf 4899528713)) (node (lf 135255904018598) (lf 114361961480272) (lf 135255904018598) (lf 135255904018598)) (lf 3342681)) (node (node (lf 990878240020267148) (lf 7379517379178834346028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728595) (lf 8486529214475047567450) (lf 1728595) (lf 1728595)) (lf 7584210993) (lf 1053928081825431563)) (node (node (lf 1958065) (lf 7822320307239519846454) (lf 1958065) (lf 1958065)) (node (lf 123709622509769) (lf 1130514568956166192) (lf 123709622509769) (lf 123709622509769)) (lf 140754200477880) (lf 1080981565829988363))) (node (node (node (lf 42334217805837) (lf 8855446047466539712540) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953526449) (lf 9150539929242110165056) (lf 12953526449) (lf 12953526449)) (node (lf 15101321433) (lf 936849887495585812) (lf 15101321433) (lf 15101321433)) (lf 3457325)) (node (node (lf 118209782145171) (lf 136352864600136) (lf 118209782145171) (lf 118209782145171)) (node (lf 118760746287240) (lf 1080983764853276748) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076604459) (lf 118760007204934) (lf 61030076604459) (lf 61030076604459)) (lf 3424613)) (node (node (lf 12013838499) (lf 7822320301741961707564) (lf 12013838499) (lf 12013838499)) (node (lf 1744981) (lf 9150666050922397696102) (lf 1744981) (lf 1744981)) (lf 9445818464107209818288) (lf 94563100622859)) (node (node (lf 1466419) (lf 8855392018564662329398) (lf 1466419) (lf 1466419)) (node (lf 9150593986187843240136) (lf 1130517869235929162) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 210014640652382) (lf 10469605404)))) (node (node (node (node (lf 548899) (lf 864776894657544220) (lf 548899) (lf 548899)) (node (lf 1396180759362191382) (lf 963880277192015930) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9224371956382669815962) (lf 6124985642184786214924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567)) (node (node (lf 3288473609) (lf 105565330604086) (lf 3288473609) (lf 3288473609)) (node (lf 117111478853827) (lf 1008916274136842312) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 8781587012478017601562) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 14564139145) (lf 125358687682646) (lf 14564139145) (lf 14564139145)) (node (lf 59928551661581) (lf 8855401042256591503444) (lf 59928551661581) (lf 59928551661581)) (lf 7584194661) (lf 3424633)) (node (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 1130500273828397082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056371) (lf 131948912001035))) (node (node (node (lf 9463472261) (lf 8043681221830785957916) (lf 9463472261) (lf 9463472261)) (node (lf 1581241) (lf 1117010363385823290) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 828753600296828940) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 1243008891726479364) (lf 14362001466) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 98531217821735768226848774) (lf 9150566955237920948296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909249589412) (lf 8781650069469870669862) (lf 125909249589412) (lf 125909249589412)) (lf 3178833)) (node (node (lf 33537050976269) (lf 126459138850916) (lf 33537050976269) (lf 33537050976269)) (node (lf 62127843418185) (lf 8412724221582542372950) (lf 62127843418185) (lf 62127843418185)) (lf 7449960551) (lf 3441023)) (node (node (lf 97318390292621) (lf 9150666019036560490540) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 1130514568285077542) (lf 66526426882121) (lf 66526426882121)) (lf 7986667575) (lf 119852807847947))) (node (node (node (lf 9740205138888510980100) (lf 8412670146501176623132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094009373) (lf 8412616123096857378880) (lf 4094009373) (lf 4094009373)) (node (lf 15034212570) (lf 104463000453132) (lf 15034212570) (lf 15034212570)) (lf 3490077)) (node (node (lf 117108525670533) (lf 128655746220096) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933166948361) (lf 963886874261880908) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913040457) (lf 107764488126532) (lf 6913040457) (lf 6913040457)) (lf 3473755)) (node (node (lf 1581213) (lf 900814488306401324) (lf 1581213) (lf 1581213)) (node (lf 5704933395) (lf 8634112174264247173210) (lf 5704933395) (lf 5704933395)) (lf 7583965233) (lf 14227767307)) (node (node (lf 1564839) (lf 8412616117599299239990) (lf 1564839) (lf 1564839)) (node (lf 14564384969) (lf 12752191605) (lf 14564384969) (lf 14564384969)) (lf 2056427) (lf 1080983764853276683))) (node (node (node (lf 95118293049477) (lf 9150611967044938924060) (lf 95118293049477) (lf 95118293049477)) (node (lf 5033746499) (lf 9150548936441364922432) (lf 5033746499) (lf 5033746499)) (node (lf 15101305049) (lf 101165136658454) (lf 15101305049) (lf 15101305049)) (lf 3408183)) (node (node (lf 12416376981) (lf 15033172044) (lf 12416376981) (lf 12416376981)) (node (lf 58829979623499) (lf 1053965465221333068) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355929156955920744490) (lf 999917877283504216) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457387)) (node (node (lf 15235113123) (lf 8855337969871575646252) (lf 15235113123) (lf 15235113123)) (node (lf 102762974726248130400632852) (lf 1130496974085505032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958563) (lf 1026915279751708683)) (node (node (lf 1466531) (lf 8855401025763917086774) (lf 1466531) (lf 1466531)) (node (lf 12765570287955625000986) (lf 1130534363252768862) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 17249018081) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 1008892084880883740) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 1080973869248479290) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 666609715362562060) (lf 6241869901) (lf 6241869901)) (lf 3227913)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (node (lf 117111478853765) (lf 8043735289215570313288) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 828759099599880230) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 50031738724379) (lf 136353804124246) (lf 50031738724379) (lf 50031738724379)) (node (lf 100344827939109294114897932) (lf 8412724220483030745172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315693613) (lf 3187075)) (node (node (lf 129204227498147) (lf 8412724198492798189612) (lf 129204227498147) (lf 129204227498147)) (node (lf 1108007568621101266) (lf 137999044624410) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1126035161941164210) (lf 981890277923356683))) (node (node (node (lf 10000375941) (lf 8855337961075482624028) (lf 10000375941) (lf 10000375941)) (node (lf 33539064422427) (lf 1035953265466703930) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 855777397084340236) (lf 53332690034775) (lf 53332690034775)) (lf 3162391)) (node (node (lf 10537312403) (lf 15435874362) (lf 10537312403) (lf 10537312403)) (node (lf 48933166964805) (lf 8855446071655795523656) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1071961176328224810) (lf 7449927751) (lf 7449927751)) (lf 3375445)) (node (node (lf 85837127663780156267462668) (lf 128658296356966) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101553901283135817486237712) (lf 8486529212276024311894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192090855) (lf 10469212171)) (node (node (lf 130304007577741) (lf 1080963973643714614) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769417) (lf 1130500274902138922) (lf 66526963769417) (lf 66526963769417)) (lf 16577781975) (lf 131948912148491))) (node (node (node (lf 13490004101) (lf 8043744272225569259548) (lf 13490004101) (lf 13490004101)) (node (lf 175926223011888) (lf 981890277923455040) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690051161) (lf 999903580276899852) (lf 53332690051161) (lf 53332690051161)) (lf 3260711)) (node (node (lf 47832446984211) (lf 116561655005256) (lf 47832446984211) (lf 47832446984211)) (node (lf 5436416009) (lf 1035944469373550668) (lf 5436416009) (lf 5436416009)) (node (lf 8121098341) (lf 118759604551750) (lf 8121098341) (lf 8121098341)) (lf 3277151)) (node (node (lf 15033958556) (lf 7379562415175108132908) (lf 15033958556) (lf 15033958556)) (node (lf 14295916739) (lf 8855464099248444571744) (lf 14295916739) (lf 14295916739)) (lf 141303419363537) (lf 15301640199)) (node (node (lf 62126769446957) (lf 9150485880549023481910) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272277) (lf 138002266832970) (lf 15101272277) (lf 15101272277)) (lf 1711431637323710524) (lf 1053967664244621323))) (node (node (node (lf 11544002701) (lf 109962706092076) (lf 11544002701) (lf 11544002701)) (node (lf 15235326147) (lf 8412724209487914467392) (lf 15235326147) (lf 15235326147)) (node (lf 17248821465) (lf 6494019610548032061466) (lf 17248821465) (lf 17248821465)) (lf 3391803)) (node (node (lf 1777815) (lf 16107044940) (lf 1777815) (lf 1777815)) (node (lf 129207314768067) (lf 1053967664244621388) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 1071978764487606342) (lf 131407411765419) (lf 131407411765419)) (lf 3309935)) (node (node (lf 15369281699) (lf 1008900880974053420) (lf 15369281699) (lf 15369281699)) (node (lf 121510330671253) (lf 1130496974353940492) (lf 121510330671253) (lf 121510330671253)) (lf 974931) (lf 100060658843659)) (node (node (lf 12416606373) (lf 9150593966940080570422) (lf 12416606373) (lf 12416606373)) (node (lf 122610379350219) (lf 882806691161735176) (lf 122610379350219) (lf 122610379350219)) (lf 17248821441) (lf 131951865233436))))) (node (node (node (node (node (lf 155653) (lf 774704902915325980) (lf 155653) (lf 155653)) (node (lf 11946721428) (lf 8855491097756464660534) (lf 11946721428) (lf 11946721428)) (node (lf 122610245066907) (lf 104462732017672) (lf 122610245066907) (lf 122610245066907)) (lf 3227907)) (node (node (lf 90119) (lf 123156845821996) (lf 90119) (lf 90119)) (node (lf 46734412161093) (lf 9150611986836148224064) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 7674638252865355120666) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 1777813) (lf 125358553464916) (lf 1777813) (lf 1777813)) (node (lf 128657491845314) (lf 1080992560946430028) (lf 128657491845314) (lf 128657491845314)) (lf 9224435015574619766954) (lf 3359091)) (node (node (lf 1026915284114751620) (lf 1116987273641558060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990910679573102740) (lf 1130514566540247052) (lf 990910679573102740) (lf 990910679573102740)) (lf 13651122103079349665842) (lf 105557411708939))) (node (node (node (lf 872488965) (lf 7896071240443822080028) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 126450682921018) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 6493929530858903093260) (lf 6241820749) (lf 6241820749)) (lf 3326221)) (node (node (lf 14161191059) (lf 128655075131446) (lf 14161191059) (lf 14161191059)) (node (lf 1026930679425286276) (lf 9150539933640156676168) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 936849888703545382) (lf 7315693605) (lf 7315693605)) (lf 3342663)) (node (node (lf 10470252690) (lf 131956025983066) (lf 10470252690) (lf 10470252690)) (node (lf 6375989323) (lf 9150611997831264501844) (lf 6375989323) (lf 6375989323)) (lf 16175177957) (lf 3441021)) (node (node (lf 59926672416811) (lf 8634103141776224976940) (lf 59926672416811) (lf 59926672416811)) (node (lf 1108007568553951382) (lf 1130525562596212762) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 991351) (lf 109956263641099))) (node (node (node (lf 13221798021) (lf 1026906483658948636) (lf 13221798021) (lf 13221798021)) (node (lf 11584825526706189451290) (lf 1080990361923141690) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 792710504929165324) (lf 6376087639) (lf 6376087639)) (lf 3162395)) (node (node (lf 14295408787) (lf 12885524544) (lf 14295408787) (lf 14295408787)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 1071961176730878000) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490135)) (node (node (lf 86322065875085) (lf 136355548954736) (lf 86322065875085) (lf 86322065875085)) (node (lf 16107839688) (lf 8412724223781565628506) (lf 16107839688) (lf 16107839688)) (lf 1974385) (lf 981870486713761803)) (node (node (lf 1450155) (lf 8412580088802280210486) (lf 1450155) (lf 1450155)) (node (lf 119311441764553) (lf 104465416757296) (lf 119311441764553) (lf 119311441764553)) (lf 8121147481) (lf 981902372551442443))) (node (node (node (lf 614411) (lf 8855419025868775440412) (lf 614411) (lf 614411)) (node (lf 12953575609) (lf 7896161332227578953792) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 8781623033578455236620) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260715)) (node (node (lf 12282159251) (lf 126457259802696) (lf 12282159251) (lf 12282159251)) (node (lf 119311039013001) (lf 1117010363385823308) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 1071975470918910040) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 3422904355) (lf 8633941012189639344172) (lf 3422904355) (lf 3422904355)) (node (lf 14698569923) (lf 9150666049822886068324) (lf 14698569923) (lf 14698569923)) (lf 1153054011731837136) (lf 819749693805658123)) (node (node (lf 16174817457) (lf 8265096208204882935862) (lf 16174817457) (lf 16174817457)) (node (lf 15101272265) (lf 138002265882694) (lf 15101272265) (lf 15101272265)) (lf 2105565) (lf 10469457948)))) (node (node (node (node (lf 286731) (lf 9150359765465805717532) (lf 286731) (lf 286731)) (node (lf 1396180759362289702) (lf 1116998268757737530) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224371956933029675162) (lf 972852292208869384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163)) (node (node (lf 1140957193) (lf 131952938975276) (lf 1140957193) (lf 1140957193)) (node (lf 55531042021381) (lf 954873077803089992) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772459235) (lf 909831588668850202) (lf 15772459235) (lf 15772459235)) (lf 3506497)) (node (node (lf 1515657) (lf 136353669906516) (lf 1515657) (lf 1515657)) (node (lf 42336231399437) (lf 8265105231896812109908) (lf 42336231399437) (lf 42336231399437)) (lf 7315742821) (lf 3252619)) (node (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 48934106488855) (lf 138001461198870) (lf 48934106488855) (lf 48934106488855)) (lf 2023603) (lf 119852807700491))) (node (node (node (lf 4630618117) (lf 900805692481929244) (lf 4630618117) (lf 4630618117)) (node (lf 12953526455) (lf 1080980466318344250) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 828747003226963980) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 14161240211) (lf 13422362682) (lf 14161240211) (lf 14161240211)) (node (lf 98530627489893313900199942) (lf 9150548940839411433544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 104464745283622) (lf 130307497435301) (lf 130307497435301)) (lf 3391821)) (node (node (lf 14631002258) (lf 128657893703776) (lf 14631002258) (lf 14631002258)) (node (lf 7449862223) (lf 8412697199984778100822) (lf 7449862223) (lf 7449862223)) (lf 62129856929895) (lf 3359103)) (node (node (lf 90673421238059478307651596) (lf 9150620983040286703660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526426882133) (lf 101166210785318) (lf 66526426882133) (lf 66526426882133)) (lf 974951) (lf 1053952271081603083))) (node (node (node (lf 581639) (lf 7896161312436369653788) (lf 581639) (lf 581639)) (node (lf 4094124061) (lf 7896107289032050409536) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195735) (lf 882806691430170636) (lf 123710025195735) (lf 123710025195735)) (lf 3375389)) (node (node (lf 14295408773) (lf 123158187999296) (lf 14295408773) (lf 14295408773)) (node (lf 48933703852101) (lf 8855491107652069310536) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846502) (lf 118760007991384) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359067)) (node (node (lf 2080595991) (lf 8412535047308448284716) (lf 2080595991) (lf 2080595991)) (node (lf 5839167571) (lf 8634103167064992415834) (lf 5839167571) (lf 5839167571)) (lf 62129856716849) (lf 475147)) (node (node (lf 1400999) (lf 7896107283534492270646) (lf 1400999) (lf 1400999)) (node (lf 136904298930391) (lf 1130517867491098672) (lf 136904298930391) (lf 136904298930391)) (lf 1153058410315055288) (lf 1008926169741606923))) (node (node (node (lf 80999653353768227677749252) (lf 9150593952646429409308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1153027620231119024) (lf 8043744292016778559552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321425) (lf 828753600967917590) (lf 15101321425) (lf 15101321425)) (lf 3522861)) (node (node (lf 117659959222418) (lf 14227767372) (lf 117659959222418) (lf 117659959222418)) (node (lf 118761216090248) (lf 1117012562409111628) (lf 118761216090248) (lf 118761216090248)) (node (lf 13355938164705535475786) (lf 122058542137414) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3342697)) (node (node (lf 15235063971) (lf 7896107278036934131756) (lf 15235063971) (lf 15235063971)) (node (lf 46734814781461) (lf 9150666053121420951658) (lf 46734814781461) (lf 46734814781461)) (lf 1153054011731607728) (lf 954857684640038923)) (node (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1130522267282505802) (lf 1794139) (lf 1794139)) (lf 25636552814) (lf 116558702215196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213379100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669463) (lf 981894675969933370) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 6493920523659648335884) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (node (lf 125907571876035) (lf 1053952271081635912) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 8781650062872800903194) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 972878684649324680) (lf 126458199326806) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 100344827939109294114947140) (lf 9150548947436481200212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584194637) (lf 3449251)) (node (node (lf 58827831877675) (lf 8412697176895033917484) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151126) (lf 138001058578458) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1859795) (lf 105558217064459))) (node (node (node (lf 10000343173) (lf 8265042150715703230492) (lf 10000343173) (lf 10000343173)) (node (lf 16711688377) (lf 1035947767908483130) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 855775198061051916) (lf 14832803997) (lf 14832803997)) (lf 3227925)) (node (node (lf 10182981046450943836164) (lf 14630469690) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 98531217821735768159698950) (lf 8412724213885960978504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062975421309026468) (lf 104465954062378) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211601)) (node (node (lf 10478020865789331144716) (lf 128658162139236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 62128917192781) (lf 8486511197877514797142) (lf 62128917192781) (lf 62128917192781)) (lf 7449960527) (lf 3473791)) (node (node (lf 95119232770189) (lf 864791188308705334) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 1130517866820010022) (lf 53332287332425) (lf 53332287332425)) (lf 16712130791) (lf 123151745384459))) (node (node (node (lf 9740205138888510980100) (lf 8486457122796149047324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953575607) (lf 8486403099391829803072) (lf 12953575607) (lf 12953575607)) (node (lf 15034212566) (lf 909831587729326092) (lf 15034212566) (lf 15034212566)) (lf 3522845)) (node (node (lf 14295474325) (lf 131954281152576) (lf 14295474325) (lf 14295474325)) (node (lf 4899512329) (lf 981901273039798348) (lf 4899512329) (lf 4899512329)) (node (lf 8121098343) (lf 936856486981271620) (lf 8121098343) (lf 8121098343)) (lf 3490139)) (node (node (lf 1843357) (lf 1008900880973905964) (lf 1843357) (lf 1843357)) (node (lf 6107619411) (lf 8855473103149164445786) (lf 6107619411) (lf 6107619411)) (lf 13577312605488510795824) (lf 14362001419)) (node (node (lf 1958055) (lf 8486403093894271664182) (lf 1958055) (lf 1958055)) (node (lf 16711885015) (lf 16845881528) (lf 16711885015) (lf 16711885015)) (lf 2056411) (lf 1026943867054456843))) (node (node (node (lf 94568470126724) (lf 100067101294636) (lf 94568470126724) (lf 94568470126724)) (node (lf 5570617411) (lf 8265123235300205346880) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 909828289865531414) (lf 15101305041) (lf 15101305041)) (lf 3424567)) (node (node (lf 14563860629) (lf 15301640268) (lf 14563860629) (lf 14563860629)) (node (lf 99739700883462732043010058) (lf 1080987063388209228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 1071975471321563224) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506539)) (node (node (lf 1351717) (lf 9150485875051465343020) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400518164) (lf 1130500272620437512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 958547) (lf 1053936877918584843)) (node (node (lf 1466515) (lf 9150548930943806783542) (lf 1466515) (lf 1466515)) (node (lf 12765570287955624935450) (lf 5460866824533992112136) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 17249018049) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 1026906483658801180) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925158) (lf 1117002666804314170) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 7674512144379207122956) (lf 6241869853) (lf 6241869853)) (lf 3260681)) (node (node (lf 1812111379) (lf 119858981978166) (lf 1812111379) (lf 1812111379)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 104465954029606) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (node (lf 5436465227) (lf 8634085149367948017748) (lf 5436465227) (lf 5436465227)) (lf 7315497005) (lf 3219847)) (node (node (lf 15771984035) (lf 8634085127377715462188) (lf 15771984035) (lf 15771984035)) (node (lf 999917878962176150) (lf 909811794976522266) (lf 999917878962176150) (lf 999917878962176150)) (lf 991349) (lf 1008911876090232843))) (node (node (node (lf 11074117765) (lf 9150485866255372320796) (lf 11074117765) (lf 11074117765)) (node (lf 32439015923739) (lf 1053967664244621370) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338139) (lf 765688907164893196) (lf 6510338139) (lf 6510338139)) (lf 3211543)) (node (node (lf 1220755) (lf 15704342586) (lf 1220755) (lf 1220755)) (node (lf 4899528773) (lf 9150593976835685220424) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 104465954111536) (lf 7449927719) (lf 7449927719)) (lf 3391829)) (node (node (lf 10478164998020038557708) (lf 131956831289446) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 101553901350691461298454544) (lf 8855464093750886432854) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16175194347) (lf 85765799510027)) (node (node (lf 1062946280693907620) (lf 7379562420672666271798) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12691792317210438565960) (lf 138001461362730) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 16577781943) (lf 981901273039798283))) (node (node (node (lf 13422895236) (lf 8412679153700431380508) (lf 13422895236) (lf 13422895236)) (node (lf 21475369020) (lf 1008911876090331200) (lf 21475369020) (lf 21475369020)) (node (lf 53332690018385) (lf 1071961174314958860) (lf 53332690018385) (lf 53332690018385)) (lf 3309863)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (node (lf 5973286921) (lf 1053958868151468108) (lf 5973286921) (lf 5973286921)) (node (lf 7584129097) (lf 130854232637510) (lf 7584129097) (lf 7584129097)) (lf 3318163)) (node (node (lf 1335331) (lf 864785691555921964) (lf 1335331) (lf 1335331)) (node (lf 14295916691) (lf 9150666047623862812768) (lf 14295916691) (lf 14295916691)) (lf 141303419363505) (lf 15301640203)) (node (node (lf 1369155862660481040) (lf 1026920777310109750) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 136903762026697) (lf 138002669486160) (lf 136903762026697) (lf 136903762026697)) (lf 2105595) (lf 1080989262411497483))) (node (node (node (lf 94568470126724) (lf 11543347244) (lf 94568470126724) (lf 94568470126724)) (node (lf 14161633475) (lf 8634085138372831739968) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 828755800259641370) (lf 17248821457) (lf 17248821457)) (lf 3440955)) (node (node (lf 12416376969) (lf 16643981388) (lf 12416376969) (lf 12416376969)) (node (lf 128657491845314) (lf 1080989262411497548) (lf 128657491845314) (lf 128657491845314)) (lf 129207851638955) (lf 3342703)) (node (node (lf 11611185285) (lf 1026915279751970860) (lf 11611185285) (lf 11611185285)) (node (lf 990910679573217476) (lf 792710508083281932) (lf 990910679573217476) (lf 990910679573217476)) (lf 974899) (lf 981884780365135883)) (node (node (lf 12013838485) (lf 8486529194683838267446) (lf 12013838485) (lf 12013838485)) (node (lf 122610379350171) (lf 101164197134344) (lf 122610379350171) (lf 122610379350171)) (lf 1157561459784024256) (lf 136349911810076))))) (node (node (node (node (node (lf 286725) (lf 7822194192156302082076) (lf 286725) (lf 286725)) (node (lf 12349374612) (lf 900825483422728250) (lf 12349374612) (lf 12349374612)) (node (lf 122610245001371) (lf 972881982244192264) (lf 122610245001371) (lf 122610245001371)) (lf 3252619)) (node (node (lf 253963) (lf 125355869110316) (lf 253963) (lf 253963)) (node (lf 55530505183301) (lf 9150620994035402981440) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806307) (lf 8191147086930162090010) (lf 6778806307) (lf 6778806307)) (lf 3375425)) (node (node (lf 12416360585) (lf 126458065109076) (lf 12416360585) (lf 12416360585)) (node (lf 128657491845314) (lf 1117021358502264908) (lf 128657491845314) (lf 128657491845314)) (lf 9224444022773874507946) (lf 3391859)) (node (node (lf 1368103) (lf 7896161321232462676012) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 1130496974890811412) (lf 1761367) (lf 1761367)) (lf 2056439) (lf 109955995090955))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 12953526455) (lf 131948912148538) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 855766401967898636) (lf 6241820701) (lf 6241820701)) (lf 3162383)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (node (lf 8412670170696942895236) (lf 8265105225299742343240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 972878685722574886) (lf 6778560549) (lf 6778560549)) (lf 3195211)) (node (node (lf 119857237680274) (lf 136354072559706) (lf 119857237680274) (lf 119857237680274)) (node (lf 7449731147) (lf 9150639019429028773972) (lf 7449731147) (lf 7449731147)) (lf 16175177901) (lf 3473789)) (node (node (lf 24741897609229) (lf 8855464070661142249516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 1130534358689366042) (lf 1777753) (lf 1777753)) (lf 8121147495) (lf 954873077803057163))) (node (node (node (lf 73735) (lf 1035913683047907356) (lf 73735) (lf 73735)) (node (lf 1414162721943142426) (lf 1080992560946430010) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087631) (lf 7453277316283856453644) (lf 6376087631) (lf 6376087631)) (lf 3195163)) (node (node (lf 1286293) (lf 116561118134336) (lf 1286293) (lf 1286293)) (node (lf 5973286983) (lf 8634112164368642523208) (lf 5973286983) (lf 5973286983)) (node (lf 130857387704486) (lf 107764891713604) (lf 130857387704486) (lf 130857387704486)) (lf 3178841)) (node (node (lf 10537312397) (lf 819749694074175532) (lf 10537312397) (lf 10537312397)) (node (lf 16107962577) (lf 8855446081551400173658) (lf 16107962577) (lf 16107962577)) (lf 7584211053) (lf 1008892084880637963)) (node (node (lf 1450151) (lf 9150449851752004452406) (lf 1450151) (lf 1450151)) (node (lf 136903762043093) (lf 138001461411888) (lf 136903762043093) (lf 136903762043093)) (lf 1693419988264583256) (lf 1008923970718318603))) (node (node (node (lf 1155085) (lf 9150566931048665137180) (lf 1155085) (lf 1155085)) (node (lf 12953575601) (lf 8265096213702441074752) (lf 12953575601) (lf 12953575601)) (node (lf 15101321437) (lf 828753600833699860) (lf 15101321437) (lf 15101321437)) (lf 3326251)) (node (node (lf 14429642899) (lf 128656283091016) (lf 14429642899) (lf 14429642899)) (node (lf 118761216090308) (lf 1008926169741606988) (lf 118761216090308) (lf 118761216090308)) (node (lf 61030211084331) (lf 107764890779716) (lf 61030211084331) (lf 61030211084331)) (lf 3514795)) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 14698569875) (lf 8855491124144743727206) (lf 14698569875) (lf 14698569875)) (lf 1153054011731837104) (lf 94561892663307)) (node (node (lf 132504104607917) (lf 8412670160794827784246) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 138002668585030) (lf 16711950553) (lf 16711950553)) (lf 1941725) (lf 105563585773596)))) (node (node (node (node (lf 548875) (lf 7379517370382741323804) (lf 548875) (lf 548875)) (node (lf 1396180759362289686) (lf 109956263641146) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9224371956933029609626) (lf 7969930263337716285448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3449251)) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 97926090784102505085681668) (lf 963880277192048712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 936853186433122330) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 1777801) (lf 119861129461846) (lf 1777801) (lf 1777801)) (node (lf 44535388872717) (lf 8412679184486756958292) (lf 44535388872717) (lf 44535388872717)) (lf 7315742797) (lf 3375481)) (node (node (lf 15503646887) (lf 8043744281021662281772) (lf 15503646887) (lf 15503646887)) (node (lf 52232641470487) (lf 1130494776270176282) (lf 52232641470487) (lf 52232641470487)) (lf 2056419) (lf 125351036928011))) (node (node (node (lf 2483200005) (lf 7822320292945868685340) (lf 2483200005) (lf 2483200005)) (node (lf 136902151184567) (lf 1117009263874179130) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 855768600991186956) (lf 14832853149) (lf 14832853149)) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 622650) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217785703672605851654) (lf 8265123239698251857992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757741859012) (lf 999890383050162214) (lf 129757741859012) (lf 129757741859012)) (lf 3457357)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (node (lf 1712209) (lf 8634058128869695373398) (lf 1712209) (lf 1712209)) (lf 7584211051) (lf 3383707)) (node (node (lf 90673421238057828838834188) (lf 8855491092258906521644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332287348809) (lf 138001058676774) (lf 53332287348809) (lf 53332287348809)) (lf 974935) (lf 116553870311435))) (node (node (node (lf 1122313) (lf 8043735265026314502172) (lf 1122313) (lf 1122313)) (node (lf 4362575917) (lf 8043681241621995257920) (lf 4362575917) (lf 4362575917)) (node (lf 123160269373654) (lf 909828289194442764) (lf 123160269373654) (lf 123160269373654)) (lf 3391773)) (node (node (lf 1745045) (lf 125357211287616) (lf 1745045) (lf 1745045)) (node (lf 44535120437257) (lf 9150639012831959007304) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584145509) (lf 122058542874718) (lf 7584145509) (lf 7584145509)) (lf 3391835)) (node (node (lf 6375596059) (lf 8855256905078282829868) (lf 6375596059) (lf 6375596059)) (node (lf 6107603027) (lf 8855464095949909688410) (lf 6107603027) (lf 6107603027)) (lf 7584194641) (lf 12885426187)) (node (node (lf 1564843) (lf 8043681236124437119030) (lf 1564843) (lf 1564843)) (node (lf 15101272279) (lf 1130525564072607792) (lf 15101272279) (lf 15101272279)) (lf 136905708208312) (lf 1026940568519524363))) (node (node (node (lf 81000833945388945089052676) (lf 8634103132980131954716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1597507) (lf 8265105220901695832128) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 8781442895090918227990) (lf 17248821471) (lf 17248821471)) (lf 3178801)) (node (node (lf 1237141) (lf 14362001484) (lf 1237141) (lf 1237141)) (node (lf 972891882211803272) (lf 1026943867054456908) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13355938164705535475754) (lf 130854635290694) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3359083)) (node (node (lf 12013854883) (lf 8265042159511796252716) (lf 12013854883) (lf 12013854883)) (node (lf 48933972254741) (lf 16845881461) (lf 48933972254741) (lf 48933972254741)) (lf 1153054011597390000) (lf 981879282806915083)) (node (node (lf 3691405331) (lf 8265105215404137693238) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 1130525565817438282) (lf 52232909840411) (lf 52232909840411)) (lf 25636552798) (lf 117658213859356)))) (node (node (node (node (lf 1204357) (lf 963856087936090140) (lf 1204357) (lf 1204357)) (node (lf 105015642841239) (lf 1008916274136809530) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321755) (lf 828743704692031500) (lf 6510321755) (lf 6510321755)) (lf 3178761)) (node (node (lf 5436219409) (lf 12214435894) (lf 5436219409) (lf 5436219409)) (node (lf 125908377182403) (lf 1117002666804346952) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 828753601907441700) (lf 15504007331) (lf 15504007331)) (lf 3260741)) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (node (lf 100344827939109294114947084) (lf 8265123246295321624660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194605) (lf 3506553)) (node (node (lf 10994736873683535806474) (lf 8486484153190006341676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 135804653084887) (lf 138001461231642) (lf 135804653084887) (lf 135804653084887)) (lf 1859763) (lf 954868679756480523))) (node (node (node (lf 11074084997) (lf 8412616103305648078876) (lf 11074084997) (lf 11074084997)) (node (lf 2039993) (lf 1026943867054456890) (lf 2039993) (lf 2039993)) (node (lf 1008927827197329564) (lf 6494019602851450667020) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3277077)) (node (node (lf 1243039678052057092) (lf 15033172026) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1646665) (lf 8486511190180933402696) (lf 1646665) (lf 1646665)) (node (lf 129757741613220) (lf 936849888971980842) (lf 129757741613220) (lf 129757741613220)) (lf 3244369)) (node (node (lf 10478164998020038606868) (lf 131956697071716) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 62128917192777) (lf 8855446079352376918102) (lf 62128917192777) (lf 62128917192777)) (lf 7449927759) (lf 3506559)) (node (node (lf 130303739125901) (lf 900819985864540214) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 1130522264866586662) (lf 66526963769429) (lf 66526963769429)) (lf 16712130775) (lf 125351037075467))) (node (node (node (lf 1188989884648439812) (lf 8855392004271011168284) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12886466742) (lf 9150485886046581620800) (lf 12886466742) (lf 12886466742)) (node (lf 14967062742) (lf 936853185493598220) (lf 14967062742) (lf 14967062742)) (lf 3162407)) (node (node (lf 14295408773) (lf 136352327729216) (lf 14295408773) (lf 14295408773)) (node (lf 5973352521) (lf 1008922871206674508) (lf 5973352521) (lf 5973352521)) (node (lf 7584145481) (lf 972885284000301124) (lf 7584145481) (lf 7584145481)) (lf 3539291)) (node (node (lf 15101075613) (lf 1026915279751823404) (lf 15101075613) (lf 15101075613)) (node (lf 14430150867) (lf 8855491117547673960538) (lf 14430150867) (lf 14430150867)) (lf 132507192107217) (lf 14630469643)) (node (node (lf 1958079) (lf 8633977046484216512566) (lf 1958079) (lf 1958079)) (node (lf 123709622493385) (lf 138004682702958) (lf 123709622493385) (lf 123709622493385)) (lf 892989) (lf 1053965465221333003))) (node (node (node (lf 10470137988) (lf 11543199788) (lf 10470137988) (lf 10470137988)) (node (lf 13624713411) (lf 8412697187890150195264) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441489) (lf 936849887629803542) (lf 141302345441489) (lf 141302345441489)) (lf 3522871)) (node (node (lf 1237129) (lf 15435874380) (lf 1237129) (lf 1237129)) (node (lf 99740291179273090748661770) (lf 1117015860944044108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900334283) (lf 1071967769371164742) (lf 130307900334283) (lf 130307900334283)) (lf 3539307)) (node (node (lf 11611185315) (lf 954857684640301100) (lf 11611185315) (lf 11611185315)) (node (lf 121510599237829) (lf 138001058430984) (lf 121510599237829) (lf 121510599237829)) (lf 958515) (lf 100059450884107)) (node (node (lf 12282388643) (lf 8412697182392592056374) (lf 12282388643) (lf 12282388643)) (node (lf 12765561280206010400794) (lf 828753600028393480) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 17248952545) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 1116978477548388380) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925142) (lf 119852807847994) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 7969660049559096819724) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182341) (lf 8412670170690432434248) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693667) (lf 882806693175001126) (lf 7315693667) (lf 7315693667)) (lf 3227975)) (node (node (lf 85232590831888008332066826) (lf 125358956118106) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5436465223) (lf 8855446078252865290324) (lf 5436465223) (lf 5436465223)) (lf 16175177963) (lf 3375485)) (node (node (lf 128654404575394) (lf 8855446056262632734764) (lf 128654404575394) (lf 128654404575394)) (node (lf 9076798002144061571222) (lf 1130514567479771162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 958565) (lf 1026926274868150283))) (node (node (node (lf 13221601413) (lf 954848888547278876) (lf 13221601413) (lf 13221601413)) (node (lf 1414163272303001642) (lf 1080989262411497530) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338135) (lf 7453250294686092181516) (lf 6510338135) (lf 6510338135)) (lf 3227927)) (node (node (lf 14295408787) (lf 16107044922) (lf 14295408787) (lf 14295408787)) (node (lf 40136939708425) (lf 8486529204579442917448) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 936849889374634032) (lf 6912794663) (lf 6912794663)) (lf 3424597)) (node (node (lf 10537361557) (lf 136354877866086) (lf 10537361557) (lf 10537361557)) (node (lf 132506252353737) (lf 9150611998930776129622) (lf 132506252353737) (lf 132506252353737)) (lf 16175194343) (lf 864776894657298443)) (node (node (lf 1062946280693907596) (lf 864791189114060854) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691900403601495457864) (lf 1130514568553513002) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 16577650871) (lf 1026937269984591883))) (node (node (node (lf 106507) (lf 9150548916650155622428) (lf 106507) (lf 106507)) (node (lf 21475369008) (lf 1035933474257207360) (lf 21475369008) (lf 21475369008)) (node (lf 12986944728738600517712) (lf 909804095509413900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 119860189937736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 119311039013061) (lf 1080980466318344268) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121000009) (lf 936859785516154954) (lf 8121000009) (lf 8121000009)) (lf 3342687)) (node (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 14698602707) (lf 8855473108646722584676) (lf 14698602707) (lf 14698602707)) (lf 132507191877809) (lf 15435874315)) (node (node (lf 1369155863667154960) (lf 1035927976699068470) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14564368585) (lf 118760007442520) (lf 14564368585) (lf 14564368585)) (lf 2056429) (lf 1080992560946429963))) (node (node (node (lf 139275) (lf 116559775957036) (lf 139275) (lf 139275)) (node (lf 15235375299) (lf 9150593972437638709312) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191888) (lf 855777398023864346) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473723)) (node (node (lf 14563860617) (lf 117661971955796) (lf 14563860617) (lf 14563860617)) (node (lf 14631395522) (lf 1117018059967332428) (lf 14631395522) (lf 14631395522)) (lf 9224444023324234498250) (lf 3375473)) (node (node (lf 15369347237) (lf 1035922479140929580) (lf 15369347237) (lf 15369347237)) (node (lf 990910679573217428) (lf 1130500272888872972) (lf 990910679573217428) (lf 990910679573217428)) (lf 811091) (lf 1008906378532012043)) (node (node (lf 12349489316) (lf 8855464076158700388406) (lf 12349489316) (lf 12349489316)) (node (lf 121510733439179) (lf 936849886690279432) (lf 121510733439179) (lf 121510733439179)) (lf 3162371) (lf 774704901707366428))))))
set_option maxRecDepth 524288 in
private def p24741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36025f7c2c503962f8c19585870b1e13342ea832708a6116422b838700c2011c13982ad0d361a7c38d870d0d6618ac19e8bef17e304740454bef8a8a14c45224bed8a9a13345f5c93d0a6625025dbc62b0e1a1a7c313871b0d660b1402385d504e637a415684c1070e2eac228854d176d2f3e2608449175529165218a44979b17546938bcc97830b3c19c4bb985920b145f6846917d52ede22c833c8de31bc439187310bd5291e5db846917690c9e6d78326889317742ef85d3065e15342b58533148d0c9e5f8832701262f3c0e48be0864f37945f88bf317de0c9c5f081cf178213ac22481d3177111266f28bf117e6073c5e08061022e174c0e48bcf0312112445e4bf19b5e2fc26bec49d030901c6012807097e30fbc6f28d7d029e01845f88ded177e2f6c0e981c91bce37ba6f6c3ef1bd9379e0498de69bdf2ecc0c48bca9bdb073c5ed4de9863a011c1398de89bd7011c6f4c2c5055d2dfe049808d16fd379e0e48bca9bcb37940eb8be09bcb17542e9830307de075c5ed4de386062f6a004c00900a537860e68bbc8cc309943308ba685f313ac17c4be397ae2f8a6d4c61b0d6d2f966d78be497d336a45f4832317e13696313808a9aff36945c881630c5b18b40c547078e461c1c2c240599afe01626bec32d1af9192631f86488d4b1a143524d2f81160cf469786269bbf18cc0594ddd808e023403680531bb7186c3114dd9882e0d5421d83f29baf092412d4dd582a235d41208dd38e6219ee391867a8ccb1be43324dd18d721a143124dcf837201d26e6c1c917253686389868a8c171b743054d898bb61c4439187209a9335242304d79846607fa5cac7310d9f1c8c3674b8b8c7e198a132c5d3117a099446982491716229433ccb9f0cf21cbc6bc4b8b8ba622f413288d304922e2c06c85930b0e36245ca821e9b13174c45e826511a609245c580d90b26161c0e98221172b097434487230cf63682132cd89172e09945ca4d898baa054c09447138e2a1c4a5c5cb8b03be2e365cb8d8917192e2e5c58d891729372e36286e70e6d1af639186bc9b93031c1004da18ba622f45cf82291149185612d86150cf1364e2d7843f0bdd361e2e9819f003a19da5d2c5d5004a009c5c18b89014605140954b9f83da0902396c72f0e5a35d2319c6330e3a1862337c58f0b0e075c5eb81d3098a3682330cb9109d62e7a224c11d08922e9232fc0a30ced181e0cb808b1b261982300c71b0cbd077e1148d868313012c045862b0c0e196431386010cde36c40c4820904ae096429881de9b8f1c3432c461b8e1a186a6e1c04b1b85371639786789b87009c0284d81976613045f24d1f8e3a18820eecd8103b91c162c285db1a3e1c126e0cdbd0bdd36fe2ce8d751b7b176c68f872c80eb00f403a4dbb809636c2521c5d30a5e290a6dcc033006a052a6d4c32706562f92306c6570cba180430686170d4636a26dbc62b011536a66d480549b6b022c157862b1b671c3434f4db182c6062a6d7c5d50ba60c0a6d6c941032a22fa31fc70d0c7d36ae31f870d0c5536a600482ae9b4f13ac4914da580c2018c5c84da38e3618ea6bfc08b1afe185a6d0c5d3111614cc4444d9f83a608826cec1410cb5366e08182009b331c743234d978bbe073c0df4d958e361a6a6c9c71d0c51196e2ea81288c83190437c865a9b231c743194bd79b2208cc5eb4d9184ae08a45eb4d8f8c1a19726c6c7311b171c8c378462d8cba022c306862c9b1317546c14d8784ca095a6c2c6230c0e18d4059418982c606226c1c0a702593606045866f1aff1c6c3134d7d86522fa2380c22b0b95184630887009a5300e469446778baa04b2309c6130ced35ee1e385cc9af31a1c12e4d7781d208826bac5a50bdd353e6a786789ab707c410044638bb6118c6ad87209ae716e411585cc9ae317c42e44d6f81d20e826b6cd3b0045185630a86869ad705a401e81849ad316c42f74d6786ae355a6b2c25d041e358e34386718e5e19c26b0c2370401357e22f8d5d8d7a356e39186e09ab30d5c1e48d57886a03241bf4d558466033c10045c78b3a171a6a9c5b707aa17d411a85cc8e131c242c246bf8e2a1afa6a8c6d50dce1a02366c72f0d99353e397870e8c1f183c33a820e9a9b0f642f985c88dff1cb439786fe9a97117c6a4c7130e2a1b8a6a3c4af0bce0df26a2c5b10419303e2d083ab069a0dc2606c017003e0a8a605cc0b181e0b0c6064d438be61742605c2d7058e302a000c009000a000418f82c1071a0ab40708d418d4234fe37c86409a7b176c37587150e4934ee0b5816d0b3534e62b281cb0add34de2c48595073d34d62fa85d09a670f8c2e84d318d3634be38d86b29a5b05dc01143a38746162c1ce447d88fa11d42f44d2b84ee0bfa694c2e100b9349e23684529a4b176c12d87210e461a22691c18302f6008a690c41b05e6143c1f885db0d9a347e397871e8dd31c8c3744d1d8bb619ac38187269a37106c17983f69a33105c1f94d178bda34563878d138e5e1cb2688c5f30462343e1f385cc963f16542c584c903aa130a589cb13163e0eb459b4b1387620edc5894d0d8b3a16ac2e34d0b86b60d740114d099a1214444a04d0982fe2232683c1ed1a0b092411f4d038a2a108418a4d019a020ec41d98a509a0329341dd8a6e99ff29cc53f83af14ad06ae0ed8517035533f6199833715ed) (q (ReplayFast.packedGroup 6 0x180a330c71d0d29176e39585da8cbf1ca42ed465d8e42176a32cc71f0bb5195e39385da8c131c942ed45858e16161200ac6090029181630280148c07180c00a45ff8bfe0052325c5b71af514062e98500881b175420645058ba61412207c5d5081d10462ea84108817175420545038ba6140a283c5d30a0d13fe2e984fe882717542094005800a2dd2323c00516e519160028b708c77126401146378bfa17a2315c7030cd5189e0498dc28c4316dc2e4447b88da113a239c47308f617a2305c523037d14d6332864a8893179413643258392053a183c71b0c89053e0a78bd484eb0054305865c829f00140a7423b800a2dda0c4c167030905761618db4829f04345bc411d806e017202acb79000b053c0e98daf029e073c08e815d029e0014132818917ae18ac6ce8d970cde015427581a3170901562ea812d0132196c097865f00aa02045c38275004e377a045c6f90c6d01560a7808b03a60152045c23b029d015604585d50ba6015417ec12d003e0c1a02ac08b02ba053c0028047171e2e6c02a8bd7065613040e78d7e8117053c0e9814f011608ee11d81c905f908ee049814f000a3732045c08b029e001413281890a6a2f5a0c4c1d7029d022e0a781cf0116018c0328bbe81170014132815d029e04740e781d70c562f5c023808b0c4e1c6c30b827509d606245d9411d829e073c0eb811c82bb07240a7c0050baa174c5cb812d003e053c002826502ba2ec40e68bbd09d607545f1415d80ca00145c68b970baa04b40518b890cb604bc0ae82fd174a370c30c871d0c4208ec0a88be1089236745c1830b00dd08ee0ae8005171a2e5c2ea812d01462e2417e8dc30c2e1c6c31d862700ca0264023808b01c20c941c3845717c10156002804703a22fc400f82770cee2e645c98b9b171e2e4401482bf0126015430b871b0cae08ea315cbcb177613ac5e84629867e15ba17ecd9d16fd09d62ea812d01462e1c6e18ba883bf0bcc46f415d800a09942ea85d303962e5c5f1812d003e0bf4275814f860e2f6a08ec0050cc101666ca8616800b0474002809300b2265c0eb8647179101660a7811d00b217542e98be31b5e369c5ed414f800a024c17e8bc680b3001404981cb178d001602c81d717b200142ea85d30646378a02cca47000b00140a781d317ae04742ea858f0b0e174c491853300b1053e0eb800597b205740ef8005029e0184023808b0c521c74353811d0baa174c5f182f91bc505766f0815c83bf07540aecbd9000a053c030804704ea022c315870d0cb205745d88be3098236c20aec58704ea163c2668005029e077c08e8061008e17542e98bb1177a2f8c2608b530c5a0574297819f0342077213ac005029e09d45ec414f8892053a13ac27500c2011c0458bb10c561c3432c8047047712fc6d841df932e08ec0ef8bc28c8f074c5d58bd10baa163c2c384c100b313344904005946a00144cb864700b2074c5228bd68c8f075c02ccbd9000b0cbc4cb811d0baa163c2c385dd0bbe174c02c856b000a074c5eb84cd0c8e2d545d584c10a5e2d4a002c32f132e17742ef80590ad60b1408e80470baa2f1c002814f17c6115c229854d0c8e0e1c22c8bee800b016434d81cd023a265c19785dd0bbe15ac0028bc68d370cbc4cb85dd0bbe01642b5811d0b1e161c2668be3178e191e2a68b5480b3075c0ea85d500b2053c22b8453070e116434d4059858a0184023805884eb07445de423b932e2f1a002c2c500c2011c2ea85d30116189c314862b0e361c7438686170d66191c34f8bbd000a08f411d8be316de15345ab833d067613a42738533084237ac15985af04ea1c12002c11d00c2011c090800500a92d562ea85d316ae14cc5aa4997838e265a51ac31f063a2f9217cc27305f1053e0a78be0932f072408e81cb17b22f8c5d885d50b1e161c2e984c1099a2d4c51a852f038a2d545de81e3032a265a523c5d50ba60c0c5f44a438d3a0c9e38e86a685fb07145de4009808e002208ec327023a024c04a844903922f3208ec2fd023a17541938d2717cd0bf617e81d314850bf608e82fd17c6290c0e48a45865e17742ef856b0b1e161c2e98bed1791290e08e8bd88c5f022c6d580e085fb04740eb8bd8823b0c9c17e811d03a6112208ec2fd17720c9c03080470baa18bc5f1832b148e1a7c386862b0116047469385870b1e13342ee85df176a15ac2608a4488931754224462f85fa18ba004c009055918be19385d503ae11266938bdc85fb2ee42ea832708a6116422b838700c2011c18f82c505fa07545f181d3178e153419e86b70d721c34342869f0c5e0acc045811d08910bf6162831f17721754193845308b2115c1c38061008e1a6c5f18a43023a022c5db82fc9487161c2c784cd179e290a34dc2c5063e011c0eb81d1177a2ec40b1869b055a09bc1398bf117b51a6e2e9869b0d461c6c36e86b30cba0cf40c585450972150a5dcc1c717712fbe25c8bf297730c9c5f785d51a4e07245ee4a478656175422b838708a6011c523826f04e62fc46c08bb905652fc62ea85d3060d291e19585d508ae0e1c2298047055a0ad416484c1148d2fbe0e58be317de13040e48bb097df011c19385d508ae0e1c229845903962f8c1628bef05fa0cac2c3858f099a01845f88a438656290c5f9c2b31a620cf217ec32b0baa174c315870d0d3e0ab4159826f05fa) (ReplayFast.packedGroup 6 0x15b613f859a8ad315a42f1856c9d0309fc1804e7f8d921b4a73ec117048139ee2df859a9cf30d6c1524e778452356a73ac35908da11e42068b731b391bc637884ec86db15fc1b684a89be7107c6f94e6f84a639ba739c48b095d36ae25884af008a36aa738c48d03321402737c51d00d639b632b86af063539ae0fa80c504090fc620b843d07e139a6296848909d9399e14a829d004539961ed8d9c9cc700fc03e4e6197ee327c15f8ca089d7326465184eb1955397e2da85f58bea172a72ec5f507c2173272dc59d0776108c7214e4d883e16847264e598962165c0ff4e578b6a172a72ac5990401394e1e68e2a8b0b161436183709ca310947214e4f8a4a17a2726c1ed1c3d392e29585ec9c6738cc2ed4e4987ae0df2723c5bb0741391621883c319fd390e5cc860897ab107c2ce83b70cbe18243618bd49c8319d471fc0d9041d38f62888195048a13bc71dc6c90cfd2e161918b849c7306545e5cbcb09dd38de6de85ec9c3f092c70f46118cae18442aa4e358b2e0812718c5ab1c61183e30787329c671a0c5cf4e31841e171c30987189c5f058c2ff4e2d8d861c5c6864ddb86be1042038c02500a6376c0384d65849216ac0f68d649c5716dc2e64e29841e07ac1004e278dba1cca5edcbdb0c1136966d283709c4b00fc03c4e23920a23b414388da9c431444299865d0e62385a70fc511032a19646e2823e82e305c40b9859a9c3b11ac22a4e1b813e18ba70cc0cb040d385e2d685ec9593137c26d8ac89587135426c84d115851cb6396870e9c2b093c12e4e13890a12a2708c59d1c1f34341278d88972b093c0ed8d2484272e541f9420b841615f410946858d0a199a706cddb00d9382e36a865e8e3b00c438e463385a60dbc029863301693826055812c8c5f01243174e07808a008a702c4951c0716f42cd42af865612ec1574e01814e03b26ffc3c307960a8a6fecd0d1a2a17ba6fdc5d91be537e61f38d429be70d346f94df788c237d636a87369be70ea46c983731be31afc3994def846e37226f6c5f5046a17426f5c4310bd137a621885fa9bcf16e42f885ca9bcb0d7c2064de3814604926f0c52f0bd937762c68d609b1f14646c74dd986fa16542574dd586b20df26e6c3d91b39370e12482429b6b147c2f44db18be217a26d7c5250add0aae5f4831885430a8400d82aa9b5709dc1514da78b2e12d26d2c6c30cbd36862f985e89b3b10b41ac837e976714345d94d8f85160c626c2c44507f113c628584f09b0305fc1024d7f8466081a6bdc17f0961351e2df821e9a7b0d5c1c04d3185320e12693c6570d9213ca681c595096212bc0228279054533fe1ab837e97e707c41014bf188721032278c52f09e12fbe2fb85e897db123427f4be98d721aaa5f3c6bd087e2f96370845e97c70a646a34be1887a0fd25eec6c30e2e171a5edc6bf06e52f5e2d285c68dc71b8437186bd17ab1c4c1b9857b0b8d2f4619a8bcf8a2a0c5a5e6c491091e008a5d5c42317552f2e35c865897930d642054b8d88322e325e3cda104b92f0e0ba8bc181aa08125dfc1db03592ef6315867e977710542f44bb983ce15ba5dbc6cb07ed2ed624684b09763019402f8bb0976701940318b9697630cd418b4bab80c2017c5d4c25102712e966ec86d18da22e6638985c6972f121427945fb8bf617a25c9c1ed048d2e361a783f6801b012c3518db31b1e36dc006818a971300fc03b4b879a3e1a725c2c27305962dfa5c1c49309fd2dfe157805900a52de6053812496ef34d46a1815a96eb0d7c215844d08152dce051813f02492dc60c281f304011cae290872a96df049409480ad081518ee24d863a96af10d42f4471580761c522b1c1490bd211f42b18346837706ec03c4b5583e207fa5a9c025059e0c3c0298a479bb601ba522c48d095d28d601980768ac3158c2b085e8932f00ec03b472f84e20ab210cc0450545085e10c82170b351cae24685048e530c1c08f4727813a02ca392c30f00dd1c8e0708d3f00291c866e286588e3f0084152471d86de02d2324c0e10c92047a11ec23d0e091c6e30d80528e2b051c03b470d8d1e176a385c5130cb91c2669e84a88e0700cc03c46fd8c6202ca37dcd8500d91be62ed86f38d1e097213dc27b04f2166a377c5f10ba1088e32f86d508bd086e10d858d044518b6025862c8ddb05346ea460d809a1832375c09517810be603282f88dcf017c6ee46e59a0233fa038c05f00e10146023805080af011c02b4053808e014a254c59f0951065e0318196823f018408f412180c20482158c04d05610abe02682ae80db017c03642f780ca0bda156c04d05590ad602682b485670134159418b8096062a070c04901c1038e02480e281bf012406f42f580ca0bd2037c05f00dd1b7e19a8d0286eb16841ba43738b420dca1b8c5a106e106ae12781aa8dbb1c5438446758e2a19d236dc7150dd51976391865c8d5b1c8c35646698e4619a2327c7230c9d181638686048c6b1c3431a46918e3636922ffc71b0bfd1a3e348868e8d071a44341466d8d2219b232ac6910ca91b5637386e48d971b9c36a46c58dce1b12361c6e70d851ac637386b08ca71b9c32946c98e061bca357c7030d5d1ae639786ee8d0b1a1437e46a78d0a1bb234fc6850dbd1a6e34286ca8d331a1435c46958d0a1a6233bc6dd0df519ae37c86da8ccb1be436446038e3a))) (q (ReplayFast.packedGroup 6 0x1b3468d4f8d84ee0c024c0c9810a1e144428589829f173e2c287851113093e2e4d8851d160d3cbe21f83b11e5e3aa27c4c43501920f7c1c24f87887e29b2748ce910bd92c1629784ed0af217b213fc27f095d26be1988e6893032604582851d135d260628a851713013e1629585669f07108c09b480b90de146c4054f2d887a3cb27c0c1c70acd3dfe2de84970b353df6222843d16713dee26f88c29ef335645544d499a92171a599c3b316650a96216835906fa367413b804305493dde2928e729eeb16ec2cd4f738a1a14444044f719ee2212c210886c9ee310a42118af69edf0f7c1bf445b9e0e116c7b5c25d1d1e35a270bce170842108c4224f5388521fca70bcaef085221a26c6c5331ea6363470b48519ed6105c20e88509ed72c5c211884e9e4f3c9c1cd47058a361972351c4271ed519de33b86a2894312843824f6d8a320a2c6d24f6b8832107c4304f698a6616b42f54f67869e36927b2c419084a107c57345d187d2174236dc425049e1b6a7b1c1c7098d1b16212865687271b5436286c30b5e0e4a7b0c3b710690e4e1a6843f07253d7e2de82208c430f543104d5d887e35726d2c5a11b493d76197852b0ad53d6e1978e7583b215a2709c52b1e451b6e145850f0b42197c3048e750d621b6c18c81a71c2515b613e856c9eb3195c3648f529eaf131c0e385689eab0eb41db8b329e9b14347a64f53891214cc2764f519c9615927a7c33f0ac92bee36d8e12934b269428d8519130126964d2851d15f53d36288850f12f93d2e68e81ae9e9301ac32f86b1063120fe7a38f49107e10844284f49884610a456b4f47884a107c21388429e8b00f403b4f4390b210a45704f4183b206f279fc01b00ed0db61b683709e7b16ec2614f3b85ce00e417646f38de61ce279cc5af1b813cde631855318913cd626c89329e67046c41b4f318b5e11146e04f2f9bea117a796c43f16592e662d28b989e5735441224e6f8b5239ba794c53316953c9e2ca84c29e4b0d840114b978a1a2e5a791c5b10bd93bd62dd839a9cff35445c64d279a4e15cc2ba84f31cfe0fda693c6591a4e1b3477a4f2184fe09dc257417382e605a425846d18b4a0edc36883f09e3f0d8c0114ab9876e0ee455c4f1d876e0ee455d4f1b8b2a16241cd4f19875a390a78bc6d508c93c4e2458f129e2b16dc1e8839a9e2716d42614b0b887a10fc5854a9987620eec54c43f1869e0fc21c9c37107260ae422f4f1186c6166a787c0e707493c366898d929e17344c6b44f098a1a29ea1bac3b706e91cb639685c689eb122429984f49abb364c6fa8d5c9e0f2f1c6864f05830212d2781c5311c2d3c061da83b715893bfe0e885689dfb167c73a4ef1876a0edc1d48aac9dd7374c2f64e758a1a12146934e718b4a390a737c3b11c8539a62148e6e9bfb16c46fe4e5d80623baa004c095001138f61258e3c9c27143470946038096180a724c4311ce92b262688ac88e4b02443924d8586aa36125f0c41717c12ec628a8bb08c5317dc3144b5381222d4a17cc32305f11b9e01286e69a6710c47244bb58a4639c211cc2391cb92e9e2858e68973714945da4b918be634ca5c7c0611736018c5c881cd171e07445d3858f0b0e3bc25f6c52117d9394e2f98e529df7031c73b41b789f206dc77cc07900360c0277bc4c1000d3bd62bf83f69de700841804ef1898213343af4775866a117a3b9cef10ee614843ba4ef18a52148c3ed47ab87ae11fa3d3c3e307b21eac14587a69ddf0f141be4eed87a60e8a775c36f016d09ae135815a9dd3059c0c84ee7891a148425842b18b3208820c5c2710561001e003818a904b092412688249dcb10647724a3b89b6135451d4e138516384a5b1cee716c614542898afa96c73b9c5b1851916093b9e285850f0a1a2bf2772c427084a2102771c43106fd3b7626e8edc96c3137426b84e116c13b862de848b098533e647584d511c9302e60582cb19f13b7e4718edd89c224e276dc28b05122362561c4cf09ba136c5654405958a2b0c55f4051804a0142056c0ad08093b660b481849daf0d642064ed58b3609ec769c497004538362fc856a80a3023470680509da302b4204812c9d9f17c411b85ca9d9b10cc765c5f71d6534be04b85531a5d3b260a080769d8f038431e8d91016d3b1620c834f06e13b0e2f58d150b8d382e70584649d8314ec2634ebf880e049a75ec6bd06e111de1b4859a88e311dc23885e89d7705441c880e09d7334ac6ce82a29d6f076c12782608c07018c0b1860299a706546834bfd9d6e2ff41698cd29d6f0b2415d8bfa9d6b16a42e34eb38a4e17a267cc2db05ba33e2758c6bd06e93abe24584b0899716542c483a0898f132c2c484c69d5b0afc66a4eab85b62ff2754c5a50bd53a9e1c384549d4b101c2294ea387920a8a17ac27305e9386e0a68e1a9d4310b42f44e9f8a3e0c0274ece9717f9357620f846096ff35741ba40078026001c5bf4e9b8a4a12ba74cc4171b813a5e16282cf19a52e1e5c3806e845f16e411785f49d2b14a42f44cb3869a0dc2657ccfb195e12ec6594cfb897e12f467d4e938bea16340828d609d23096c747c68f0e713a3621785e89d1714a40bf8e899b4e07fa743c529096d183624584c88013187435082c5001113ee27d84fd0985062e306818a9d0b09c415d82ac9d07057c0c5471b8e361ada202c4050259) (q (ReplayFast.packedGroup 6 0x26b42d0841f049216b429985ed0e623e2c32e4af795ee2c842108ae095ef107c2128af684bf147419884211c15052e7fc905b04be414482f9065170a07d40fe8ec302952e160638ff920b632c412f905120be054c832814b040204347618c0d1df6169412b8d170a562e12761cf0f08723b0c29583430ad1417e2929047a08e12c2787c12d1a460d948004e7b818e4012658c1111b91302e2ea81f91cf5158620f846484bf416c0a98ff90a4a417c0e49065029e17a42b0825f0aba3d5a12fc1cb1816340c5eb85a50e1e1c64689868f04be007c0969001087217ba605c0c70295097e83481831a460a8c81e84af08a605ec0e3811d0306076478783eb1816097c6588a50a0d312c425b8597181e0a8a832c52520c9419e060812302954196180848f1b553fee0918ffa9cf70d7c73d505fa0b6417a831c1c503961402830c1c50a01417e24685d30a4a17a42ae905d9b562fb282dc4330bca149482cc3431a71415e7c983b70772238282ac525096119be0e7866f0346191a392c02d0e49414e0b4819ea0a314942468dab205d3aae13b802294573aac50b83b914553aae1db8eaaa09f026c070504d8b263eba810c1d70acd26664c28999131a40848264315921a0c544a1427d84fa0bfa6a5c9a1049e352a59ccb39077640ea7dbcfb72081352e3608af7157a2c845a4851d1a953ede8168fb6a09b357c4ba4a038bde35a4501504b867a02cc6c886b499e3165c6e44c0781d235dc0e98d46970b330c67a8ceb180e33a425d802901262e1467850158e62197428889429ff3405401e8ff900f141261d383a31531405680a8525096a411e2cb8fb89e1f16242ca8f0f00454116124825ca08709245cf504183e239ea81fc24b173d3fe67fc859702fe3ee281ec42f20793fe629290151ff140f61b381230602104218ac92711d60c5447e503b939627441db89daa0730d0c2b7503791d624c419888fc9e9b348c8138f4ca06b16f40fc859aa06705fc75750318a7e15a27a6c0c1040133ee8188a6a99633d3452a8cfb196140c64e38a7f141a3934544502f8a7a2fb2755c3bb14210b0e1618eaaa05b16fc7885015a02a3892815c0c1004540a64b783b712d5409e0f981f5004539c62ce8e7083f307dc0fc502592ea26841da898ca0470d7c8005021934210f44cc41f983f2008a80ac17f2029407e0eb814ea03b169468b4ec38b4a3b0a598c42106621192586c43f16612c2e5858b0ca03709242f78dd30485405601f901520330a5c06490179cd608140f98022a02b00fc29290138546404624784b0862b143c18a500f81aa081a806c5bf06c607e42cd500b82fe2e6a804c89d087a227a803c4351a16008c061837e97df10cc5f74a798d8229e453f5005825a052a6bbc5bf1aed3ffe06382069de30924775824293f727ec4f64b17962e295c53583b514fd2c5e77883b9076e2942501c5ad140529e653c8ffe961b2c342228b16a00705242f44a7994f210f453f4da1886636827efc5a51fbd33e667c88e8a00310bc2054d7b891a148c6bd4fff94c629e45358d5f14ad3ff61998bce9ff70d9c2064e518b3a0eb47284ff982fe12d27fbc4330bf53fd615482ea9fe7093c6e04b1196220ee41d68aaa96232a8c1d98b109fe3292c1d98a649fdf344c7914fed8b7613120d4c1a900a13fae2698b6a9fd3134426f84c911c93f9e26f84db11d13d462d287311ea13f9615482e69fc716f42624b199632106c56f4fd585163f52762cec50cb13f8629781db1d213f7e2d785b113e93f7674785ec9fb716d47ecc5f307c61722109c5af088a0d5410985ea9faf36f47814fd585122a5a7e9c43506fd3f467d78a7a9f9f0ec45874e6f8b3a39ba68dc41b1a353f362dd859b1da712547694dcb9efe008a1cacdcb07290fce2c183f28e5b16943964b999b262e643994ba587622e927e5c3c519fd1bf62ff86fc9f9319a43444fc786c212547ba4fc589a224aa57dc59f15f53efe1158fbe9f8716bc1aa8445042617ba7e0c41b1e6135c61f48d709bef37dc2f747018be216e43804fbf81aa0802386c24f0e1a38527dec3d10b9d12a614184a89f0f03241f0837e9e9b10f47c34afb95f618224d2cf4d13493eee05883a706e53ee606382049a2f345c2e34ba58b522e927dbc3611a453ed67d78a7c9f67344c725461183b6093c3084fb183b6232a7d7c2331b913eb61b0859a9f57364434e4fa98456356a762c6cd07e5303e068818304092f9e1da8be7181d263e536824f131d357e1428331076a357c7624fa787d237b27d2c2310b9d3e8e14e84b29f430a146074f9f8a563cf27cec48b1e793e6e24584b29e3316a478c4f998a4a3aba7cac525096d1b067b28f94862b0d3c17983b5050a0cc41b883150d5e1b026a5c2851ecd2b766a585c693172b7428e850f13152b7656e851112ed3e5e03c814a9f2b3e54210841715a93e5656b841b162d380e2458e0295e72a342108a9c933b0bcc368497b933a143c288897a933b2bcc28e899c9f27241c26c88da93d316ac2d389e893f727ec1da89da9f2303bc1ce4ef194ce0eec5254b3993ca0ee44e84aa7869a369254ccaa71de22a647c84375883e0dd2553cf93154e2ce27c9cb0d16420ecc54e4aa7875a0ee45534b39957a0eac59c4f91962a0ebc5524f8f891214b42774e438b3a390a4e0c5c70b5616a44e04d1b8cb2) (ReplayFast.packedGroup 6 0x43960868c1692bf257c4b083b712cd351e0fc8d46a1c709c415750e1808a0aa2038c08d00e1437e1db89289ba30edc470471b812a0b6438d833c8677374419d50b984a242e286ec0110559436e23a834287fb0ff409450d98a3e418c29e8566a1af09441248814a1ab375c45650d38a3225a2868c24f04a2200a867c03900b943366d582a087f70fec69550cb82f63b9a864c42708522b6a68dc50f1a35431e1ab8f74a18b16746924bf384522fca728c5a91ca10dce1a683ad06e5430e6868d4f1a0d37ae2fb8dea9b7b0a646de4d3188620f5c69850c186ae41a27dec2371f7942fe21585e8a17b35441fb4cbb832a32ea353c58d0b2e130a271c02509c61cd4353861e972b145c5ca50bb8846093469250b98846382a85bc42b082132ee2998cba82bb0134048815ca16b0d7c209457f8b1a07fa254c34b0afe12a477750b38a4e36c2858c50f08521972857c1c1038a070a411ca670846208a436c859083e21b2856c423083e214a782c529053e3c12855c077038142a62858e429fbb3f7482250a784a6108c32e50a588fe179c2b250a38796113423f50a182b20faa227c407089d19de33b82b280b30164808509f80b2015a349cd950d252e1e048901106162e1a167c095059d3c0655a8f01153d427628c8e6ca13714fc2b34ffb80623fea84cc5b1049a38da84bc4930a013e060ea8f809e830924683825b03263d0284ac2491a4905be0b781fe8e3f006438f50338a5240ca849c529096138a671480229adf0d5c2df8d6e9d4317547504ea9887a3aa21cac5af072a17ba848c04306f93bde0f6823e9333124c4cc4eef886a0e0a6dec3571ddd2e0e29d8b82960b0cac77b4735811a014a2b8c50b0ae21b242768b050ae636f22b8c7350cae15c42f646158c2a341a847c5a1084e1972846d08b12722514267893ea117422c49b84d51265422e26884db12794226012806ca10f027c0705085813e047a0cec541033a1402093c3ed024d420e25f8006a1030e341de507f8a4e25d40358a96a0fb018c0308c2a8d2b1a54312507b8a5212ba83cc835087a20ca83bc1890c5b07c411380410401004e00780130c593a0674084111f1a12ca33bc6770a713fe62908ff8842301240258210a0eb149c0de4fbd8b6e3ef2839c58d0b2e172c2f184b097330ec45cc5071a04e008c05e8200a0df3a3c791506d846e17462f885d0a0d7125426445eb83e217aa834c0cf07be0e02740c5951d021042713ce270bdd419e2ea842f1b614196128825c9f7f07c47df505f85f6102a82dc2271ab5415e126865ca093089c5aa4c07808a3aaa2f5c229180d117e370873108be15242f54f87875a3e1c5eb50418a2a23e2816c50b0a1e23ea307c5b10c1e35a280cc1510716413a80ac3291d09404e18f838d1d09404619182730559401e0538ebe8c67009c319500184d217a27fdc27105760dbc1474ff9891a140276bc42d1dad3fce74790449cfb07b473e477588421dd27b7c43501923dba7f8c3df1b393eb614c8e9a9a93107c1db8d489f4307b41064f8b8a4e17e40f385669f0f1c4435e8cb29f0714947b4c2991ce53d9e1288f8280130c7c00449998a3e2662428c4351f0d1a8e3518850976310845d84645885619127a6c42f1ff52d262948b489bab10b46ea4d118b723442167c2cf0052014a70dc0611c351c162cf87049beb117c6fa85ee9e2310947d04f0f819e2c7276ac04305453b0e07681f504012c761ed8ee295732ae455183bb163939ee73d8b6d0a2a2c1a73dc50b0a1e2c22737c43d1ad113360e684cc97cf107c5f34e2983f240b270ac58b0b1a02ba701c48f052e12ba6a5d013096d345e20c8f6697cb165c2c4821e95e72bcc20f842515252ce62de84c893f72ce44fd414b9ff2052c0bf8be499f70a7c80c4cb1884239ba5a4c49102f212c2586cf7d161a2d22606d03d00452f962928a7897bf124482a4b8586c20a02543c5bf1f5929e60f181c2844710fc1114a0383063d320a5d05b0a4a052c1d38a031eee3abc0228a7902f60354685837e94f3280c0a58153150e29e454c4a878a4a2fbc0a7825703ae3b8253cc48b0a7e3cf2530c1f11c09280e530814b02a629e40aa8b17204a031c77d89fb0b62385434586870cea344c50184392092036407c8e2894f3055482b814a94d714f4831856a8cdf3fc41d683b9149919162268de4829714940a58ff917de29ac0a781c9023a0016002866f0c8929ae2928bef0b1e12c20a5c14b14c3149482d80d514c226b45354a61870616545304a6b853e40640bd8f4d0222401a530c9ad070612d44d8c35d1a4526b614b835b0705266629d8500862b14742888a608297052c0a9905b1ff2149482883151eee266475749a18b763c424ccc18309163e2c57b8c0d1a0636ac4cc8e7b0baa400421c8b85134207c40fd8257199926867018ed504ae33ec2d18bdf1fe5266657b8959131a26844b38975130a26642d082490662400432e843917c90c564d690510296416c0a98ff90a4a12bc25b848f0922060c18a906700450c5657b8a79062a352a4d6cff902a6052c82889ad20b614947c58af7181a3e3468189b1095639ec2ea900108722e14535824f08aa410412b8bdf202a280a535ca8914d62a1c5068f690b42092c6de4b8587d632c482081fb04ae33ec5e9870c9363404483449ad92b226344d089671362)))) (q (q (ReplayFast.packedGroup 6 0x12da1f9c11b083a0fca158c3a117ea074c1584d4783f216fc6cf8d46a227444c722512588461be2891c6591b8237142be8f7e904f1084214886a8dc3423c3708331076a1192411c823084e107c413512191ea144c47d511f89ce065a784cf0914f9447627e859aa2370d7c6f2911996f20e7288bc1cd03aa3fe288ac58d0741444e5b986448c832e7c11f90870c8236ea888c5970b1a07340e884c4a21f0494208510d887a1cb2885c91d087e243a066c0bf019a008a1c9c3ab072544262dd8b609753108c5d442f586460bd2873c43121cd43de1ef90f69f6b17e47da4e8184623a02879c31f21e5307e2dd8c1e9ad706d46b540059b2e00120cec497033941d60f390748e6b009439a4d6f879235ba835c5bb20d540561c49014979310b45e45107827e04aa522c52114892e0e28f8b82a0fb017c83e4f198b423c622c2c5a10b0929e62938a7895f7146457d46118a2e1842882c5d91e0d357e20f8d5e9eff09241204a6b8a3e29aa5e8c42117a107de0fb8f7e9e6b137c79a4d6d808235b2843c14d210d42260d19088a1c70af487142b18b160ac274ece9d19b1034e06980c31da5192e0678a3081e70f1c079864aa20710fc6fa51018a4e2d5a87fc43f16d543f621f8dc09e2716d478981d50c1935262d48d48a1f70d647b74393883e0e4a87bc0cd05360e025edc5a117b543a62d78dd71d1e17ba873c3d906fd3c9e149837c9d8b107408d8ec48dff16ec79345558bda1bfc2aa4b6d8b760d5c1cd4b6b9ad23a3c8324b2b8bf22caa5b4cb6916d614cc5b64b698a5e14c45b44d1d845241c40658d5a8363094c03584291a3a06c2853c51d214d439628281d109fd181e0318606a10711e41a1507b9b3e087a7f5c22b16a93f460ff858d0b993ede1ec8d4281e70d5c67f80f307413c960f88fb69ac7358c1064c178a42305a383c1ed0e0d35761d48d5c8d2b00b4147869500dd392e24085791c961402590cbd70e321a3c822481387623ad2400c3a9164115662ae85590bd10fce6ba87310cf61b3c1f982408fff204c40082490ffd204e127824b10253b6e129824d12b1388e76d88f51c463b6c14288e29db73b6c71140838d3a1864156808300a502e61b780b89b97027431940a5814a3c92277c4ef1c7608fa530c1f114c2372a7dac5271d41376e6f18dda9f472f3483d4da782fe405a095c0a30255264e0bf85e71326369c1024f8f86ce0d946914f658bee36d27a5d027029e166a5b0c3d307412d7e6958504880b10145b08f4b09be13645af4f4b96c22d9424e8b611fd53ca61268e42969b3ca45a64f498a3e13ee5c184fb133136d62e98db49d030fa42dc85ce977317e42938bb89ceb409c1024e359c6a12ca707c48b1f4518b63169048840707c411480cb040535de21485da98470d841d04c2184522d5260fc495098530660f882291aed20ce2138832982b178c1364bf58b16166410f4bf183aa1402595c1e704d928c61e48cfe93270a5c14f837b86f6405a324c1f501823602307c2530a3a3d22300c2530a3a01ac2148f4a8b47142c7c7453585320e042ca8e9a89d314a425a44878a563fe204fc09f0b1a162c21a80d5040204441bf428d89be28da123c6350169027e04f890281bb3b9c740409f97ea0a341d68bd70e1e344c6b4843901ba10bc2c5840d022e0a342c685bb17ea027c24388b7075a40742958bd70e2219ec1a6859d0b4616340f68b9f0e0e091c124819309d23fe47da4487885e2c6c51b8f5517ae1cb438884390cf6103408b8b9f04923f4206ec28d013e16ec06e8b1b168a3d54222872c81bb40cc1468bf501ba121c4c984451bf9121e5fa80dd12060a347b2859d0b123e1c14184af0a12383c78c824b183d037606e828d8b76244204fc5bb013e1c4448885a30b8e03761d6890281b7083c1c58d68813f2fd4097859d0b4619ec35e8bf1120628c40f6809f075a0d34718872d0e0e037406d8445090a121c29a85d906e63e1c14680b30c6218041838197023e091a29acef7173e065c29a811e813f2fd451881ed0b76240c33d812f0b1a162c60c8b2b085e30545cf8117081a027c21c860e813f1bb404f86489833167420c8ae30a32197460ac249182928c62dd890314621af46098a2097e330645f88ad6983b06540f6824b047d2fc660c867b17ea162c60e83ad18421c1420a8a211eca40fc08b8bf10e5930861258a20983f16347d78a08983b30642dd8ae2983714ac73a825a98331af42dd89111826240a60acfaf14dd304e1d68b20982310d41bf82df1ddd2fd62de889e96430d34145842506e12b2600b80c11f2d2b0e0be80d7040921b6436842708462c82202c40515922b0c5684a6588d6113a15ac1671c0d00361d883b714c9001e60d8007011243a40064007a1ca2fd460a90f7182612fc873800705920ad2006c00d1846075c60c400da1ca2fd460a90f7182630448418c1d21ce2c14195800d05920e1c1c88c1f184211a422a5083982a43dc60990e517ea439c162831f210543e60ca88ac982f123425a42b5983e044460b4013880e0bfa006c4c1001a004c15a50f783a6306260acc150392306287ac699067143ce15c872ea1e313541e0461584921852877c5e70add439e04990e6a1db190c35282b2a1d712ec165909f056543a607c8c169c0f09ec7034685812e154c19e4539832e1a1429c50e797ea) (q (ReplayFast.packedGroup 6 0x14bc2b842f58b7e0e8426585910b320d9a04cc09905f1087e2cf85a11649026604c832f0959044e0ed87e08153342c1c1409985ea059c04c81d30152036401b8175022608cc11b81cd038e037c09484ad0c6e3ddc4cc833f08aa062429381bf00ce1a1410f88c88d0b1a1410f88b311fe09242ce87330d6a23ba399cf5516411ad6212828b21391a1657b821f162a28cc5728a73167e2d041248afa8c6f00dc0b3809905ea08a409480a901b2037c0ea81d3038e08dc1198113030e18dc3428fdf0d6a087c21c85ef0e6619d44608fa111511ad610f84390bde1cb4399838d075a19d4677854b13d628b40f68d448d0b330c1c68cc08c6f18dc48c88c911fe23bc45985a1084a145484a463783aa18dc48c891309b6246a31bca4502fe246446981db110112b604c82f502260b9a1b3ca871c51087e10f8391071633aa10fcced071a33ca054c167006e0d9c07880fd043e080405481f120e2075460f80ec86cf074c1b3810718e10d9e31b82f99cee3ba217acc6b0401087e77480f11ced05761b780310521038e2ea80e28253342c83440e38b3602ee1b380ba81bf44241b08f1e81770d9401140b9876e242a04cc2e31a520adc01b816718ee18dc0e38ee9039a074c0ea856904123a04846814f18a212ac14a84ad0532399c80681f9021a040c10f80b91c2a3b246658ccd196e02642b489870176116409483ed05f2037c040833d0d6e1ad46d9832701c631d4639827305ea0abc1858c2881c7038c1c68cc881bf037c65b8c7518e601340328d2f04e601946378c250976057217cccb70c7a190c19386990d0a0cf40488c47186e312417c8c448d4f0eb41db89108c6f0754353810d1b3502ee05d8e1502aa050c0a986369997154c2a48cc4997f094437c4cb7863e0c8418e8cf698ef03c463b48d391ae235446388d311920eb42978cf49917251444781db11ad02e663b8d29021a02e263bc0fd1ab608047748c6b83aa1a9a628c27716873fe41804b2986be394c2db844d01f20e7a582c4211ea5261e5898b5d16860ea4594496f96b610fc59e482782c6065a24dc5230936066c28046fd904e21242118af4815f0d9c05746fb9a6e3fb2313c38b210d180e0468b048893075c22445ff9a1a345479144f78ffa13443fb440587720edc4b7426f8852109441741b587660ee44c3416b80720aa203ac35f073d01b628f85668097162c2c4840d0bce1402024c10d01ee073c0eb81d3009601240ac80750b2e16240364075839e075c025804902b23fe40e985010a3e01d48468fe304ad023e7a18427084a212a03acd1104ad012e24c82fb0a0d012608b804902b609a40e781d71ff2074c081810f1b3a043403a85e70a3e012c1a3808f08aa38ac7f6908c811f10342c585cd098a101402d8fe480eb09a40e781d71ff2072408780f70baa4004280850307fe165c2c4849b092602bc2e6802300b60d0c70684048097165427b84108093045c0e7804b0092165c2c484f7021a10bc2ea900103a603dc036c22104ad012608b81cf085e075c0248500809710bc208859503ae141a024c5231b72040c7cb401598d6012405c8b791916081c100816b03ea005465f8dcf038a071c6288cb7194a00ac0988163009601b41378023008a33541388cd880db027403086fc802b080410380b900922de46458c6b199601d40be81d3204e3294137806d002a024c07b8bfe80db0124635802b1e8a314200ac04b03420274030808f18a206d465b81630c06005430c808b0c4e02cc0368bfe811f027409886fa80eb02e4665820718d601245bc8c8b013a01d40e78c51196e00ac098808f03461bea05cc04901723d1410340b9a27644c46288c6b009232dc05c81311916049405582008173068c0478c6b005631dc04d86fa80eb01d4024c049017101b60978a34809331ac0978207040203dc63b810f013633840248c51226600ac0d080b30c6218d46d1862300da0204827838d19b101260878ce101ee31dc04d8049023a0adc0fa816b006e05040118c8b04de1c0c0da8cb70bfe33546038cdf19b20e348088d41210d17fe03080311cba18c42ff913902c6329261ec2bf187902e65ff913d18d6009c10081f5040e05ac6ad812f1c5e38040a080fb070e3144670912f0e6a185c30c8d951b2202e466a8c07226a337a89ecc6b17fe009c0978c77013602cc045861d22723294313913b9996072465f513983a6332a717cc6b191602740308027008e08040fa820702d604bc0598631227202340498c51197e00f40e381c50046329465b826f1c5d44e66358027025e322c04e80b30116187402991378596336289ad01119b144ce10081f5040e44dc89a8c6b18a205ac2cb8037025e061473381531d3644cc0f48cbea26f0474103513581ee31da899c09b011e00ac05986350c4601b40d18cb72263073c665512f859233626f1c89f11520edc44c4c3d8e5e00a484f4a4380c6017c61e46f385ea290c80841818a5206045a48e6687fb1bcc78140ad815a378c1fe837ea25b16342cb84c4935344b457f851d135144b628d8519130944ae28d851910f944a628a86589abf10f46af4d639ac6097268cc67b0d9e09042c18d189aa335445f05127887a0fca747ce8f1ae906060c084ae9ef7165c2ca80eb015d289e5138519147d0ac62df82b09b3f064c4cc4bf59ef6233a0c0cbcd0302) (ReplayFast.packedGroup 6 0x2c5c78083871aad292e7b0882e8ddb0e9c67b8a9303da39f455f86ed149619bc2138a5594aa14645244a558b3a13447168a548ddb116436cc1ed0b5609747b58fdd1aca19e46b1868909a20cb41c586ed023619ec2258ef70db2371c6dd4abf874e2a7c52983ad155207b42d58f6b1fba35946b184bd087214ac06c81870df62afa73ec82f106e20841d68d5783da16ac12e8d651ac61a242688b8b8cf61902549ccf70b3a28645088a07102a109c36dca0f0df119160648cf70db616ac32285c70e221c3c33d8671203a29340f68b9f1dee38c410681631aae3c1c2d585c70e221674410882314963ca4382849f223e2e2c8434a4d99ee3c1c50346458db633dc5eb87110cf62a4c5cf8d571e0e045c2ce88211496046c2138a4f093e19145264d579e0e294a549ccf71432284440a908f141f146450746db93a626dc40789cb0b4a109c2c2c5851e5103260a980c8847b092c38240c9847a1b6c0aa80c914a22e646ac8a4c81932a4c59083a701921ad46ab835d0b3216542c8858b086a312415a8fe895272ad45cc8f788db708f40aa8a1717323564509423d847a16ac45681550db62a4c58b8a511bfa171c5cc8439087a1c445268a4f0cf637462178e7d1bc92a4e46d8dd11e0d274628c8a928db70924461423d895a274c4db823d02aa27445cc8d59139908f64de823d20762c822c2c519139108f64e589bd049216742fb84331b6a275c286823d0baa3b344a589c90db610941788b750b0908f628689cb0b3a273c11e89c89daf3b1432c842304722af2762cd131b8a35a421c8e5d173d3a6621e8e989cf33dac33c84391cbb045c76b4e2995663564714841702aa2af25cbc175172e39ac178910e9c67046c20e8e329cab07342634e2f874e27ec4e6842b089a446a137c26f151938364db824d101d2ac67998ab0906720cc706882e9c5b16c432e8dc10ce61cc421c820d041e17b40c380d90a561bea714cab31e622ab269bcd37105d3836213841d1535373e0ca8dce82e305c40cf4dd988362a4a6e7c2f306aa046c79583f69b73387c2108a969b3701146854ba582362e926bec229188d35ce0678bf2988f033c6ad4a1586aa311a41ac815083a2852416c82d0852108c549482d906a10844164c25870630941ae835b02fa34b267bd0d719ee281a6aac4351b3a0dfc1ae9004982f05dc6854bc9886a035462486b51dc6011473c42a5854a2f2230ac1950c29254e60b8a07049e254a69bc83d075a20c2697cb9510f5077e0ef88e692b74344410825312b5104e17884129a2b092c7214cf7849209344104cf58a36434a555c427084a20b22c2c6090cb21afc6e285851492295c6098a4c8b0b16140ca8d0713b6272460989cc8b0b2a545678c1315551286213841f1069127e2d4834d03da128424f84a30b0933b66d2857b1c8533ae5158a1c99bf16ac7214b8385e22e0a419c419106533666b98fbb1f5133560ba81950355332e12481ed0b563e8478c8641041d171626888e4847b1214179834f051610941248da51a363bf42e2823c982f092c124895a80fb01f4731803d182d330e067838299832a947ea8ac4996f02ec82f802298ef0e9c6ce866e98eb076c43d4c7381a240aa637c5f71e9d31ae138828e98a305fc2948e58989b166488a4c25984a08125e0c0d5178216647774c4981aa2f042cc837e988f09347624c458a46140261bc2050b323b8a614c42b1ec930962cc8382982b035435a4b3f8a4617a258acd570b322f0257bc50909612a1e1288f0694e702040294a378a5617fa3d5c3b71c5a0dd2250c4a11b491cce06a8e551ddd0dde2138f86851b10c43d54239819e39920f0c24b049a2032054c0a91aaa07d42cc8733019e35fc11981e10706011401189ad16e10786054895707be0e9c0678d55051a163411c85970e6635fc2f38415086a10b41bb84af030a006c4f581e1134a11247388a2d91d624e4269893e8893092c12687e083c30bfc87240a99aaa033c6bf817f12ae0f7c2c6823901523e2c25640a9819e1ccc6bf817d046607840eb81d1089230540df80a902a62e224f5c5970b1a31ac2644957819e35fc6aa85990702011411981f5163a163411c873313d6008c14b89570959288e0228b709443092c12688028893072c2244957808a06141a18bb8851b05646aa8599019e0a341c185e70b2e12bc6aa8599051a41a42c682391182206e45684df11710a366aa858d047223040678d7f0e6635540fa804500460a4c456828d0466033c6bf8d5b103605fc1dd89570b56171c38b86d509be2cc4511495789be26e240dc0cf1afe01141468d5503ea1ccc40d8023050635542c6823905260a5c511815312ae28645208331103a1674734481b819e35fc39980451af90a36399828d019e35fc1198d550b3207d40228023052e28dc4f58a170b1a08e426f8a38851b08cc6aa85990b1a08e451c89eb142e206c745828c903708cc0678d7f1aaa16644f58a17103602a40fa85e7004635f47018a369037060c0be8045007a288451b89551dde0a1c40d806b189927ae87b88d3a0e20a4c094473383e635522f1c29907ba17242f185e51bb11ad621a83848d0b16242c583dd17c518de01a805c8ae3080c02e44ad895a3f9c76f8936895b251476e88ea8807208408d8a4e8133026408e427d880609f21b3d0ed01c10266081809885f3))) (q (q (ReplayFast.packedGroup 6 0x249445f8445093d0fce1a684db1df61fec21383ad04a23db447d43958b8612b41ca80a509b61674497891907e6242c1ef80cf117e367424f843b1249127e1ef8d9d11f6249428c8a1487e702941d885a90846136c2ce85c706ee1c442519057117d0e5605284db1df61fea1b2c43f1a9102962e1908d0b8602940d8c4ad01d244242ca818f1671036628e81b0814b422c06c81590149036648985c3095a3bec46787f501b2247c22288b904a20fca06cc0a50baa10ac0fb890503e203640c68d1d06ca381206cc22903e20d341d685bd043a088406c839508722de420681d70b2a13120fbc5d507ca0d647328dd503ee0a4c06640af824602ba052cefb01490d8621f859d06c1117e210841f15b10fc6295901c878702ec530436188be0d8432e40a5925202945b180a50fea0f0c51f824d0846167482b868907e2411454143f1a0b602c47388bd5074e255c59143c38fea108c2ce82a5117209341e19125119d0f0e82d80b11ce22f541d3895712090e3e21f8df686c3153c2a38f2e814b0e3c05289291c2e02a42ce83f1093e0d8440e8829078620221b0c1f106c1127e26a859d1502268c1e18a3a86c3174c2de8493218e166c1ac836087e3167451f8a8310e2269c8228689214e2bf2052c929014a0e3c49485c30bfa148c2e981f121161fd47508493218e0d821c7c38f07e224a424f905b0162221c48288b90496145c5ea449fa15a28fc4388b23134e16941db8f290827147457e43f1871e24a4052c5d303e24124316905b21161fd40bb85bd0926029407183608787145c0ed9094871f24a448288cf11720edc59043619172244c5d2891e854b142c49a40a5814a3dd2137c3611f9908f6555826e826f0cd47344119895a012c56289db143a167c08c82a5107a093409b8abd084608f41968ab31f6a3b144ba851b0cb10cb61268e6f087a046c68c8730847b12b40258ac513b6287408c82a5107a04dc55e8aa503da0e3c5598423049a167c2d8823d12ea33d487e86591b822ab46e2843906be2e7c7ea8a97022e104c307423d8b3e2a5c28c90990a563e2a09bcac5143a08f441e813715663ed44ba851b06b21754218824d0bf63d9483f8acf032a3bdc33f862b0d922e5c0d74137849a107408d8b9f0d02194c09b8fc3155904de72280b1026d08f641e8aa5065a2acc21585d5084e09342fc81ed047a17ec7598f6520fe3f5454b8975159e06542428ef709de19fc295862b0d5e06b47ad831a865b09340f6859f0b62046c1a78b9f0cfa1a0436e86cb090612141968b8c854b12b408c804b158a276c50e82a5157a17e40f6859f07862a9421a8db5159e0fc45598fb51b7225d21f8c3c3154a10d46da8acf090a143406a81ed0b3e16c420b8e6f087a387c3988e2712ea1ba42938b570952164c5e143c383da0e3c55985d5085e36d47598acf1c9a25d21c7c59f0b6239bc21e834f0e62389c3678483090a0fc4196cacb17062b3a152c1570233012c50e8ac514ae046455e82a5107a09242cf823d22490a960258119157a295c50e8ac50b3e276c1528aa5047a295c50e824913b639e471442a58b3e107c11e82490b623a6487e86591b822acc5568dc50872374208cc04b158a08f452b8a1d0492167c4ed8155107a38cc08c8ab31dae2a9211ec519152d0466213859f197d032621c80c880970a94054804a81930d5c72283c31f21012e2c282a50192012c08c88ad02b23c0411e81ed0b5616741c7832d0ce61cc410684d10bda061c24f8aa089430934893438f83da16ac2ce83b7071e19cc398820d09a217b40c38ab7093f14ac263438f93a2415a196d0570a322a320b1c5d5085617ea08cc1591495012e2c285ab054a0324256854517ae1c44387867b1a2619c432288ad03da37f4126901d1c62083421c8b9f1dee036408c849f0096058c11ec4a108462a720b1c163065a05442d5859d1e5208f428688270a72198c241863f0e0e0e3c070404b8cf6093477b8193173e045c2958a9f156a2ac48478d9309ce2aa4560835f00960e9224fcbd70e2219ec1268ef703262e7c08d811703da1c3c33885ab041a061c6fe901d065a38c40a884391a26167422c86d9093e10ac206834b0b16165438384c909061214563851f1c95127e12685ab0b3a20cc54d8f29047a127c286882708961a7c33346d9849a2a7c558908f0baa10ac28485fa8c8b2f5c3888837102a40742958f8b105e28844018aab0e09161625682a50192274c054880f1396109c2d289b70b0a203c4e58e0d136e16741d68e2f139a273c4e4834f0236346c26889d713aa100e2dd8f48854b03242568cf70c8a1bb41528403074e1b640f686db14a620845288d010846295236dc6db03da16ac12e8f6b1aca358c34484d107162e2a36cccf70b3a28645038815142e283c892440399ee2f5c3968a4d0e221c3c38c867b1d8a1a3c5cf90790236411452742a58dda33dc2ce8403074e0a9436c8a5310421bec21c83f3149e444c0678c768df710c42fb847f1492392428c8e33149d1b6622c86db0db207b41d385ab1ed63f746b28d6309a210e429580d90716061c41c86fb10611b6e33c8e7915610a9667b8a0714323dac36d8439054a20d2201ccf717ae1c44387867b149a3b145cf8f0708051bb64e989b7101e26f4822859d0d12272428c842920ad19160648cf70c8a22543768a2b1532) (ReplayFast.packedGroup 6 0x25d61808b74927b23b421487ec840710943f541ad918a231c72888c881cb0014052818f062204a41148d5b014a00140c783111842039404c81ad0162080c26a892b120e37cc48a40e5800a063c18880a501ca0e9c41a829905d520d605c84d5106a24aa05cc0b9125d0396002818f06220294072812985321b640bd8183025116262c488d48db312cc71a848f12a1080e36c890a835b060c0bd81f10b7e088407589c90bbe2872072c0a5184200140c783110406063c61085eb0b4a08a4052818302fe07c400280e50a1206b4100812501621b6426a892b1bf6245236cc92f1be624622c4c4d511a112be49e8940835b08b42ce865d0db21cc426a8589125606b448a40e581ca12ba36cc92f12161b6448c493d89aa24ea2c4c9031b2623fa1c2c93b11ee2484495899d120d08b61c184d5045a24aa1c1c92f083e242a188c3110b8633e2188c4e109b224f2177c24b10f1063e05285bd031e1832101c29512e900160528525000a080c13cc5f7067e34e2092c8b1049621fa002c203014a149409284311c0606340028b49019a369a0fbc0cd1639001610185f7014a14940028d38831b005c14f818d13a9001610185c3014a052c03d832f0a4a04947018431000a07dc14184af0b2a1244066838283ef167411287e911b239a443d418d9c0612bc2ca858f0b1207da002c5251c0616f47bb8f990916011469484c91dc206342af8d0b05de00147a5423d847a1364864421b8cba42c4288887c824b0494052817f024a029429284b70962352c2cb80431b0104960529051024908667a880b11d6104960528219091e3a6c14185251b56170c0a582030bee09e400f83851a06167410d8daf065e08940ac81250ffe0c4210dc0a50432123c74d82830a4a36ac10185f70b86052c13c8f81070a340c2ce81c90452086c0ac8d39065e2de43ff8225062342dc18842258b3a136444487f71cd223da10cc0a50432089476a84ab17e508960528203043208944de8f94870b08f426c90c90fed089629285f71f0216242cb82250392408213cc5bd1eee3e640228a3b003e09e4731860d14c202641c2814e9477122c10c40c381863bba4ebc3b7075a2b8a101c0a50406275a515c1cd17e128860e28efe840714941148203030605ec0728e9b052a41c2101c2290962080c0724a1d9cce2f342574a1985323e22383c707083e108447647078e0e240a4e7cbd71ce21c5c78b897a81cb273c0728bcc801b003453783ad14cd285e4bd83b7131528565eb8e710e223af44c542198a4a3a6c10c84b0941f0eec4234a079e8a06fa4edc87b0fd2180446c49d78b8602944eb814b02b5275e4eb80a4939f165c4e749d78a4a17e482c431191b22394473831111bd275625b84b1053e2f324e9c0a1040927467c387ee939f162483d49c99a46123c79249bd81ca348a4dbcbe7122925d60bd8d1c92ab3e2c0eb8b2a92a31244066484789b224aa413c24f04a220222fec34d1ed913de21288468623143c1798f58845b107c2108ada835b10fc20f8df6814b17f40d6822d014a14ac0aa84f70b4a0c4227bc5a50b86167426884f7106222ec47b824d085238da22fc52703c615ba0d6c1ad0b4a08b4052852b062322e47ee88ce835b169411680a50a5617f426888bb11a209242f68d130b3a209c4188658814b17f42e2822d014a117c19f8c6f0ad2142428f8527038a07640e481ad117224cc49a8cbb110d06b62ce84d111ee22ec468893b1112375c1248d25032a1a2465c8669062206b240bc59d102e254445c9095119d25462e1859d09a23f1427b88bb2176234222fc0a508be15a40ec8efb0bfa17141168955125225d42df80e907a6254445c88cf1d1e41124bac95510e2244c45c90e9119d25562e1859d09a23f1427b88bb11a220c485d445f9df617f42e2832f045a169441e89291732244c2df80e907a625446b7845e92a310e421e8075123d20f62e1859d09a23f1427b883111762344126912488bf117c41e487190e224a421f891290e33f1421f8814907b20f47e2883715b920f64948add10730edc482483789a23f1441ac3b7120d117e413845f12511ffe3ff84ef049a094c4a848338042006c0c2483189a2146447b482f88522b62410c59d09a23f1441788bb111224842d2824b1d3108b60528255045a2cac410482f89a2146c444482789a23f1421088f69043089c824905b20ee2066077821a902f385c2688b0511ed205626889148b8b3cd42e28f3511c5203e1ac842d221e028c2084803883210944784707883e109447947058a3e14ec2b246fb9586305a376c59b0bc20dfa146c5f705191b762ea83590b350e16192800481a716540698c1085df342c81a403585360bbc01a83848bfb029429f85fc8db3107c21f859d1b811a9e35386d88db73f3c58d46d991fe0ec4481469f8bee0cfc1f2853f214900ee01d8ed28ccf010c102403b82fa081401d8a788c8b093c4aa45fd8b7a131c261818d092a34722fdc4970b2a1254066837e8b0b205c22288188a9f3cb4494454795520eb454f453991ba0eb446d44ef84a21ffa254c5e520b1127e848837e8877137c1dc890487e7169420b843d15b90e562f385e50acd07de6b6838283630eec26f8b32814b170c84680a50b8606c2052c5c3211a0e540ac85c3014a136c46a8919095a0e542ce8efb0ff60fcc48581f7019e)) (q (ReplayFast.packedGroup 6 0x2892168c93b1146222445d8a5111a1089616b82d104490d862ce85c704361c420fdc0e7099507de0a585c4837b07440d8ca07037906ae05785c48203107c72140af800a170c0d880af20660462057c1b1035600142e181f7023214e41dc86a3086a0354161843b135a0e9c50181fb1a4619bc08080af0b560f6c1b089531c851a8e0d886a3036207dc1dc859d0a72256c33786591b8a230c5258d2f1a0e286a416c4310c95209e0bd8d0a887733ec7cd436186c2376455742c3886a03544d68c4913620dfa0fbc1b1035600142e182c30a4a052c7bb8f991c060a7c40d817b1a160ee44ad889503ee170c0a5859d105a10ec32c852b1fdd206e40d89690a1e25c240dc5110a3a2a52351c7e908522362161c1b1009700142e1804a836306c481982c28cdb0ecc424841b10c90ece214841d15d506c61d981550362138433682d705a2167447d888d1cd21fea336c3b302aa06c44c084e111f61a8c3fd84291ce10ece1619033035606c4270859d0cda0b441d982d707762cdc4cf8af51ab239a4435466d836213844c08005114e24bc47d888d117e10844e642c38362138426f8936836306c481981ab03620b0c0ac84df000a095c2938a8d10362fd41248f07058e2f646f542c3836240cc1dc84df151a2fd4494881b077629820dac2c3226e2ffa0d8c1ab036a06c42fb84310a4a17a454985870c1906d60d88005077206d41d983bb139624420dac1b10b863ddc141814b000a16740da8a3708770d0c7ab41b5913e21d43f189af112d06c621d8155087606ac0d884df036a2a3221dc3b9035619b421d480990c6106c422466d89be10c42ce82390c961fd447a8913123e25b44d28fc088770ee426f859d08760b4416b83bb10d2266c7348aee8877001426f866d0876202443788291ee64414708443b89be10ec413825312c519b62ce894d138a27e441383bb04be277230ac41d15d110ee26f8887151a24d43fa89290a2216ac72d43b9815206aa0dacd0d1a9e2a020d8cd59036106ae21d90330356236c0d581b509c2242a0d5c1b5077220ec4b9884d02ea05544618005149606ac30a8f1c8357254c29c859d15e619742ed8e430e2219b42d589d10356252a426c973036a0ee441d843b000a3e6c14181550a722bcc4a9884d0c2a33b24b9c1b5077220ec47487e9084e25ca4e8c9d91e3a34324b9c59d1a5e230a41dc3b9000a20ec4b98157112a16ac473887b11c222b41db841f049642a24b9c3b914ce16740ba81b51496276a41dc005036a0ee44ec85ab12e614e441d815712e614e478e8abb083e345450d483b800a27642d5883b0432094c72181591e3921364b985391e3a33b41258a1a877313840da888d117e092c1dc842511f50ee60da800509c210ec45385ab109a0ee472149cd8b5634524b5c9eb03fd21362848d091d5d1a8e3fd8253111918562e189fb15722c5c81481db0c2a33aa29cc539159a14444b9466f800a225229cc50b0a2e25c210cc427084a21220dac43b2066086421d8f770506170c0a580050cde1a8c4e585390b3a0ecc0da82d7109a39a456946a38876086433785c302961fb42d285c70e2225b42ce8909216223b2337c219087600144e586a3162219bc1dc83ad12d51a8e002843b0432272c7bb82830b86052c35185d912da2742351c43b0a4a1a8c2fb8a9a93973e640bd8f77091616ec4f58257029e166c1b18e068d47170c21d814b1e8e3ddc14186a30b4a2f7448bcced1966220428889168d4710ec7cc817b1eee011424580050b7627ac35180e320121cb24b6c25304a221e24b5c96d0a2229e2323cf630acd086621d8f990a4a00142ce85f90432284c4e689cb023a25ac5518a1120a607b40ca8e1f0c8e2eea509d0330875273610c85f90876170c0a58525000a16745498a9d075a2a7c69b8b11098e27344b68a13084e14ac2889098953f10ec2928f990bf205ec5498f77008a41ac1199070953b10ec29285f915372a4c1f884c6952f07b46e74219887640cc10c843b1f32001482985f90b3a047444c890910fe22c40ca81ed0c8e387c20a8e4e84330ee42fc843b1eee0a0c2928a930c1a16342c385e9082a2a5c119821904012a5e2fc90db0bd12a4e0e3909a8d4710ec2dd8f991eee011414185c30296122c0bd89eb01c61a8c549892d925a22f43fc832d12452a4e2d58a930892390c28887e1110a0cb44414a9390ee1f9445a851104a6345a547c3b307722c3a53cc59d075a25b453c8a8e9503221c49a8c1d103529460ca90c28877170c2568a51150210ea548c5c309be0462546c00511412a0629f8f8a94f3093c21286f894a3170c002804b0b3a137c5288905126a221c45c81ed1c3e29be21288f494cf27ac6bc443b97ea00142e1804b0876206c5288a6184923c1a52bc5f914ab07941364a51800a225426f88a0949f02845f24965849e092443b4315862a21f4287896481cb039426a902d128103960728b670a1e2c0a1b0c421082e2a442708aea831f108c1b040e58a16145458040059afa0012052cd0b03ed0016002818f06220394052822907ca17ac52785210a8627242578ce4949f063c0528c21030605ec0028311143a007c68e4a4d884a2baa525ca4b09c221ec87c88e6949736b444644af895e14bc5f54a49920e13544854a3b9bc22fac2f649c9937a135448383ad122926f648583ad1231) (ReplayFast.packedGroup 6 0x10e41ce40f9806a06ac057843b000a03e47d787070b4a171c3878d130ce20b4414684f70bda14cc25e8fa111790b4600280f90b4a00d405781ab0876171c3878d13181e1494063820502f6287400f903d1f5e1c1c1688e71065e25ec16b83f30bda14cc491443b8b2e07cc0fa83d79cce3a6a0d5c03502aa00d40d5866f006a06ac07c83d7000a095c0578d5907be43ec228887119e50f5e0a9803486c303547e541f79172134445d41ab81f200d40aa81530a22202c29c89650356116c41d41ab83ee107c0d54035815e0d842fb833f006a36bc29281cb18dd00d61b080af08760cfc21883d7006a033c61b8b7109df0434176443b840610ec07c853909de2694339443b82b20d821c2c82f10a50d861c280f9015e0d841d3843b015214e427780a90a72269432386738b3a1be229cc8cf0a6b1344468443b8a4a3eb470189510a690d861c280af06c23eb414c859520d10d861c280f906c216942e3870f1a2614440578539203a1cb4737869f087221c421683c522350d8632385a51ce210ec1b088f90a3a222a21dc7eb0a1e1fe216bc6e105ad0e160028673087603e440586a7074e1ffc2d2859d107e285c32e8dc10e6210e42f6881b0d6a170c6f183850a6624b240dcf8d1e363a6a35ac35f223242d2339c43b0ffe1ad441f82d181f2001473883150ce60b4235ac43b065e20fc3ff89ce85a3167416888a51c4221d221dc6b501f202bc21d880b906e20e428846b5815e1ad421dc2330a4a39640c1817b0876287235ac6b504660e5652b81d703ca0e5235ac0f90a2220fc4d285a5015e171c738870f0a72344c396901d1cde10e4438869f07a6446a34fc821169914467e2892881f306940aa81a501f21444337c3a701aa17ee35a8e251aa917661258a088a2303e40d28435015e03547e585a50a22171c38c868f0e1e344c388867b0bda19bc295896504b607642fd446581aa1ccc10083a185360a4c81340f9834a05542ec83a708ca069435385bb13d61b042ea835f0742166c07c8cf08bb306940aa81a508ca176428886c10d3e2f5c38887190cf61a3c12e866e8d3f17542dd835f13d6166c24a872d060210e4811466f800a22ac4648b99110a270c60e8a7c88cb06940aa846481a307fc10380d1204d15f66398204898b31cc813820088cb14442328a170b86139c4b288ab0496257a232c005034a1444057857d1eee3e644e58283053a0a540bd85a5004640f42e387170daa19bc00289cb09161314245853f0ad20cbc2618465013d13160e3853f098a027c230843d087e263a337c5a50b8e1c4435e859d0cba245c4c5457d934a06ac2d58e4305df259417788aa8a7314e4125866e8a23054c0d2428d851a093c1248946851b26d41258948835716740d585390cde387c125857d0a2106960d280af0d3e0a34323445b8bb2116a34fc2030349191e58288f308461faa10dc427084a21120d2c69f0ffe14fc0d2869f000a272c0578f77052a0c041418f830a4a31bc32384550bca2dbc20786a704351a7e0d280af1f323ddc14e829504661a7a10dc59d1ce228545eb898b069e0d343888b2f0436216a34fc17b20e119ce68687190d1e306c2ff41d3851639a20d2c1d30b3a069440587e70df2093c3f041a5815e0694339833f206119ce0d281d312da02bc33980cf134a21942fdc3df072a0dfc2fd858b098519ce4b689a509cf218c7388dbf0a560e9c35384390dfd09ae0678ff0834b074c3ff869f04d6069440581d3103616ac2ce87ff0fca390c32e81ed074e19cc3988e2d01b61fba0d2c0af108e139c14681d30ffe21540d2428d867e0f5c146884982060bb20d2c00504ae069465a8849134a07b42d2859d0cba19646df8e711c6619cc3988ec508720e9c06d8b6d121d139e0e9800504ae1ffc273852b134a218a273c1d3038a32d442487ff03b2211c66884e7134a167432c90c51c663b1446544e78b3a21dc4558d250a36139c51e4849909219ba423c84703a61ffc42a80af109a0cfc31485690a12219629588638b3a169471b4855a0a644440ff484d8b4a001412b81a50a2207b44d285a50b3a390c1d38e2d0d4d06962ce8877115632f465a81a5224a22da424c1ab032a14e234fc0af0d3e10e44d28dbe908f071c3514511800a170c0d585390a22378c721480b9ee6202a41dc9a519bd206e00287e283a7079411985f904da074c351c53f098d19be002889088af001444b428d9b3a0cfc1468e4508ad080e49e8427040518362dd860c8a73001443a43119e7627ac173827b055108f61ab90f7221208964f580e71f9907de00288988357001445240af815e0c4405785c303ee02bc11287e9047a21ec12988d90852239c40d81ab0cde08f443d859d0bb61a0c4618cd3115906ae11288e7015e08f40d5859d10f614941198e5902ea43e44ed4225815e08f411285c303ed08f62e2817f1692424c7ca8597091e360402180bd0045089626c80af044a1fdc21488f6844b08f426c80af000a089405484f7911223dc45188d10a3a384211ec4d9015e14e411e84f710a914e629c86a28dc3147428789aa85af2c0416b89de8a731364057859d1f2622243fb88f7044a14e4142851d0c1e345c6d282f112420d345ba89148d4713640578f93108e22243fb88f70a72147437045399112094c3fb443b803e41c21dcc52b1c710b5e4bf8a5f14a2))))) (q (q (q (ReplayFast.packedGroup 6 0x154002859d1132227c45188a5083e40cc01d865710ea27ac0a9862b1122224c66a8fb881cb037c09480ae81bf015404f84db1519015606f80e50b56027c26d803516c6015407e8e4280ab015406f822d01ca027c26d8384845b00d405785c30c96178411e908c843710d41b040fd9252108447a40e580aa037c04f84db0b3a10c411c864b126a244c48f835511ea1114690405581be027c02a828d01f9015607e80e501be027c26d8905126a05641d68055119d03f606f809f01fa136c537890481fb037c2d584ee81cb086c06fc22d015e03f47b485e71b7a0a647cd809f07e2037c29f82a502f6342c07283a70c8e169a116c0df0e0e03f404f83f101be16ac2ce865d0e22171c2c886a681fb02bc094809f006a0fc406f85ab0459037e06f80af01fa031614c8d311a661b64062835b1a4503f60aa80fc82032d243248e671f4503f601a803b09ce29248478731095e3c8a04fc035073a027c07e8381006a2d8c49785ab0202356448c8cb111f5040649780b90202242a15ac9eb1f5d027e07e85ab070200d405780df14320ad41c1809f0b222c4a15ac381006a08b611688351c8503f62d58381006a02bc2ce80fd08ae1444135866d16c6197438885c7056a192c2f0823c88af086c07ec38101fa115c2ce80df006a139c1c0892f0846197438885ab106a171a1dcc4391de90ece20c8a4c87030e044168155006a16942e1803b211a00ec01a80df1492139c213859d09ee1964689803514750e060aa83b9070200d42e1859d11aa1fec846803b04722d8c1d98cbe870302bc1f2895707010ee62d28155006a167406f80fd007627242738a490b8e109c6c44381806a170c0ab803b21190a9606a8bc11dde060c41341ad8fbe2ecc3ee409f81be40cc7218035000a16742bc85ab013e28144a789bb07723e7207ec035015e0a6436c817b0306342c69986fd000a03941e2809f074e037c72140e585320e045f1848f0199037e01a80e52066260201dc4b9006a00142ce8457007640cc4c081590b22080c2ed8683035a037c44c890910fe334c45840df8b3a176c34186131e32226c66588b28077001422b81590076136c49a89050fea228415288cf084e3c6402ac91301be221c07e805481bf16ac7f0403b806a115c0ac803b006a0e7425c859d11aa2d8c2ed86130d06242c66588be80ab02bc4f583e500aa07fc100805b02ee03c406f40fd815e27ac1f2805500b603f408380df02ee081202ac005015e27ac2dd82eb04ae015413d82a902fa199a22bc4570b2200d422b86a72066260441f85a78b3a182400287131d6a343444d45919f3a0754306453f8306383a22bc83f000a144426d8929126a241445083b708ad144641f8035073a16ac05c84ef89de390a27bc035128113be01a8b6289cf1fec26a87f688b72024214861484f30d7c13c431188b60c444f2445b876e0ec44f142198432116c3f544c3882e210a22dc41b0fe10866214841d11e100ee10c803a88af16ac85443f18a1641021cec005114d0e1648983b112510ad649783b112310a3626d90df120909e61e98ef4843700d4845418796460eb459e41818b5216ac4f8409f8b5216ac4f9403b95be10a442b4035815e00d401d809f01a710d406a8c2505360a4c0c39016813f00d429380af04f202bc01a803b01a6149c04f8bb90302086c32585e50ade076415a409f807602a4057803501a60cfc0c08539013e07dc124828c856b027c40b41b185323e52069c0af006a00ec0d8817702fa234c06980af00760f7c27741b193d603e20c3c1770133342c04c40f9819e0812069c03b006a02bc07c843501a603546128c1105360a4c2c585910b320d7480b82b5099103e601a81e30a4e06c40e686a281330f7c1bf83df1e4e033201dc03b006a149c057809901f22ee40c0853903ee092404f81871d9a407c63741878e0e030e40580c281f300d416880af067e026438380350302202c29c81f70492030c04fc83111ea143c49a40998076055401a81e3006a026405790330a4e15bc2b485dd01f1026601a803b015e0cfc1c2817d206614fc04c809f074e061c353409f8a7e026419f84c7013e0f4c0c3cc1f1fe9027e0c380050b4a11542e3870f0ce20e747a68ed30986027c5cc889b1f4222ca1cec0050b4a171c38786710e221af436085a50e5a2c2c804820d0b0607b41b888af051622e21c2c9eb1f710c461d689ee8133026426340f987e20e9c35385bb062100ee01a80af030200d429380af04f200ec07c821b84362e6428840f9807600d416886a7006a149c07c81d9203a14ac26381cd036103e61c287f301f2093412888aa870b2e6407c83639192209416bc2510fc90b46119895481f31a9c39685a50b8e1c6434780f904b6139c464843f1e1100ee01a80af007606060c0817f087606f605e8204807702bc01a8527037a00ec13c880b0a722c840fb403b93d62c7c88480e70a7e00ec79e41bd8a4e079c0de8f8a851b167429c8511107a44943fa421b902a244a0d5c1ed1c79063610d8384824b3d5436d40f984b6208a061c0051c8615ec2d585a713d2115c7b689fc806b02bc01a81ab01f2149421a8fad053206342ca80c3179903e60d58525015e09e40d580350a4a02bc06387070876303c7d7820502f6287407c8a170d4e0d8c073828d024a0edc4668249116d0a3635383a71b7e) (q (ReplayFast.packedGroup 6 0x8a1b9c88106e621fa091c42f02462b2242ac0d5184a0a6c14984c30045213645c888711ea24a4489824b196111de23b851515dd21162d08b94907720ec4228936903f140c506881f224a28e2425c7f3049a22da423c3a721710b5e12482d6908b1454890484392362a9c486467990e628045a880a9023619e454248419082219c20d884a908310a420e8aec8bfb20c42fe483d874241a241dc519224120e64c8806b15c920de0bd83d6903b2074446851d11f5106620c841d084e2402417c1a5105e223a418c6a71262246c1d4890c8bfb24e448d88fd0bfa24321ebcbcd07ad20be49387fd083a249c4a187fd123622a44608a9711f9209e14c9068904b0d1c1734823948a00d240bc817130a14544d9481d8a2e145443e45038a0620ac1268a0c84f709ec25a428985123302384c59f0e11203e40e8f11168227d44c88cd314650a061408022813f027c2b6880e802b0ccc00a4821931a2b840358858903b27b4593898d19a628ba40dc19b2155140e1288249103d1266280850309320bfa40bc51d0a2e2c2223bcb5b0a322bd2066c297019909ee13d8476902b14f4280428181760a0215fcd9d057e0332406c1d91f09202628c85da8d83124c79e456b8ad61b044b34807959e14cc56546c18ad61b023fcc0351512271c395852f0fcb16c4775472d849219742ed86890d063d02395c0351512271c4b38c1d14190b56396872a857b0af460182cb19cd0af616a82bd18090f3614f83cc8e3f1c7c514473381761032396c24b049e2832395c9590492259a38fca6313c226146698b068dfb33bc1658c088dc316346e446db897a12ec65646b58baa3a32264c4c90d6a2d92360c25110190a0617d82808d6b144c28c8b0885131ad4592828505122bfa35ac28705122b822e6c3e106fe17942e645dd9fbe38da2b5c253049e20aa27fc5131fad132628a851315fd104e2118ae685eb147c29e84fe857f0bec407422188aa10320f2c28b054907860f085170a2a144c4be41e183c2104c4d341e18a32146c4c141678466059c08e85dd02cd0346068817702fa13120b3c159046608ec0b341a583c23b6c40f4167834a354c0f283410466059c15f822119f10afe119816704db27ac100416783ca059c1198341036a33e20b3c233034a02f4065896b03fa16ec769826f02ce1322110c337002907960d28d5303ca08cc0d2826d2092416c31681f101d20414110426d8bf208cc054826d03ae0d0c2b58525054208cc2fc826d0686075c2b58525057d08862df822102ce0bd2351cd8102fe165c849469f8ba6124c137466f8a3e15ba137c9a104de008a336c09b1d8d0cde3368331066e23ea336c92f066623ca0d2c1530349185630a82a10e3e035458a8d9b06fd192621f88e08c2b10d415041a5815206922fac53b1caa2662286c14f1e8a365a25fc5f517ed0afe2e28118854f2ff415f426784ce12f425f8cdc84cf328425d8caa834b192415381a504ce35e42868ee70b1a3d241b04267854e099c05e80cb0466069428f89550a7a176476c863b20b90a9e15381a50c2a3b9c2564615854e14322facca1058a3292153c2330b1242840d28615008202f42fa8a45054e191639581d117d917d62c484ac8bb318ec280457f8a2e3ca2286c2350afe17d20d2c2330c8a17640d28267846608042c68ecf02b20fac30a41a5846617642fc8a550bb208cc0828b7702b202c42fc8267034a19b41b041a592aa099c54c85f90cda069443689311272243448d89430a1a0d32336c5252071199e49589b7120d18566ad8614834f325c61981a7193119261198645823a177230acec30229183e01a89428bb300d42ec45dd8206081a153cc0704ee05ec1534007804e009400345c59d3a17147568bfe85e723f41798926857f0afc66b45d982b208cc2c48a9907d617645568abd087e115467145d98bb20fac54c834919fa33822ecc3eb15322b445ae834919c20cc458445c59d2e0ae45fd45b399ba12fc65545a78b6643f22c4c2331d2634d215fcc01057e336a1a6c34d1bf62f6a1d9c3b3163115e6210841b085221822a3c807085225da29fca69075a29c220cc7f108321fb2288c41d0836210a27bc3b70ac10e160bf8384895f12bc12486448703033c1c044ef95ae0ec456944e9951e151a273c17f1d1607fc14a829d204d130e0bb8e748703264c0bf83811b0226b414f9026895f17644b044578baa10ac76543cb87e20f2a224c1931ded101681381fe87e31ccc14b8100879b0a5c81343cba01e03545118732870b14a48234383898621021c0ce6b1f4613a42cb8ac286c31714516435b879a2ca2177c08d21110ad600f903c843f167410f40db8b5e036a079c5b701e50a96214860e851b0cac875423d8bee429207ec0fd204908b62128afa8203280c06840fda05210141dd8988813f0c04407403b84f6010c1544035813e00d401d80e58466314201dc0350076054c057c4490fca094c43b4035813e00ec01a80af01ca14a4819817f0b1212dc128829d0202139a072c2ef0075037e1e58ef4813f00d42e1908d013e037c15a809f007600d446a8249117d037e01d80350ff6093445f409f89b600ec04f82b5119e092445c409f89b61fd412688b880ab015440e825114150156124824d105100ee002809f09aa015445180df01ca055401d40df81ca027c26a80df07e2) (ReplayFast.packedGroup 6 0x1fea06fc53904a21fda06dc03509ce15f42a3407d82160b5c47a8055800a0b5c085805501b6385c03e80df0b3a39c432e83a7024a1c4439880cf057e35a46ce854e80ab00ec08582d700a9036e00282d70216036c0c6823908b5036e08582d701be01f42f184c3037a167432e87311e32204442980db1ad208e40f68584837b130c42e40db8b3a39c406d865880fb308403e418185e2064c282407d8a2a037c0de807d02160b5c0c085d704f607dc2e383a7024a033c12e8d9d0d0e153c78541f78bae2f1a03ec2d7006a174c085807d0302142413185c7074e0ddc0fb8187019e30da0fbc5090bae37ac0fb437793e227fc1d68deb13cd098e28487110e1e1c6433d8d130d1e17bc1bb8f41147e17dc131437793e227fc222845713ed0afe4f8881313f1036e689867101b509ee4f88b9913f1098e28485d70e1e1c64689868f0bda203412d41f789d231bc12e852b20dd06f601d80350ba6042c06f82d70a2a14245388a83037a37ac5cc8a7a837b00ec08582d70a2a2a0c06f8a7110521424534853f06ee2e6480e828514f614ac6378a5281bf00d406f8c2105ae042c0fb81bd105a385a0fbc10b05ae06340dec03b02160b5c02a81bc81bf037c6b9810b05ae178c2eb80df00fa20b43fa825d0d0e344c34586750e261a2433d85a5093e09ec5eb85ed074e14ac24d82bf0bea07dc5cf8fa1023612f45a540df81be175c2f1810b04ba1a2c34387131a262f5c2d28263101617b42ca8f9e84c71a2c34387131a262f5c6ba83a70772202a06fcc210a2a170c2f182d7021617f406f807d04c62d3c4ff8a27211a046c36090430a561f92131c5f70bea0d8419f845e81bf0d7c226826301be0da2131d08d04c60d8224fc2d7021627e44dc84a1093e27da2fec2d702161fd224fc52307920d5c2168d9d1baa376c24f80bf10363aaa2f1c03b02160b5c46744fb932e42ba16bc4fb05ae00ec27d87e7049a22aa2eec1931a0913ee01a84fb09b6134426f88fb11ee236420182f511de2e6447944fb8a32136c26884df007600d42be810b0a8e13ea2bec4290a21151e26185118ff61fdc3f482f508061fcc65887ee89f700d4273c53911aa230c20182f5119232c446644c38b3a32fa23bc51f039e205220bc547084a109c40243cd885e1cca1c1c5790705006600c84c284c717dc13143ab882e14421cec6850bc5063e2d7818e872b092489141d38b42074a1b9c2c317910b762d79102807700ec08585c30466299c4aa908c85133aa47ae83f284f7344c2eb84770a2a289c4ff8ec513fe39bc5a7403ba092170c6bf80c70075098e19f842b21450906075907a847f12342908b5e841f053c131823a838714a40e1420d88520c620fac0e70b8107ae43f851d11d90456076811481c708cc273409f8b2e123c248857c80fb170c01dc03b021601f405780e3006a07840de84d109b607ac04f88a308060e7204fc59d0bb61a0c30985a5013e38da0f5c03503ee100c45f41bd8b3a176c34186130b4a22e445087f5013e4262071c0a9040501f603e84150c96080a03ec5a5006a1ffc2ce838703c238dc2ed852b0d1e184c34180e300f9027e1c3809e81c716943ff809f208a224a04fc1ed041a083c25e864080fb1b040fb403b837a01f401d809f034a023c0ac85fc813f023c0d289a9043e3f7c71b852b1b8210e442280e305ba023c0d289a90512027a01dc0a900fa06f401d81eb0b3207d442082391ee107d64d48fdf034a033c58e81f50b3e28045208a851cf219e20fac5db1b82207c3418439161a3974120407d807607d40f9859700fa059c73384b280fb06f413d808f0076165c57b807d0876095c2cb808f00fa149425a8e6306e63e647ef81a50bb6197c71b86830d8608fc38f872b101e201a11fc5970a4a12d40f5823e86e716844108b80847f06942ed8e370d0614ac7fc80d7032630a411f881e813f246c48688eb0756210a03ec257034a07a4645809f178a349403e87f9151509ee01d85970b320f3425a85e7198506f60de803b021627ac1198035211a17e41ca8db4837b00ec08581bd13d609ea1b4c5f509590bd628f853b18dd09ee0f080350ffe422c29c8673082a3d9441f41e1a256221c28e88f4837b042c01d858d0b32033c01a8b1d037a04641b081e109be21320f0c50909f607820dec5991079042e7738034813f07a46458817178a34946218967013e298a01dc1bd0076081407c827b1af20bd404788451fbe26a410f8257011e06942ee8dc10a5610e4071810b05bb0f9419f823c82170a841448cc70216041c1508119051233a416e8c0285eb095c04781a51f323b9c0f48c8b102e2f142ed86831a4a1caa13dc0f9040a00ec1018d79006a02c477380350bea16743ff81e10c121afc2d28e430b3a26f41b984db172a233a06bcd2b17d9027e035882a807708142e0827b013e035c01d40e3811e1ffc2fe403b83fe17042ea803b0216041c175836081af35e42e0827b040a095c773803505ea2f7c06580e2813f175406b86dd0c76027a17ac1e90a86322c5b48cc484f709ec10285c101f2423406583690ba618ec17a427b840a1704067827b06d300d4417427b8ba609ea17ac59b06d215b417a419b83362d7a13dc521091a09ea071cbcd01c521861e48d3c90b71ff447e806b111d21661289124908b223c4868945108a235a42bc0bd0196))) (q (ReplayFast.packedGroup 6 0x61464c816d0346326c1a38e9f0abe1502035c32f05160d1c48187ed00d621fc4aa88c7108e0baa25ac2b7065e1c1c1a38545096a138c4948905076e1b8c27b44a784e2328202bc2b71866325c253834700fa151427140298052015c07a8ca680af00a4078832b074e0bac02e402998da328c02b8029194d015e1958c9f02122fdc6508323187a32841c3839108aa32a2014cc6d0c26040c636832b193e017415b8bf70052015c30b8da3210e172202bc05717ed0cae082805d056e0b7c1708ca717ee32840778c6d071a0cac6518059202230cc3508b891a7e05142f4432b9942329c636838d1f1a0cac1a34105820a212402e4613871a3282301c30b186517265b98c78878336546d182ad00220382169c10317ed03f665580cb83ae327205ec30f00eb265c619405d820a329c03a805d193e18dc5fb82d3017a04640678075194e306454c40bd819e017403a8637193e329c5fb82d30e0e2eb406580bd02ce3a2c58b80fd172a23a45e68e9a80eb01d422a805d193e0e1c71585f10692329431b85c880eb170c65486031c5616dc2f880750c6e2fda03acca9194e01d422e8341194901d6653838700ba327c16983c101de1b1c63680751b46184a301cca700ba327c08180ef17ee31b4169838b11b901760218ca100ba0414653864119520e24301464180ba1152165c3910596237202ec105070e329c02e8bf71942033c76a8277194617f438a8c3280bb010c02e460391ba0b243014613a10e441c63c42f585ea0e342ca42f5801217f469f866519460ef422e8ca9002631e4077908718d900b6879802d061e0bd2195c54509ca328429e8cab04ce0cac33b460380ba2fda2fec2c900b117a68438c788bc70b241c6805980b21cd22eece1b18d90cee048833b00dd175e07d8c6c8b9f0c840e58caa8b9b0c3c34a45c997ee0b3c30b85c19b2a43cc65045bf871a03c4636459581de31b207fc0ff18d9162e5fb82cb1941161603881a303a232621ccc39918d916062cf85130cb115f60f48237197915e62f88e568ad308d472f455d8b6a17222a7c43501aa309211fc23f1489151e0a785e88a831404180444988923fe229fc1750db104f6035851d0bb6195409e4539839a416c11381cf103101b603689988a2320ec73844efa19e043474444e98bee11fc0e590ee89cf01b482a44c382ce095a137c9eb04dd05ce06781730b9912862f98d0e837b3b9c522804502f606f221dc3e7046e350a1b9c3d906e510ce11b8c46880316dc1ea85ce87ff3fcc6c942c582fe042a13fc5b51d9d08562f8856683eb10cc7b241738b323582066c2c5000d029e2928f2105fe029c06685690a4a3c8429e8300800f001c02940cd8a4a3c840e285d5019a10042ac8b42819b14940b984b1019a05ce2928f210941033605380cd0aba149479083010e0a3a846d585d50ab20ffc74d80451a4600747a5843b02e6215c70a41738142080410a823703e903362928f210602123483040a78a4a09fc24681730a4a09fc5228277014e347429290cb04fd029e292827f091a3b9c5228d2b04ee01140538f8f1e95029e1a1852504fe12345228ee7019a445c0bd8ec10b160b7c6958c07014e10342f290d8814f029c1d190d90be217021cbc8c316d61fa2055c59b1a7602ac603427f86023e3413f40cd948a3b9c0228277091a05cc22a827d019a0e5c7a541738bee4362066ca451a56149424684e7219a36745228525091a139c86685d307f6130c522848d0a4a14040b980cc89cf3b9c2468525067e14f440a90d9176a17e4036815a8987156c72744b59d36123c250c48d0601127e0268065064636da0b4ce41073d01b60b48ed9007a00dc03682b7039a073c0e884a10222127a250c1691db200dc02282eb00d905a6036816920a62914733902f024634aa24fcc9d17f23324625860319a101b624f85f700d9127e1a18a2080db0714829853d00d9117e2c085dd1c95116e29381e7037e3d1483a44138b421b121fec257029d0f6e2db85ce87870c7418486ea8653368c6ca83910652437475d43b987a638020e0c19903810eae47488c307fa23921becca1065232a2120cd5b008205ec0fc8f2482f305e41be8d3281d70a7414a80eb1ccd07e624785bf03f2090401140eb81d6351a0bcc529092205e425a437d8b2a3c1468540a588620f6c0528d0b052e0df21c9c5d30a423fda1c1c4390de10dde1c9873686eb1ce46c9436d887e3ce2182c56d06090d8e2bc836286d3275c277436387060eac20942f58d2631aa16bc5d50785066e2918f8921f63dbc14d85950336342a15fc5d3167d09ee2fa836084c7124c2a08f3c83ef054c06d41d385160db41ba418d885e3d3465b4125924a0cb445f40db893a049406d84db09a200d447988f711f6100c5cc88ee81bf07142b340db824a146426d84d109be063403e81d302fa05dc01a80db01be27ac34f884b17320d8a0e9c7ff01b50636092807d031a05dc0be80a90b8600d42e984db03a62f5c38886bd05a24234485849313d6304c137891883a700d42e1880b106206f64f5869e831b02bc0b380a909be00d428c84db09a2144403e8833024a191c87084db006a14642e18e71074e202c418840305ce2234485832f03a50496092803509b6134426f88fb11b20bd447b41258a32056426d84d109be036c01a85c301be0da417a88d504a2) (q (ReplayFast.packedGroup 6 0x4c00f812c8057329c0158bf719420b2439a80cb00562fdc6538ca105921cd430e86650c32198430b8d95009232a40128c67080e00b4695847b193e0e1c1b7827103160efc268815c805b00ac0248ca9080e2fdc6538ca1059202346528011025e401c229805d18d900ae6538025194200ac64f8075194a0b04028402b9942329c07b8c6d071a0094633836f057600b46508271004a319c1b7802b175a026c1c680a3016a3a14044866c816b0dbc015869d0d4219846c88665051e1c741de8421062604cc23140a3a032350480a40519942329c0128c67194a0044048812f026231e407b8c6d00ba3a94654845d00a101760128c6708b2014465484071d7e007c17f4051871a026c18f815106520d9c35986c721e20cf2027c08d00ad01266538bf7004a319c0138ca107120a3407e40458e4e31e2008c025194a0174008804f008a01245fb80a319360b6c2a980510ff623a40d08b71052a0402051c1c919390126012804918cd013e0128c67009e0126024809b01a1013e0278bf7004a319c024809b18da329437382d900df03ec6534049994a0094633802b017a329c037804917ee377c39a404f80ce028c0e281a68093329400880bd194e013c037802518ce00ac65080cd016a18e434d804919520e2422e83bc809309dc0098d2b060231e40248c9c819b329404880bd009e004413b8ca1063e033407a85490aa632ac0e58c9a81eb3294650831f017a329c0378091004a319c015904a819b329c22e83a91952004c63c80f70bb901be1608ca0809f02f46538011194a02440128c670056328c185806f0c4618d405a804f17ee033415b90ce819b0094633802b194a329c651830b012201bc3128699063a0ce41d48b871941013e16c804e817b043c5fb8ca501220094633802b00ce32846ef80cc802332940128c670056327c5a9872517ee188c31a8011059a02f2008cca5193e1c94311863516a62fdc0128c670056004405ecca701660094633809b01fd004639286230c6a02441b7871d0022173202ecca501220094633802b017a329c02e8c9f059a0dbc39285cd0c460044123405d817a329c2a28ca501220094633802b00ce3284160831f06760c2c651827701ea0fec009827d1a560c0463c837f02062fdc02e80cc820709dc02480a702d503d66528ca1063e329c16085451952117438d833d17ee1acc19480d181ee31b205ecca10a8a32940128c6700560c7c05e8c9f061e0ae419d40bd817a0b8c86740bd8a8a3294048802518ce00ac5fb8b53193e12fc39a804f0c2e187c185869919460024650831f067a116405e8ca9089e032e02e8c78817b0ca42eb40a397ee325c0d48c9a80732e2413b80d11c4900261c38009056e0b8c16f8ca117ee329439a831f0c2e365415980cb04cd00260049083194900260048bf70792028a004c38704ee328401c8091004a319c0158053063e185c6ca82ad0022175c0048d3f210e3aec63c80131951028e13b80a2807309dc1978ca1056e0b0425f8ca700723a8a051c0390545028663c8bf71cc21cd402ec6191a3e00946338131193a073c0e4805c80eb09dc01c82e11d7101c680a8fab0e39015e0878bf680870b3c6d483c2805316342504025994216540148ca3064600944cb8c330086327c18680f5194e0aec1c6872f0de61a841f68d3f210e015a014c025132e30cc0388ca5005203bc636807508da0df203ac02501ea329c0218c9f057600a422c838d0e5e1a8469f866b210e31e40518ebf19520544093844a80e303d46538043193e0aec012802908b20c7c05e809100e20ce45fb86b701e236cc8098c6c80af04ac63c404381ea329c0128029194201d46528b891866010c651810317ee17f41c48056808701d46528ca101ea329c6948bf7059203d403a8ca51a522fdc13b8f8d004a2e246198ca10086329c39a86170c3a368c332810506d60aa47738d230142028c6368c79071a421a082c0f5194e00a422c90810b2901d6650810900ea03d4197810305da3b5203ac0f5194e0b0418f8277194601d435b82d30052116404a81050c060ce203ac0f5194e0b040128db30c3640442df8bf70e6a01d2084c025027e09dc6518b8918660c2c08482d2827f0dac650810317ee03d465382c1020a0bd4619410981ea329c16c87350c3e1a64046802908b20ce41908cab0b0a173c64d4105804a265a07ac10917ee328408280f5194a12fc18f8071193e0de40388c9f012a0094014845917123b5461982770e6a328c30f830b21e903d60828ca1005204245fb8469195203d41e782cb18d904161f2802880e300940148459017a0b3c6d486ea804b00940a38c3280bb32641778c9a804b040c02e8c9f025e00a409f8c790b2a0534012846d08f232a465386270c7a366484283ed07de34ac651402597ee0094652406b829a1a42012c14d004a0b6c02787350616185c6518307210a0fb4695405d805201746538109025e2fdc5a98479194901762ca8613005201ac350805d194101ae69f9087027e31e202ed013202a329402bc46d1951013e39a808d148d00a60638997020a0d1c02e804f17ee32840848ca7019e03c4636838d0656327c1388029056e1bbc41883a31d4a31e484386430d4a0abc07e404f809e30cc08280290656327c02e82b7019e02c45d68057008212d424e84a300d601c40d088331db2) (ReplayFast.packedGroup 6 0x262d7843f001100ce1bb8d92805b158404b826080572f5c80e87110a5619ec22440278506208a012c5b91f49007600d80010476090200dc3d31f7a042c00d80011dce3e5414e8295004a0074447905509223c6c22981e3181a2e240e14025867e37fc176401d82163ef447e801b0362243421285a120aa3b9c4a18f99127e120400e8253013e1ff200ec53311fa143c5e581951181006e0858ee71f7a39ec00d8943128a23f44478591127e009425b85e71b7a243400e82f3174e1b24460824b082500760858fbd11fa009425b85e71b7a243421285a10966123c7738943128a164449f852d0036223c4ba8931066a184400e88d6804b3ef40858ee7128625142c8893f0a5a122400d888f11fa0a0c14e8299052a24342d08025004e1ff44a282a505e22dd409b8930804f0d7c0858ee712860ad42178bcd01ba302c08b88a903562302012c8fd084a0a0c4a189450912223c01382f310b62e9c37b86f50d1e1ac436f893102ae3adc46b401b9f7a042c7738e87212614a4141829d0532122c49f801b004a0e1485540279cf6250c4a288fd05e614b415584ec804b019c73d81931286251447e890d0b46109437a86b106320c6c17882f3066a2dd4498401b8a5242ba000c01b0002009414e8295020e39d2012c01b0002041c71a401d8966165c6bc40019f7a006c08580270c1a24fc00080251dce150c00e4027803625ac00d805b004e05bc0758190804f12cc7cd849103f20642012c01b1f2a415414e82e30b2e132c4e98bcc8037009400d8037106d009601282950036348a012ca4507a6006c01b8bcd1a462e144128303089a03dc1d140138466004a00ec4bd0b65006e08680370027007c00e90708023215c10040098b423702003c697011602da000c00101ee00046508bf7000e0b240374007804a319c0138011025e00240038ca3194209cc02c8083186636440a0804480230024000800719463284139802518ce03dc5fb80fb004e329c2fe82c9186640440418b890d42198464f86651ff60dbc1df8f4500a9002665083870022329c1c48ca908aa32840088ca7071232a40048001000e328c191845908da3294160805d000e328c0128c67004e02540218053193e187c34c833906162e24619401181f60002004c00101f600241c380250026005c008811480270e1c000801101da007400f84c4802300946ad400981ee00066508c6d001200041c6810f194d00060038ca3194231b4000801320220adc139832300120094633809b009a019464e811d192e00bc00882f70d5218140b081cf193100460eb80070021004e0038ca304e60c8c34e832705ee32740eb8011839e13aa004cc6d1942001c651802518ce2fdc01380090b16006c808400998da32841c38391071a32a470e8ca6800300946338c6d0136001c6518ca1064600046528009193e0c34619801317ee39840088ca908da3a9c018872f00371a843528d3f0c3e29cc8274013804a319c04d800719460c8c0198a351d92043c0978c79194e053415d838d0e3a0f04318400998da00046528ca1001230cc0098bf705c200ac6548151003500ae23683428037004c5fb810f194e0e340128c67000e328c82786430d4a0b1c8084013800e328c00d85e3194d00266368001194a001c6518ca1064600946338baf1712050463c814d0012326c6948bf7004e024c009801b194d004e164838d00a60f0430b4009971200fc0dd856280030094633809b000e328c6508273009a019418583091866327c01f8e251d9231e40a68009012a025c5fb8c9b021e06cc0dc8ca71932325c1c6800102c21c8a004c14d1942001c65180090c7e127a004c14d065e0094633800719463284191804d00ca413c1c68ca7021e2fdc25f802700a601ac30b4007804a319c0048c9f0062004c5d78007186600ac23c9083068e328415b82e5007232ac01690e28073156c2ab853d20063cfc180402da13e2fda015cca51942004c2eb831f002600ac01c8009193e00b45fb82cf0c2e368c30d8095008e3aec654846b089e31e4030814d1b6d00e60128c670136175a016c10f002500ae0048c9f002600ac30b82cf00ad00ae1c380090b82327a003c013021e00ac0338bf7011a2fdc1c38009193e004c0128c671942398400386171b2a368c397808906fa413c1cc402b80260024015810f014100ae02f8013004a319c07d8c6d01362994654815119420df41c8804f0c5d004675d83910c861a94397400980260094633803918660024650802b194a0044048813118f2043c5fb84bf000e185c07d8c6d06522994654402b8026006e16f9082802700ac619802d006601dc00d8ca9194e32840128c67002631e404e802b186604bc0388039193d00b600d80491951006e0128c67002631e404e802b1866329c0168c9f007a01ec03c8703025e006c5fb871d1b960bfc318808107da1ca201ec02518ce00b464f8031002631e404e8061005630cc0d08051003600cc01e830117ee325c2728047033232640b081970cc6129c3024051805a327c0128c67002631e404e802b1866329c03b812f0e3a18c4183814900a20c0c1f6811f010205343198c6d00bb03dc5fb40518a4609f401282bf08de066464e81d704d214042ec849904423dec12b402d805600e46194013805630cc0098ca9005a28d4024402d805605046194013880e)))) (q (q (ReplayFast.packedGroup 6 0x170c2ce828b116609242ed8ced0d060c441db89871a0e367c59a406d8b52304c1d68bdc805f00d426880cb013a01b4017828b120d00be3838fc511461d7c2d289070a320edc3d58bd70e221c3c37486bd0ce2074c1b8802f0b060d4c1a88d4504223a0c0af8274813b086c06d406d83ee01b404e8a5d12ba26fc0118a59076e2f5c3878d131ad239bc21c8a5b04f2134452f409d81b6086c061806d019a21f404e84d115b5027604e84d113bd02761db8bd70e1e344c06d80350bfe35a4737852b0872126c0688249143e0634039817d013903461db8f06819b00d4065c403017d030e01a80c30806136c57a40c389a22bc2036c0db00da068424e85c3000a137c08c80bd81aa0f7c2fd406d8342036c01a80bd09b6009429d899900da07348968fb8817f136c01240bd83ee02f4383851b093a030a05ec24f0a6902e60678e451ab2056a056c16700470d5c834864b00460a4c1ab90f706f5008e05c829306ae43dc0568d3b0046039c5b040ad9ab20f1405e80e7017e38540568eec817b0a4c1ab90f71a5902e61e283570bbe161c2c785930dda356427d814f0392143205bc2ff0a0902d646b87fd10b224c2052c3a919c501c61258070814321f40ed88c480d70ebc11140398be200e201bc59f0e1500ce01c8bed0bf2095c0534025806e24bc01287fb014623a401980b1019e242c47d83b508462cc41428b7e806701ac4a28237006e24bc05088d5004a1fec1288423014623a41038d610b1a05cc48585a1076a00ca012c06b128a009406a8237040216644284033814623a401b833711f624bc12f8e0b111a05fc41d4025814200940358945046e028c4748037125e242c1da8257006633341ea891881470094453806b128a00dc49782371f7a24646ae890b08ca09ac09287fa814301ac2c48944804b01ac4a2822f11aa028448c806b128a0f5403580251289028601b892f1df61fec128825d1e1a1a1a035c06b123200dc5cc892e80d701ac46a8167046607dc49b810b02f6060c8388295104501ae01b892f00d60e9c05c83bb1ace0d5c01580db104e24da035cb21117d00de0ac815511aa1fec01b89450b3a036c49b810b058a05d40bd8183111a0294485806b01b223ea01bc037117d020e29d8082813f139401a409d8a46070204bc29902f1025621a8854811b093c046409389d208f2048c3b1031d023628b8bbe80cf060c41b4037806e24940aa87fb0236107411b8e531f86246201bc1550ff608e448584270b42056446a82510876251406d8937021605fc446806b103a3492015c02b046e00ac025803711d2238c0b388c3099e23942da85130122015425088ad0e0e010e12486f8806f059c01b802b115a010c7df83fd00cd010e0b388c30492012c47188d90a32010c0ba809111b6388c212822d0bb6197438488e70d061cc428f845e80cf17c488082370795010e04688e9009600dc01581671186238c04888d90a32019c04988e7012a419c293887b049e388402140958096238c46c85190126239c015808d11d2077c6c68042812700ac04688e9006e3fac44a85b102ce230c04885d30a3e368483388e111be024c74c408d80563fac44a81671186012c47180910a26023443d88d900ce0254291872d1159025602588e30a2622542d8816711860244473852f1c6e024e12488ac811b059c4618091172a2364033c0370056109421088db11c20f6458a404b805608dc025802b20e607fa025c0370096059c461817f10f6093c015808d11b6024446c84250a3a176c347809300ce4352049c5f10dc2172a048c0370056167c2d088e311b6023611b83f0806f023444a80371fd600aa046c16711861fa404888e1005616c404988db012a23742db83c706ae02341cb906510b210e4345857702d102563f4809102ce230c3248b6a8127059c46187e90122238421185a1197e02360b388c30fd2094401b802b011a23a41d585131e26238a046c8d90a1e1464046409180560f9c2f98037046e3f42046c8e71736238a029cef70326116a025c237005500de0158237006e236c02585090056047411d808d0802014a046c02b08e6350a029c8dd1aba238201bc167118600ac11b80371f6e237447083ff1159012e0b3802b0096236c11b802b1f6e056a025c16711861fa421385a1197d010e13f88e48057010c475800511d600ac0ba810b023100ae475804b11d623642ce82c5091a148443d80051046225414180770fd2059c46188eb058a21ec1278521091a22b401583a70586014a045c27b0959022608d90bd1b85020e24985f10a3e418c2b34081892616d42668ff880f3009c03bc60103020a9203ac2490bb61a0c1ca8f7f1b86111c2c181651a36181a038c5170cbd01be28f848d09ce1ad411f406b834220740ed81a1191623ec212859d0e19019e4748c75118500f6129803c80bb13ec351405b8b42349202cc2371ffd00561a0801480af08dc3774055846e05ca029cdab0c89014641c885e809f00fc1a2404d890a1c22024c48d1f59011e14c8822808b074406b4043806a23aa01fc5250bee00fc23c8d38807f14942fb803f08da119c2b78565064a156201fc525008614942fb847d007e075c1928566808717dc2748564807f14942fb84750a8d00f6214851d0c1100e628f80df1ff1006e33388e48003006c0bd80011cce0baa01bc3c707b5) (q (ReplayFast.packedGroup 6 0xe439f84290a1e1d8c061806500be018c278852f005e1bd43ce86b10be610ac1ad8bcf06323a543cc832f06661e9c3cf85af08fe12141c1407380c2018c6e140398ec602740aa8073045601cc01c806100ca017c627807f191101ce01c825700c2019402f8c8d0282315201cc07300c200e421c80c1011a1da43c2877904962e7c6e98d68811b030412b80bb00723a9421c807300c2019402f806301961d346e1901b0cfe1a042bd85b1185e18ac36583f9036e02343be90670f05032e0308063019a1d9a060c0bb00723a942dc8b8f00c2017c7d480c1045607c47f58c2d0ada348c6b540bb80723a9403080630176095c63f40bb80c2018c1188c7c810f2ec43b5408589e615cc2ed407f828a3ea201cc039010a051403f8fa9046e095c0318cb4810b01fc02f80631876021c12b407f807201cc02f8d87039a07440e7807f05fa10240b885b50ebe021462e8c350982314a042c073028a034203fc1d1039a01fc2638caf0ebd01fe06b807e810714c43af407f89fa02ec065807f00e602140e780e901da152404283d5010503b602f80e908ba3162074c05f18ad032e0a0803880ff00e40a08039019601cc03f81d100be03a4631845d07aa3192074c03900e613e407440cb80e613e403f8141019603a66c381431b620d1a065c1d11b0e017c0a18db10106071479b4083887e1f2a01cc08303a201cc04180391de6067a01cc08300c2018c27c84fd01962e8c64a803901ae324405d9063190e153407a87a30f2610bc6f2901b0b5e1f2a06bc4fd068e17c486c40cb810613e406581c5042a0d1a065c08309fa13e403080cb1742324c01c80bb01ae418c2a58c84817717c4535403980e602142f880390175032e04184fd00e603a4065808500721f542cf80ba8197032c53580d781ea10fc21780d681d317942f88085019603d421f80d79bca1f2a065c3350ed61e5402f806301950216030805f00c6035a041c0830109035e3ce88b70ee21f646e18bbd01190216042806300c2320c03980d7068e07a46408c7b0a9a009206bc51f20ce126205dc06100be018c3ce84af116e1dc43ea8dc30a3619fc341862b0bb6023420a8db50fb1021683e80731df1020e030806303ae31fa03fc06100be018c3ce88b70ee23bc46e185ad0cfe1d7c3158083011a1f62039c07300fe017c032806301ad01fe05d807320fa017c0318b7b00fe02140e482571c12182c2dc8304810b01cc04240bb817601fc03980f70b6e16e412b80ed1b0603a207bc07f039e03b47048ed105fa174c88e40ed80e6018402f8c2e81d3017c62d8c53184e0e443e3843d0f8902ee03f8452810f017c03182311871021602f8063187501fe039806100be018c03f8c2b039e30ba03fc5d5085e42cc03f8087017601cc032805f00c6021406bcc3f039e315205dc70700c2018c3da88b712061f6428a82491b86168439040858baa10bc859808501ad021e3d180bb0f3902160398085010e066462240878a46017c03184930ebe021c0df8a431882071c2608c30810f124c3af806500be13f463084bb18bd021629181d1039606fa03fc35910a101ce039852720ce05045c785f122021c1c03a80e70d7601fc3d9879b0f1a1ef412485a10cb2143c28c87d11af61f3a03fc5f100c201945f0843d0d961cdc03f87971ad20d3c66c877880ff01840328be10d961cdc36b8683087a018c6e18d690f121e2c3bb8d5f0b7235c43c3407580c20194031879d0f9a22dc4818e7f1b8501ce0d0807f010a021c030806500c601cc07480ed0f3a1ed43e688b70a2a106c6e180750d0215d45db40ed80c2019402f806301ce1aac07640e981ea1f62039c14100e60d1c07b87bb01d223a419880fa81d30504039842f068e03dc3d1806100c61e4c6e186830e72364c3e58de507a210e46b48783046203a415840fb868e018403180fa81ef018403180bb01ee03ee64081cf191d03de030806500c60cd43c48dc30cfe1a0c364873909e2364c78187b90f62098c3af40bb80c2018c3ca878517621aac6e28efb17261de2039c14100e61ed43ec8515085e03dc3ce8b8f00c2019403188b71b8619fc34186c90e7213c478187d70ebe0bec24980fb079a02ec21c90351ad21dfa07dc523033903de3ce806100ca2e74208840f06b210e43838395116d03b65e887950f1203b43d940f580c2019403187a30f261f4c076cd511b85039e03080631b8a039c3cd8dc30f19039e366806100ca2f8206bc0e71d4a0184031840901ea03b406b87a30f263c546e187cb0d060dd207ac0e706621084030806500be018c07687a30fbe1e4c2878dc3062e1ac434040ed80c2019402f806317a21aac6e2802f01d71e446e187a081cf018403280630f2a1eec3dc84f10dee037e34180dd9b861e2206bc7a90f4a1eb401788e881a3414c0cf81f3040903363b285b12035032e0468fc91d6d030e32d8b8e817b0934121409d8b121d8a036ce3b09e100be032805f00c62f445f484f0801b003424e8a90801b07dc017809d017a003406189c10e1e344c6c980bd018602740fb8a5d00da240a05ec035017a036a061c1f7005e232404ec0db013a00d405ec19b017a036a04ec02f013a0da44778eb50e221af4383859d115e092432e84a3196623b204ec4db09a21c1c2ce8519013a01b448188130e22197412488b0813b23fc28c8707006a) (ReplayFast.packedGroup 6 0x399c140400b805e1d3a003c74f0e22001c005800f005f07dc001400f8cf6000c3c7800f000a1e02005c0030e221c4c0028003058a1b3c33d866900061674030806500161e4c3b385f90a4a00fc45b8be10f1a1ad439e803d0f11002e001810b02ea002c00787648017018402f8063049609140d781ed0a3a1dea003c74f000e1c4400181f70cf6002c3c0878f001f01840318b928017000c16287111b16019403184f10ec20184132800303ee003c3b9800b0ede1dac03280610e221b3c5c6876d0d5a2ec46f4877080171c44356800a801f000c0fb87110d5a19a4032805f00c6145c0078175035e1d74129873b07261d645e88750801f00ec001400b82c6021c3b84007800a000e005809d001e1de4001876900c2001c3268dc5207e1e12003c06d013a000c005876904a6018402f802f0f3a001c05880cf0276109c3cb4007800e1d8a017c09d00161d8c007877900da000c3b4825300c61e1477b832d0d061e6c39c8d931ad21e6421c85b706be00a61ea839a801f01b404e800300161da4129876300c2017c688879d084604e4005809d0ec610cc3cb85a10ca601b4688879d084608c400187690f0a01c46f387a2801701b4128876300c2017c0058bab027204d43ac841d084e02c43ab8dcd0ea5002e329868d20ca01b2003c23700523582001c02f0006001c01c800b12061f3420e809d0f3a1d8c030806500c60f8445b8dc301123f0c33e834b0af6160c3e38675203616dc6be8439073e38fc3bf400b813a0dac03a40038072001c04e806100ca002c01f80030f361e8c20e800f171a1b2c39b90331e061d7a007c03f013a1e8c003879b0ec617cc0308797010a0f64109855d0105000e3b18003001600e4030806500be018c128800f083a01fc04b8dc301121a041a58653027602c48738752812f1d8c2f982bf08621e2a03fc00f083a094401f809d00c2019403185a1171a0d3c36b86cd01121a0c3c491290175003e00387568017000c01c800700161f3c04e80070f3609443b185f3057e10c43d980c10f79002e00187630be600e40328063083a002c007807f012e0afc21887bf069e02243c7409784a21074030805f011a195409c407f813a0184032805f0f3e021428c8b8d051602f4369400f883a1d8c2f9809d00c2019402f8d850da61abc15f8431001e1e7c6c78796801f01840328d850d961cdc2228355083a018c0448d691a221dda005c00f00c2018c00580df0dad002e0308065171a1d8c2f982bf08621eba001c039000e0184032806300161bd436580c3000601fc20e8b8d1b0a02141288d271dfa143c3db40858ec617cc04e8797010a1e6203fc007013a0194031879b0f9e094477e84290f65000e003803900161bd436580c30d621bdc32a86c9013a00fc03f879b0fa6000c3d9407f807e001c01c87630be6002c37a86cb01861bdc34186b9013a0184032841d171a36141fb857500fe10c41ec809701e6157446e80bb09ae1d7a03fc7970f860944285865880171d8c2f9800700c20194031800b018613c427a807f0ebe00fc2ae87d307b22e343e140c380c201943e8841d171a36141fa87c101921f2203fc06100ca018c5d984f50f9e1d7c5c685b51a9a1efa005c76300ca018c365800b00fe13c427a81ad04fe1d7a03fc007013a1e843e887db04a210742cf865f0a321ee2005c6d70d060274030806301d6019403184f5001500e601c802f0e8e01fc3b185f3000e00e43a2806100ca2e346c287410e86021621880f2805f001c01c806100ca00bc3a28be100ff1b5c3418084805f0274017824d04a21e12017c423000e1d8c04e806100ca017c017879b17c21b5c32a813b01623ea43bc832d0f0900be04e80071756039c326400780fe027400387a3005e00e439f87951762145435586af1b8a1e14211806100c6093412285770cad001e04e803900fe1cfc00385230ec617c475087970f2a1e1412680c120161e7a060c06500be14641458413017b1abc106407f805e0184031806d04a2108c5d5864d0caa37146e18789011a1e3c017800700c2018c0368bab0c9a37146e1807f20161e4a046c59f101101fe0308063005e01b45d5864d1b8a370c32886af00ca017c5e8878880db00e439d402f800e148c3b1803901861d642f990be800f02740308063000e00bc03687910f421f7c6e186810ca62eac22b87d680db001c017809d00c2018c03680bb011a01fc05e878480ff108c03080631b8601fc28787888177018403187931b861e8a046c06100c602346e184570f39023622b88b680db001c017806500c619fc34086c90ca62ecc27a875f013a40cc3cf87dd1756115c3ea402f80720194031874b010a19fc3648bb309ea1d24005d0330ebd001e01c806500c6001c005874b00da0212005c06100ca018c211800b1756194432686c91b8a13c46e187908017027403287850f42093417c400780ca018c00384f10dee1bd436486550d061ac40058085000600ba042c039013a0184031873d1b861cfa005c00b001f02743ca400b80ca018c27886f70d06018406e4007813a1d8c01c806100c61d2c3c887a10fae370c33f86830d5e1ce4781875f1fb61eb43dc806500be10a47fe40038a16003c005800300c2019402f806304a210a41068413179e3bf409d8333000e0a4203fc06500c609445d586510caa1b24042402f813a))) (q (q (ReplayFast.packedGroup 6 0x1484162804510f21354030801b1ce6055420b828300b90116019803f014603144118517021605d401a848d0a420b14019859d0506011410187ff0cba1a2403a80770fce044c12d40758b3a23140508d2480db042c002807f006a05ec0c182c500661674466888500ea2e54036802480ff00cc009807f021605ec733882280ff00340ac892880f3060c0854075882a0264383406988160052006c0bf01b63bec01a81f50019011614a848d0a42348c091804480cb24a45cc891280bb16745ca80610c1a01741628f8710fd0186162888880bb16745ca82c511010066010801880b3035460a8b151fa617ec30a83a10df500f60f8862d2092089c0c48f5e806700d401e802b09c200cc012400f8b32003a01ec0350b86022a01cc5f903ce149c14486b5002900be813859a803714840ea8064802b006c00a88ca8037059c01e8fbd007a006c00a83e31bda232a00dc015007a114400d8a6d14ea10fc00b823707d20294463401b9f4e00f200ac25900ba00f401c8257046e016400a891f003601840bf802f1979005601c8efb113a0964104803d04ae01a400a802f0af900564788069007a00e403a8421084a01fc480849d01aa153c03c8615005608dc1ec801480ff00f401c83b3168e0dcc03cc0d507ba02541ae8fd280eb01a401e85b10072009403a890f099e1374490802b0b6a3f6448e910b066a37d41d480d3120101d601e8069004a13747de802a80d300e401e80690b1a37ba034cecf0079012e26b802a807b00f44938039006a01d403481a10096247a034c07900ea01a448f407980ea249c01a803d0072012c4ca4075807a249c02e80350a3e174c01c8bef001900f649380751196009403c859d058a220c5ca803d1006240203cc025124e136c48f407580ea07dc493406f8bf201ba03ac075123e249c24685211046059c14a8045808a02da03ac035124d01a6162892680c720046f88d9280971234025405d9df600e202dc333005500f62708047005500e601e805d1f4e016c01e805d0fe201d403480390b3e3f6c03188cb1106247428d8858807300e44fb406980b6247c2cf807f0fe2018c02e803d00d2232c20c8921110601e428d85f11c4221646928923123a076419f866e80ff005c02e407580ba3a0401e406380b6018c48f4039897215a401c8a7720ca43fc5b58687165a10e468983d11c261bfa031c06300ea0094267892080f3167c05184ff124101d602e803d00f201d411b8b9080f308d44aa407580ba01d400b843680eb149c38083fd1b61018e02e803d1fb60d8c478805d00d20234347806320ca1fc2031c569119501760318926807b018c49382370056017426e80250af200f202ec05b123d00be017892480b7016c294817f00b9016e031892700f201d47d38025119600bc03c839d00fe01a404089790a2e016a040c02f00f201a428a805b873a016c480407f9dca2b54214884e80f301d4031802500f2249a03ec257178901e60b3802f00ea001c015881d11e2227419985b10aaa14ac297853112460204490407580c6006c4934063843201a406d8079123e1fc4012806300e901e603e817500fe167401a80db0a3e247c3f8888311e2123403c4083850601da03fc2c501b6247a03ac2c51106042c0ba859d01b223c2034c7f1049a22d202bd04900d205fc02b40698a120954113905b0c5a01a4515881880d3293c31d40578a72116c5b1400380d22dac01a800300d241942d586871f661a2c3898d0d0d1201a406d85c30b3a015c03a851f0bea0d846378af916b2202c85390ff1346008c59d407588720e9c2e1908d0dfe01d202bc68f04a2167402b88f480eb24644b78187088a08e45a7406981b61fd2001c4b90b86423400180350a3e12e406d85c306c21fd4637852b04a2136401584b90b56170c74881d9211a147c31440038b56036c3fa8251150e3dac83286890d161a1c32786751a2617b425e85371ac6082c7d081ef0716054449483b7087a000c070863d1b3204845d48f6700d219b2039c129000d01c6127816711ad01960e6909680c7152c2a8886280670b142fa803280af14546bb404b89ce08fa019c007006a2914141810b02ea012c295803280971674246803f0036052c292804b00ae21d43f18077112d015e50785fe8037019429285f10c423c4c69c832f0396015c1f0906d00c63e040e4803f00560af437e8283003501b612b80a7205d01962f88525007e08dc2e8903880371b6c00d4063823a13ba027c5151c85000e001862e8083000c0ee4007805608a40208063000e0a9c2e28e77019e0d2438085eb07d5010673b8063000e0a9c2e28d1104762d540208471009e00fc29385570312131c1b0404f9a22018c00385c5009e12b2031c229000e35f40da82a1009f013c1a140118b2e1254008406198a207a202fc055080a05dc838405582fa3862024c2e9021e0b9a00bc055019e3772009c017002500f6269892080732d2c7ed8b44805f3ec4441400f9586342a005c0ad0171001e08e857080071d3400180070d124112003c74d0cf601cc001c74f000607dc3ae800f004a00fc0058007000601943ab875917ae1b4401a83bb0ea60124015400f8e9e000c003800f0b8e13543af8003006a07dc0b3875d037a011c3aa83ad0ea5003e2d280028017000c01a800b0e9e059c001875d021612340bd81830026) (ReplayFast.packedGroup 6 0x1b400e80030b3e1be2004c1550011004e04a806a801f000406a8019001e3f4c1d3800b00c222dc0098045012a0b72006c0010796044402c4009800a021403f80650012000c2cf800100163cc401a400980020034002808500fe000c2cf80651afa3c3c004401d800a00b200dc06d000a020c000800b006a0194001859f000a0004798800d019e2c740484013916e1084022401180ca0004005806b00a239b2004c0010016024c023400581520006009802f02ce089c0008005002201dc00d801f003a00d40048159008d0006017801320b602c482481f10c5a089c002801100ee0004025801b000641dc0c284cf02da17ac0478159007a16f4078821d0476085c1a5801f10622f6a009c027000200ec002801100ee012c00980030b02371401b87310042023c2d88f231dee378429581930c1e124c28382f1043e000c00880050066007c02781e50071004e010808f005e00042a2816713d608cc009815903fe05ec73383470091008600085310b5a00ec0258005003600cc00f824b0b4238da008c153005d00160178167000a038c00140058002133c0478005005e059c11983d30022017c04c8021009a03c453381fd1f8e083c286404d805e08cc1364021804208cc02a904d04dd001601c801f005e00d4002800302b2018c023400581ca00ba000c025003601340388001000a081c058801f008e20c40378034800b0094026802f02ce0b44002808702f6060c8384087804a013403880010e0e00bc168801b043e00cc023803506da092c01d4001805e059c00983d3000200bc0b383d3010e35fc6bc80ef1899021e01782d102a601dc0018175010e165c0178a5708ee183c00f822d0071021e01782d102a601dc10f82010162013c0198087007101c60ac802e809b08cc017404b8072109400f402f803e168400d802d00721094021803a8037006c01c851d0065008e00185190071006e01c85190a1e0294001400b8792002a00bc04d0c1d002e0118017005e000c01c80971afa009c25685b10116183c005803300e2167c6b3804f216239a439885ef065e006c046402f815a033c43084ab052e0a7c51885e1014e008c00b83570096023c2dd802e815b033c51885e7079212c40fd89d4814f0f2401180cf1c8a14942548cfe804704a406780a7002e0f146b38023015a02a404140ad815a05d486083a101f102b61e28d67002e000c0478483004601b41ab80ad050641a2056c0650e11029e1e28cff0bc234f414d8357044a391a052cd7b0c1d027e006809f06fd012e025802480570ebc01540a387da114a00ac40d002902862178014813f10b400a409d8baa005202cc2c300b1004624b8010813316ec6114087885204f2037c41f0699002620f800880cb021c037823900c9025e143802a812b0cc40154093804e169c01a406b80d600aa001c003127101c600180708123000c05a405180060142047c003127d023600190368113000c42d408780062102042c0030a05020e001856a8103000c40b407f8006132203cc00305a901de00181a480eb000c645406f8006023a036c0031351019e0018f7c80cb000c7b84061800628ca02ec00314fd015e0018ae480a7000c531404f80061ff2023c003126101160018a288083000c415403b8006230201cc00311f900d6001891a8067000c447402d8006235a013c0031151007e001890c803710e4049400d86b20052002c01f00ce20ca001c003000a011c0194003800a000c22c800d015202e40324005800611640068707000a006c3fa88b9120a000c1db85a50b8e1c6434787170daa1c3c689800d0eb623d40138545006a39c428e81e10072233c6ba8dd7005a11042218040806b000c2d285c70e1e344c00682490496233c01c8886804f003447a80030b4a171c38b86d50066028c02783350eea2c8412584d507e610e421f88cf110e24cc00a8913007605dc2dd8f4d06be05f41e683a507360b5c1dc401b8006116438382c5006a22c443b83b7008a006c0134045806a000c45882c510ee0014029824f11560d944598033008a028c26a85911175011645782c5021600cc001806700de048c02b88bc806b001402982c5021600cc00180350492092c43f887906ca220443e8045004a019c03781231116015e4ce8014808b13542c88060806b042c1628033000611643838057006a07ac03383b70246443400a40358b4a167432e80350e62011202bc2c500061164383881d1ce200d435381bd1069014e162800308b21c1c3f680af0fc20edc013851d0fd50016006812f000a02bc12682c51171001600184590e0e003400288b911620b141db8e7110ee006e28e88ae800b04bc00184590e0e0034002802500360edc02e8bd71ce21c4438c867b0d1e411446781e100ae014c450405d80060014012801b076e2f5c38c868f208a000c1db8bd70e1e344c2d284590e0e009c019810b058a01e40bd83d7008a004c18a4045a05e029c0e784870bd9006e006859d120a149408582c502ea21fc04f88ed121212340418a44800b000c006801b000a2414048859111fd00162a2800308b21c1c1db851100060edc2a284590e0e0014013c02719d9006e00184590e0e003426a8933120e01842d283b70afd001628a800d11ea0b1440e4003801a001403f801b119e24a445081550005006e03f806d006600fc05180c5006a)) (q (ReplayFast.packedGroup 4 0xa2001c001000a028c0058ccf0802000a005c2570013162400040079d02001a002cdf90001000e222843d122100060008003070200cc0078001019e000c004803f001600140338111013d00160018001001601cc7ef85ef0e721cdc34786d50006002401f800d000a020c03280010252002c12e805d0dca1182007c039001a00040018073000a095c5e98009007e14740484009806600e40068089010200140f48075001a020c0328009001e34940204009801200140f48075001a0004001800f0a7e0362007c07b16f9002600780810506001403a80090049003e0018001000a07a403a807300f900260068005010601940048d2500a500260068065000a020c00080030252016c0448e6c8007000c006801b0007008c00e80030b3e00140048065010a1be2004c00101a60004005800900ca006400780570b5e00ac1c7400f80320024032801f000a0074001859f0002002c28c8097002202142ed86590026005c38486831a260184291845e80130024023800d0072000c28c800e803f00e40048047003e000c252800d001f10840018009003a167c021800e803f000c252859f000a000400580650032021400980348033002402340118006025c002808300da167c04a8010801300242fb8001086200140038257029e3acc006806500f2) (ReplayFast.packedGroup 2 0x208dc00080070002000c2618fa704ad000e004800502b600040028003199e100422a4003800237bc2cb858d0b32000c0508fff013a10e403480150156331c0638c69006210e4097800b1c0231c404d80b31b22332431e8eba801700046f7858d0b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24741 : (runProg 6 (evenMask 217) (s24741,get4 s24741 0) p24741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4924,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5497,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2330,(R Z6844 u28 28),Z2330,Z2330⟩,Z3318⟩,⟨⟨(R u7 Z304 7),(R (R Z5064 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1706 u99 99),Z5638,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2507,Z7338,Z2507,Z2507⟩,Z3595⟩,⟨⟨(R u76 Z582 76),(R (R Z5149 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R Z5743 u102 102),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,Z2767,Z3829⟩,⟨⟨Z909,(R Z5264 u102 102),Z909,Z909⟩,⟨(R Z2186 u122 122),(R Z6065 u31 31),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2946 57),Z4347⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4979,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1391,(R (R Z5535 u93 93) u102 102),Z1391,Z1391⟩,⟨(R u62 Z2362 62),Z6898,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),(R (R Z5096 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1759 u102 102),Z5667,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2563 52),(R (R Z7590 u28 28) u99 99),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3647⟩,⟨⟨Z625,(R (R Z5167 u20 20) u84 84),Z625,Z625⟩,⟨(R u7 Z1987 7),Z5772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2803 126),Z3874⟩,⟨⟨Z1076,Z5296,Z1076,Z1076⟩,⟨(R Z2239 u99 99),Z6273,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u62 (R u57 Z2971 57) 62),Z4455⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5004 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5575 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2409 63),Z6981,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3427⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1823,Z5694,Z1823,Z1823⟩,⟨Z2632,(R (R Z7698 u31 31) u99 99),Z2632,Z2632⟩,Z3712⟩,⟨⟨(R u80 Z680 80),(R (R Z5187 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5812,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R u87 Z2864 87),Z4083⟩,⟨⟨(R Z1127 u94 94),Z5434,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2267 u12 12),Z6484,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z3069 u127 127),Z4575⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5029,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5604 u102 102),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7026,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3519⟩,⟨⟨(R Z515 u12 12),(R (R Z5131 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1857,(R Z5715 u102 102),Z1857,Z1857⟩,⟨(R u52 Z2683 52),(R Z7759 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3759⟩,⟨⟨(R u1 Z817 1),Z5240,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2920,(R (R Z4175 u20 20) u84 84)⟩,⟨⟨(R u87 Z1210 87),(R Z5462 u102 102),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u76 Z2284 76),(R Z6592 u31 31),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3198 126),(R (R Z4904 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4931,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,(R Z5514 u93 93),Z1341,Z1341⟩,⟨Z2339,(R Z6855 u31 31),Z2339,Z2339⟩,Z3323⟩,⟨⟨(R u7 Z315 7),(R (R Z5068 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1726,Z5648,Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z7356 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R u76 Z587 76),(R (R Z5153 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1925,(R Z5750 u102 102),Z1925,Z1925⟩,Z2772,Z3837⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5270,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2194,(R Z6136 u31 31),Z2194,Z2194⟩,(R u121 Z2955 121),(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4985,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5540 u93 93) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2368 62),Z6916,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3384⟩,⟨⟨(R u65 Z427 65),(R (R Z5100 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1763 u102 102),Z5674,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2585,(R Z7594 u28 28),Z2585,Z2585⟩,Z3665⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5172 u20 20) u84 84),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1995 7),Z5786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2816 126),Z3878⟩,⟨⟨Z1088,Z5301,Z1088,Z1088⟩,⟨Z2243,Z6404,Z2243,Z2243⟩,(R u57 Z3021 57),Z4487⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5009 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1504 62),(R Z5587 u102 102),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2417 63),Z6991,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3445⟩,⟨⟨(R u76 Z479 76),(R (R Z5118 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1827,Z5699,Z1827,Z1827⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R (R Z7734 u28 28) u31 31) u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3729⟩,⟨⟨(R u80 Z693 80),Z5209,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5821,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u52 Z2884 52),Z4099⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5443 u102 102),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u76 Z2272 76),(R Z6508 u99 99),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R Z3118 u116 116) u122 122),Z4607⟩⟩,⟨⟨⟨Z258,Z5036,Z258,Z258⟩,⟨(R u80 Z1642 80),Z5611,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2485,(R (R Z7128 u28 28) u31 31),Z2485,Z2485⟩,Z3528⟩,⟨⟨(R u76 Z529 76),(R (R Z5135 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5726 u102 102),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2732,(R Z7772 u31 31),Z2732,Z2732⟩,Z3776⟩,⟨⟨(R u65 Z843 65),(R Z5247 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2131,Z5864,Z2131,Z2131⟩,(R Z2927 u116 116),Z4203⟩,⟨⟨(R (R Z1234 u72 72) u84 84),Z5468,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u76 Z2288 76),(R Z6652 u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z4909 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4960,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1365 u28 28),(R Z5522 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2346,Z6884,Z2346,Z2346⟩,Z3335⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1736,(R Z5655 u102 102),Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z7389,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5158 u20 20) u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1939,Z5757,Z1939,Z1939⟩,(R u62 Z2781 62),Z3859⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5283,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2207,Z6248,Z2207,Z2207⟩,(R u121 Z2959 121),(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4993,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z1430 76),(R Z5552 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),Z6959,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3412⟩,⟨⟨Z440,(R (R (R Z5105 u20 20) u84 84) u93 93),Z440,Z440⟩,⟨Z1789,Z5681,Z1789,Z1789⟩,⟨(R (R Z2608 u116 116) u122 122),Z7627,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3677⟩,⟨⟨Z657,(R (R Z5176 u20 20) u84 84),Z657,Z657⟩,⟨Z2041,Z5794,Z2041,Z2041⟩,(R u63 Z2830 63),Z3882⟩,⟨⟨Z1102,Z5308,Z1102,Z1102⟩,⟨Z2248,(R Z6416 u31 31),Z2248,Z2248⟩,(R u63 (R u57 Z3031 57) 63),(R Z4519 u102 102)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5014,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u62 Z1516 62),Z5591,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6996 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3455⟩,⟨⟨(R u90 Z483 90),(R (R Z5122 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u52 Z1832 52),Z5705,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2668 52),(R (R Z7740 u28 28) u31 31),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3737⟩,⟨⟨(R u7 Z723 7),(R Z5222 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2091 57),Z5826,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u52 Z2891 52),(R (R (R Z4147 u20 20) u84 84) u102 102)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5447,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2276,Z6532,Z2276,Z2276⟩,(R (R Z3123 u116 116) u122 122),Z4635⟩⟩,⟨⟨⟨Z270,Z5044,Z270,Z270⟩,⟨(R u1 Z1663 1),Z5619,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R (R Z7248 u28 28) u31 31),Z2491,Z2491⟩,Z3572⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1871,(R Z5733 u102 102),Z1871,Z1871⟩,⟨(R Z2743 u61 61),(R Z7783 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3803⟩,⟨⟨(R u65 Z854 65),Z5254,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2157,Z5956,Z2157,Z2157⟩,(R u57 Z2933 57),Z4227⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5475,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u61 61),Z6672,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u126 Z3301 126),(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4971 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1386,(R Z5526 u93 93),Z1386,Z1386⟩,⟨(R u62 Z2354 62),(R Z6892 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3352⟩,⟨⟨Z387,(R (R Z5092 u20 20) u84 84),Z387,Z387⟩,⟨Z1752,Z5663,Z1752,Z1752⟩,⟨(R u121 Z2550 121),(R Z7568 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩,⟨⟨Z605,(R (R Z5162 u20 20) u84 84),Z605,Z605⟩,⟨Z1949,Z5765,Z1949,Z1949⟩,(R u62 Z2789 62),Z3864⟩,⟨⟨(R u87 Z1053 87),Z5290,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2222,Z6264,Z2222,Z2222⟩,(R u121 Z2963 121),Z4435⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4997,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1439 76),(R Z5570 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,Z3420⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1819,Z5689,Z1819,Z1819⟩,⟨Z2613,(R Z7655 u31 31),Z2613,Z2613⟩,Z3696⟩,⟨⟨(R Z676 u16 16),(R (R Z5181 u20 20) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z2052,Z5800,Z2052,Z2052⟩,(R Z2848 u23 23),Z3886⟩,⟨⟨Z1114,(R Z5425 u93 93),Z1114,Z1114⟩,⟨Z2256,Z6440,Z2256,Z2256⟩,(R u121 Z3048 121),(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5019,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1606,(R Z5598 u102 102),Z1606,Z1606⟩,⟨Z2454,(R Z7005 u31 31),Z2454,Z2454⟩,Z3501⟩,⟨⟨Z493,(R (R (R Z5127 u20 20) u84 84) u102 102),Z493,Z493⟩,⟨Z1836,(R Z5711 u102 102),Z1836,Z1836⟩,⟨(R u52 Z2674 52),(R (R Z7749 u28 28) u99 99),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3753⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5233 u93 93),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u121 Z2115 121),Z5838,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2908,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨Z1182,Z5451,Z1182,Z1182⟩,⟨Z2280,(R (R Z6576 u31 31) u99 99),Z2280,Z2280⟩,(R u62 Z3193 62),Z4663⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5060 u20 20) u84 84),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1694 65),Z5630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2498 80),(R Z7322 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R (R Z5144 u20 20) u84 84) u102 102),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1897,(R Z5738 u102 102),Z1897,Z1897⟩,⟨Z2755,(R Z7823 u99 99),Z2755,Z2755⟩,Z3823⟩,⟨⟨Z897,(R Z5260 u102 102),Z897,Z897⟩,⟨Z2177,(R Z5996 u31 31),Z2177,Z2177⟩,(R u57 Z2939 57),Z4319⟩,⟨⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),(R (R Z6839 u28 28) u31 31),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 Z3305 126),(R (R Z4917 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4925,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5501,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2332,(R Z6848 u31 31),Z2332,Z2332⟩,Z3319⟩,⟨⟨(R u7 Z306 7),(R (R Z5065 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1712,Z5640,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z7342,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5150 u20 20) u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R Z5744 u102 102),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,Z2769,Z3830⟩,⟨⟨(R u90 Z910 90),(R Z5265 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2187 u122 122),(R Z6068 u31 31),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z2947 57),Z4359⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4981,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1392,(R (R Z5536 u93 93) u102 102),Z1392,Z1392⟩,⟨(R u62 Z2364 62),Z6900,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R (R Z5097 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1760 u102 102),Z5668,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2572 52),(R Z7591 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3649⟩,⟨⟨Z632,(R (R Z5168 u20 20) u84 84),Z632,Z632⟩,⟨(R u7 Z1990 7),Z5776,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2807 126),Z3875⟩,⟨⟨Z1079,Z5298,Z1079,Z1079⟩,⟨(R Z2240 u99 99),Z6281,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3018,Z4459⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5005 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5577 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2411 63),(R Z6983 u31 31),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3430⟩,⟨⟨Z473,(R (R Z5115 u20 20) u84 84),Z473,Z473⟩,⟨(R u52 Z1824 52),Z5695,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7701 u31 31),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3713⟩,⟨⟨(R u80 Z682 80),(R (R Z5188 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5814,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,(R (R Z2872 u103 103) u127 127),Z4087⟩,⟨⟨(R Z1128 u94 94),Z5436,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2269,(R Z6496 u28 28),Z2269,Z2269⟩,Z3071,Z4579⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5030,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1637,(R Z5606 u102 102),Z1637,Z1637⟩,⟨(R (R Z2478 u16 16) u64 64),Z7030,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3521⟩,⟨⟨(R Z517 u12 12),(R (R Z5132 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1859,(R Z5718 u102 102),Z1859,Z1859⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7763 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3760⟩,⟨⟨(R u1 Z823 1),Z5241,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2125 121),Z5857,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2924,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u87 Z1212 87),Z5464,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2285,(R Z6600 u31 31),Z2285,Z2285⟩,(R u126 Z3201 126),(R (R Z4906 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4933,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5515 u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2342,(R Z6864 u99 99),Z2342,Z2342⟩,Z3325⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5069 u20 20) u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1729,Z5650,Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z7357 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨(R u76 Z588 76),(R (R Z5154 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1928,Z5753,Z1928,Z1928⟩,(R u62 Z2774 62),Z3840⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5273,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2196,(R Z6196 u28 28),Z2196,Z2196⟩,(R u121 Z2956 121),(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4989,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1424 90),(R Z5544 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2377 126),Z6920,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1764 u102 102),Z5676,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2596,(R Z7596 u28 28),Z2596,Z2596⟩,Z3671⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5173 u20 20) u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u7 Z1996 7),Z5789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2825,Z3879⟩,⟨⟨Z1098,Z5303,Z1098,Z1098⟩,⟨Z2244,Z6408,Z2244,Z2244⟩,(R u57 Z3022 57),Z4491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5010 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1509 62),Z5588,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,(R (R Z6992 u28 28) u31 31),Z2423,Z2423⟩,Z3446⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5119 u20 20) u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u52 Z1828 52),Z5700,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7736 u28 28) u31 31),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3732⟩,⟨⟨(R Z703 u94 94),Z5210,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,(R u52 Z2885 52),Z4107⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5444,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2273,Z6512,Z2273,Z2273⟩,(R (R Z3119 u116 116) u122 122),Z4611⟩⟩,⟨⟨⟨Z267,Z5039,Z267,Z267⟩,⟨(R u80 Z1649 80),Z5615,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2487 80),(R Z7132 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3531⟩,⟨⟨Z535,(R (R Z5136 u20 20) u84 84),Z535,Z535⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5729 u102 102),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2735,(R (R Z7778 u31 31) u99 99),Z2735,Z2735⟩,Z3778⟩,⟨⟨(R u65 Z845 65),Z5248,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2136,Z5866,Z2136,Z2136⟩,Z2928,(R Z4211 u102 102)⟩,⟨⟨Z1235,Z5470,Z1235,Z1235⟩,⟨Z2289,Z6656,Z2289,Z2289⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4910 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4966 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5523 u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2347,Z6888,Z2347,Z2347⟩,Z3339⟩,⟨⟨(R u7 Z340 7),(R (R Z5089 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1740,(R Z5656 u102 102),Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z7391,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨(R u76 Z592 76),(R (R Z5159 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1943,Z5758,Z1943,Z1943⟩,(R u62 Z2783 62),Z3860⟩,⟨⟨Z1023,Z5285,Z1023,Z1023⟩,⟨Z2210,Z6252,Z2210,Z2210⟩,(R u121 Z2960 121),(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4994,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5557 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 Z2390 126),(R Z6961 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3413⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z5106 u20 20) u84 84) u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1790,Z5685,Z1790,Z1790⟩,⟨(R (R Z2610 u116 116) u122 122),Z7631,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3689⟩,⟨⟨Z669,(R (R Z5178 u20 20) u84 84),Z669,Z669⟩,⟨Z2042,Z5796,Z2042,Z2042⟩,(R u63 Z2836 63),Z3883⟩,⟨⟨Z1105,Z5310,Z1105,Z1105⟩,⟨Z2250,Z6428,Z2250,Z2250⟩,(R u57 Z3034 57),(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5015,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u62 Z1520 62),Z5592,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7002 u31 31) u99 99),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3456⟩,⟨⟨Z484,(R (R Z5123 u20 20) u84 84),Z484,Z484⟩,⟨Z1833,(R Z5708 u102 102),Z1833,Z1833⟩,⟨(R u52 Z2669 52),(R (R Z7741 u28 28) u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3738⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5223 u93 93),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u57 Z2093 57),Z5828,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u52 Z2897 52),(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5448,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2277 76),(R (R Z6533 u28 28) u31 31),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 (R u121 Z3155 121) 126),Z4639⟩⟩,⟨⟨⟨Z290,Z5045,Z290,Z290⟩,⟨(R u1 Z1672 1),Z5623,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2493 80),(R (R Z7250 u28 28) u99 99),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3574⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5141 u20 20) u84 84) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1879,(R Z5734 u102 102),Z1879,Z1879⟩,⟨(R Z2744 u61 61),(R Z7791 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3806⟩,⟨⟨(R u65 Z856 65),Z5255,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2159,Z5984,Z2159,Z2159⟩,(R u57 Z2935 57),Z4231⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5478,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2318 u61 61),Z6708,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 Z3302 126),(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4972 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1388,(R Z5529 u93 93),Z1388,Z1388⟩,⟨(R u62 Z2356 62),(R Z6894 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3353⟩,⟨⟨(R u1 Z389 1),(R (R Z5093 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1753,Z5664,Z1753,Z1753⟩,⟨(R u121 Z2551 121),(R Z7578 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨Z609,(R (R Z5163 u20 20) u84 84),Z609,Z609⟩,⟨Z1950,Z5768,Z1950,Z1950⟩,(R u62 Z2790 62),Z3866⟩,⟨⟨Z1056,Z5292,Z1056,Z1056⟩,⟨(R Z2236 u99 99),(R Z6268 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R (R u121 Z2964 121) u122 122),Z4439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4999,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1455,(R Z5572 u93 93),Z1455,Z1455⟩,⟨Z2402,(R Z6973 u31 31),Z2402,Z2402⟩,Z3422⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1820,Z5690,Z1820,Z1820⟩,⟨(R u52 Z2619 52),(R Z7659 u31 31),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3707⟩,⟨⟨Z677,(R (R Z5183 u20 20) u84 84),Z677,Z677⟩,⟨Z2053,Z5802,Z2053,Z2053⟩,Z2852,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z1118,(R Z5428 u93 93),Z1118,Z1118⟩,⟨Z2259,Z6452,Z2259,Z2259⟩,(R u121 Z3058 121),(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5021,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5600 u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2455,(R Z7006 u31 31),Z2455,Z2455⟩,Z3503⟩,⟨⟨Z509,(R (R Z5128 u20 20) u84 84),Z509,Z509⟩,⟨(R u52 Z1837 52),(R Z5712 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2677 52),(R (R Z7750 u28 28) u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3754⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),Z5235,(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨(R u121 Z2117 121),Z5840,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2912,(R (R Z4165 u20 20) u84 84)⟩,⟨⟨Z1197,Z5452,Z1197,Z1197⟩,⟨(R u76 Z2281 76),(R Z6580 u31 31),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4679⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5061 u20 20) u84 84),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1695 65),Z5632,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2499 80),Z7332,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R (R Z5145 u20 20) u84 84) u102 102),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1914,(R Z5739 u102 102),Z1914,Z1914⟩,⟨Z2761,(R Z7831 u99 99),Z2761,Z2761⟩,Z3824⟩,⟨⟨(R u90 Z899 90),(R Z5261 u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,(R u57 Z2940 57),(R Z4327 u102 102)⟩,⟨⟨(R u90 Z1316 90),Z5492,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2323,(R Z6840 u28 28),Z2323,Z2323⟩,(R u126 Z3306 126),(R (R Z4918 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4926 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5503,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2334,(R (R Z6849 u31 31) u99 99),Z2334,Z2334⟩,Z3321⟩,⟨⟨(R u7 Z307 7),(R (R Z5066 u20 20) u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1723,Z5641,Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z7348,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5151 u20 20) u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5747 u102 102),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,Z2770,Z3833⟩,⟨⟨(R Z913 u84 84),(R Z5266 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2188 u122 122),Z6080,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u57 Z2948 57) u61 61),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4982,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1393,(R (R Z5537 u93 93) u102 102),Z1393,Z1393⟩,⟨(R u62 Z2365 62),Z6906,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3380⟩,⟨⟨(R u65 Z422 65),(R (R Z5098 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1761 u102 102),Z5670,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2573 52),(R Z7592 u28 28),(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3651⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5169 u20 20) u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1992 7),Z5777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2809 126),Z3876⟩,⟨⟨Z1080,Z5299,Z1080,Z1080⟩,⟨(R Z2241 u99 99),Z6284,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4471 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5006 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1472 u61 61),(R Z5578 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),(R Z6985 u99 99),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3441⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨(R Z2661 u116 116),(R Z7704 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3722⟩,⟨⟨Z683,(R (R Z5190 u20 20) u84 84),Z683,Z683⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5817,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z2878,Z4091⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5437,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2270,(R Z6497 u31 31),Z2270,Z2270⟩,(R u52 Z3079 52),Z4591⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5033,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u80 Z1638 80),Z5608,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7033,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3522⟩,⟨⟨(R u76 Z522 76),(R (R Z5133 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1862,(R Z5723 u102 102),Z1862,Z1862⟩,⟨Z2719,(R Z7765 u28 28),Z2719,Z2719⟩,Z3762⟩,⟨⟨(R u1 Z828 1),Z5243,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u121 Z2126 121),Z5860,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2925 u116 116),Z4195⟩,⟨⟨(R u87 Z1217 87),Z5466,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u76 Z2286 76),(R Z6632 u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3202 126),(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4935,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5519 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2344,(R Z6865 u99 99),Z2344,Z2344⟩,Z3326⟩,⟨⟨(R u7 Z335 7),(R (R Z5070 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1732,(R Z5653 u102 102),Z1732,Z1732⟩,⟨(R u121 Z2538 121),(R Z7364 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3618⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5155 u20 20) u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1931,Z5754,Z1931,Z1931⟩,(R u62 Z2777 62),Z3854⟩,⟨⟨Z958,Z5275,Z958,Z958⟩,⟨Z2198,(R Z6200 u31 31),Z2198,Z2198⟩,(R u121 Z2957 121),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4991 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z1426 76),(R Z5548 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2380 126),(R Z6922 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨Z2605,(R (R Z7598 u31 31) u99 99),Z2605,Z2605⟩,Z3672⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5174 u20 20) u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1997 7),Z5790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2826,Z3880⟩,⟨⟨Z1100,Z5305,Z1100,Z1100⟩,⟨Z2245,(R Z6409 u28 28),Z2245,Z2245⟩,(R u63 (R u57 Z3029 57) 63),Z4499⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 Z1510 62),Z5589,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2428,(R Z6993 u28 28),Z2428,Z2428⟩,Z3451⟩,⟨⟨(R u76 Z481 76),(R (R Z5120 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1829,Z5702,Z1829,Z1829⟩,⟨(R Z2665 u99 99),(R (R Z7737 u28 28) u31 31),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3733⟩,⟨⟨(R u7 Z716 7),Z5216,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2086 57),Z5824,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2888,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5445,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2274,Z6516,Z2274,Z2274⟩,(R Z3120 u122 122),Z4623⟩⟩,⟨⟨⟨Z268,Z5040,Z268,Z268⟩,⟨(R Z1654 u94 94),Z5617,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u80 Z2489 80),(R Z7217 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3534⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R Z5138 u20 20) u84 84) u102 102),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5730 u102 102),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2740 u61 61),(R (R Z7779 u31 31) u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3800⟩,⟨⟨(R u65 Z847 65),Z5249,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2145,Z5869,Z2145,Z2145⟩,(R Z2929 u116 116),Z4215⟩,⟨⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6660,Z2295,Z2295⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4967 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1377,(R Z5524 u93 93),Z1377,Z1377⟩,⟨Z2348,Z6890,Z2348,Z2348⟩,Z3341⟩,⟨⟨(R u7 Z341 7),(R (R Z5090 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1741,(R Z5659 u102 102),Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z7396,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨(R u76 Z596 76),(R (R Z5160 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1945,Z5759,Z1945,Z1945⟩,(R u62 Z2786 62),Z3861⟩,⟨⟨Z1032,Z5286,Z1032,Z1032⟩,⟨Z2212,(R Z6256 u28 28),Z2212,Z2212⟩,(R u121 Z2961 121),(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4995,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1433 90),(R Z5561 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2393 126),(R Z6962 u31 31),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3415⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1791,Z5687,Z1791,Z1791⟩,⟨(R Z2611 u122 122),(R (R Z7643 u28 28) u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3690⟩,⟨⟨(R Z673 u16 16),(R (R Z5179 u20 20) u84 84),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,(R u63 Z2839 63),Z3884⟩,⟨⟨Z1108,(R Z5418 u93 93),Z1108,Z1108⟩,⟨Z2253,Z6432,Z2253,Z2253⟩,(R u121 Z3046 121),(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5016,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1584 87),Z5593,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7003 u31 31),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3458⟩,⟨⟨(R u90 Z485 90),(R (R Z5124 u20 20) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u52 Z1834 52),(R Z5709 u102 102),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2671 52),(R Z7743 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3739⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5228 u93 93),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u57 Z2095 57),Z5829,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2902 u64 64),(R (R Z4155 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5449,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u76 Z2278 76),(R (R Z6536 u28 28) u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 (R u121 Z3156 121) 126),Z4651⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5058 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u1 Z1674 1),Z5625,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2495 80),(R Z7251 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3575⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1893,(R Z5735 u102 102),Z1893,Z1893⟩,⟨(R Z2745 u61 61),(R Z7793 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3808⟩,⟨⟨Z864,Z5256,Z864,Z864⟩,⟨Z2162,Z5988,Z2162,Z2162⟩,(R u57 Z2936 57),Z4239⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z5479,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2319 u61 61),Z6713,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u126 Z3303 126),(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4973 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1389,(R Z5530 u93 93),Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z6896,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3355⟩,⟨⟨(R u1 Z392 1),(R (R Z5094 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨Z2560,(R (R Z7588 u28 28) u31 31),Z2560,Z2560⟩,Z3644⟩,⟨⟨Z615,(R (R Z5165 u20 20) u84 84),Z615,Z615⟩,⟨(R u7 Z1981 7),Z5770,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2792 62),Z3868⟩,⟨⟨(R u87 Z1062 87),Z5294,(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R Z2237 u99 99),Z6269,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u62 (R u57 Z2966 57) 62),Z4443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5000,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1464,(R Z5573 u93 93),Z1464,Z1464⟩,⟨(R u63 Z2404 63),(R Z6975 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3424⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u52 Z1821 52),Z5691,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2620 52),(R (R Z7688 u28 28) u31 31),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3708⟩,⟨⟨(R Z678 u16 16),(R (R Z5184 u20 20) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z2055,Z5804,Z2055,Z2055⟩,(R u87 Z2855 87),(R Z4067 u93 93)⟩,⟨⟨(R Z1124 u94 94),Z5431,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2264 u12 12),(R Z6460 u31 31),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u121 Z3059 121),Z4559⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5023,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z5601 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2459,(R Z7008 u31 31),Z2459,Z2459⟩,Z3505⟩,⟨⟨Z512,(R (R Z5129 u20 20) u84 84),Z512,Z512⟩,⟨(R u52 Z1838 52),(R Z5713 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2678 52),(R (R Z7753 u28 28) u99 99),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3756⟩,⟨⟨Z811,(R Z5236 u102 102),Z811,Z811⟩,⟨(R u121 Z2119 121),Z5850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2913,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R (R Z1205 u20 20) u23 23),(R Z5458 u102 102),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2282,(R Z6584 u31 31),Z2282,Z2282⟩,(R u126 Z3195 126),Z4683⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z5062 u20 20) u84 84) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u65 Z1703 65),Z5634,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2500 80),(R Z7333 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3593⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5740 u102 102),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,Z2764,Z3825⟩,⟨⟨(R u90 Z907 90),(R Z5262 u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2183 u122 122),Z6057,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2941 57),Z4339⟩,⟨⟨(R u90 Z1322 90),Z5494,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2325,(R (R Z6841 u28 28) u99 99),Z2325,Z2325⟩,(R Z3315 u127 127),(R (R Z4919 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4927,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5509 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2336,(R Z6852 u31 31),Z2336,Z2336⟩,Z3322⟩,⟨⟨(R u7 Z308 7),(R (R Z5067 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1724,Z5645,Z1724,Z1724⟩,⟨(R u57 Z2516 57),Z7350,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3614⟩,⟨⟨(R u76 Z586 76),(R (R Z5152 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5748 u102 102),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z2771,Z3835⟩,⟨⟨Z917,Z5268,Z917,Z917⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,(R u121 Z2954 121),(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4984,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1421 90),(R (R Z5539 u93 93) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2367 62),(R Z6908 u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R (R Z5099 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1762,Z5673,Z1762,Z1762⟩,⟨(R u52 Z2576 52),(R Z7593 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3663⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5170 u20 20) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u7 Z1993 7),Z5784,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2813 126),Z3877⟩,⟨⟨Z1082,Z5300,Z1082,Z1082⟩,⟨Z2242,Z6292,Z2242,Z2242⟩,(R u57 Z3020 57),Z4475⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5007 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5581 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u63 Z2415 63),Z6986,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3443⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5117 u20 20) u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u52 Z1826 52),Z5698,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7733 u28 28) u31 31),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3725⟩,⟨⟨(R u80 Z689 80),(R Z5208 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5820,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,(R u52 Z2879 52),Z4095⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5441,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2271,(R Z6500 u31 31),Z2271,Z2271⟩,(R (R Z3094 u28 28) u64 64),Z4595⟩⟩,⟨⟨⟨Z247,Z5034,Z247,Z247⟩,⟨(R u80 Z1640 80),Z5610,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2484 80),(R Z7097 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3525⟩,⟨⟨(R u76 Z523 76),(R (R Z5134 u20 20) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5725 u102 102),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2723,(R (R Z7769 u31 31) u99 99),Z2723,Z2723⟩,Z3763⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2128 121),Z5863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2926 u116 116),(R Z4199 u93 93)⟩,⟨⟨Z1223,Z5467,Z1223,Z1223⟩,⟨(R u76 Z2287 76),(R Z6636 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3207 126),(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4954,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5521 u93 93) u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2345,Z6874,Z2345,Z2345⟩,Z3333⟩,⟨⟨(R u7 Z337 7),(R (R Z5071 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1734,(R Z5654 u102 102),Z1734,Z1734⟩,⟨(R u121 Z2541 121),(R Z7365 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5157 u20 20) u84 84),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1937,Z5755,Z1937,Z1937⟩,(R u62 Z2780 62),Z3858⟩,⟨⟨(R u87 Z961 87),Z5277,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2202,Z6244,Z2202,Z2202⟩,(R u121 Z2958 121),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4992,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1427,(R Z5549 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2384 126),(R Z6923 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3390⟩,⟨⟨Z436,(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),Z436,Z436⟩,⟨Z1788,Z5680,Z1788,Z1788⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7615 u99 99),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3675⟩,⟨⟨Z652,(R (R Z5175 u20 20) u84 84),Z652,Z652⟩,⟨Z2030,Z5792,Z2030,Z2030⟩,(R u63 Z2827 63),Z3881⟩,⟨⟨Z1101,Z5307,Z1101,Z1101⟩,⟨Z2247,(R Z6412 u28 28),Z2247,Z2247⟩,(R u63 (R u57 Z3030 57) 63),(R Z4515 u102 102)⟩⟩,⟨⟨⟨Z141,Z5013,Z141,Z141⟩,⟨(R u62 Z1515 62),Z5590,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6995 u28 28),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3452⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5121 u20 20) u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1831,Z5703,Z1831,Z1831⟩,⟨(R u52 Z2667 52),(R (R Z7738 u28 28) u31 31),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3735⟩,⟨⟨(R u7 Z720 7),Z5219,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2089 57),Z5825,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u52 Z2890 52),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5446,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u76 Z2275 76),Z6524,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R Z3121 u116 116) u122 122),Z4627⟩⟩,⟨⟨⟨Z269,Z5043,Z269,Z269⟩,⟨Z1659,Z5618,Z1659,Z1659⟩,⟨(R u80 Z2490 80),Z7247,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3545⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5139 u20 20) u84 84) u102 102),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1870 u116 116),(R Z5732 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2741 u61 61),(R (R Z7781 u31 31) u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),Z5251,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2151,(R Z5918 u31 31),Z2151,Z2151⟩,(R Z2930 u116 116),Z4223⟩,⟨⟨(R u57 Z1251 57),Z5474,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,Z6664,Z2310,Z2310⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4970 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1379,(R Z5525 u93 93),Z1379,Z1379⟩,⟨(R u62 Z2351 62),(R Z6891 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3351⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5091 u20 20) u84 84) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1746,(R Z5661 u102 102),Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z7491 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3637⟩,⟨⟨Z599,(R (R Z5161 u20 20) u84 84),Z599,Z599⟩,⟨Z1948,Z5761,Z1948,Z1948⟩,(R u62 Z2787 62),Z3863⟩,⟨⟨(R Z1046 u23 23),Z5287,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2221,(R Z6260 u31 31),Z2221,Z2221⟩,(R u121 Z2962 121),Z4431⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4996,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5566 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2396 u102 102),Z6971,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3417⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7647 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3691⟩,⟨⟨(R Z675 u16 16),(R (R Z5180 u20 20) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z2047,Z5799,Z2047,Z2047⟩,(R u63 Z2842 63),Z3885⟩,⟨⟨Z1112,(R Z5419 u93 93),Z1112,Z1112⟩,⟨Z2254,Z6436,Z2254,Z2254⟩,(R u121 Z3047 121),(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5018,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5596,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z7004 u31 31),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3498⟩,⟨⟨(R u90 Z486 90),(R (R Z5125 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u52 Z1835 52),(R Z5710 u102 102),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2672 52),(R Z7744 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3741⟩,⟨⟨(R u80 Z800 80),(R Z5229 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u121 Z2112 121),Z5832,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2907,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5450,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2279,(R Z6568 u28 28),Z2279,Z2279⟩,(R u62 Z3192 62),Z4659⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1692 65),Z5626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2497,(R Z7252 u28 28),Z2497,Z2497⟩,Z3579⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1894,(R Z5736 u102 102),Z1894,Z1894⟩,⟨Z2751,(R Z7822 u99 99),Z2751,Z2751⟩,Z3809⟩,⟨⟨(R u90 Z895 90),(R Z5258 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2173,(R Z5992 u28 28),Z2173,Z2173⟩,(R u57 Z2937 57),(R Z4315 u93 93)⟩,⟨⟨(R u121 Z1276 121),Z5482,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u61 61),(R Z6808 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 Z3304 126),(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4977 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1390,(R (R Z5534 u93 93) u102 102),Z1390,Z1390⟩,⟨(R u62 Z2360 62),Z6897,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R (R Z5095 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1758,Z5666,Z1758,Z1758⟩,⟨(R u52 Z2561 52),(R Z7589 u28 28),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3645⟩,⟨⟨Z621,(R (R Z5166 u20 20) u84 84),Z621,Z621⟩,⟨(R u7 Z1984 7),Z5771,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2800 126),Z3873⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z5295,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,(R u62 (R u57 Z2970 57) 62),Z4447⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5002 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5574 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2407 63),Z6976,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3425⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R u52 Z2623 52),(R Z7692 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3710⟩,⟨⟨(R u80 Z679 80),(R (R Z5185 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z2073,Z5805,Z2073,Z2073⟩,(R u87 Z2858 87),Z4071⟩,⟨⟨(R Z1126 u94 94),(R Z5432 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2266 u12 12),Z6472,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u121 Z3060 121),Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5027,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z5603 u102 102),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R Z2475 u64 64),(R Z7016 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3517⟩,⟨⟨(R Z514 u12 12),(R (R Z5130 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1855,(R Z5714 u102 102),Z1855,Z1855⟩,⟨(R u52 Z2680 52),(R Z7754 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3757⟩,⟨⟨(R u1 Z814 1),Z5237,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2121 121),Z5854,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2914,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R (R Z1207 u20 20) u23 23),(R Z5459 u102 102),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u76 Z2283 76),(R Z6585 u31 31),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3197 126),Z4711⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5063 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1704 65),Z5636,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2501,(R Z7334 u31 31),Z2501,Z2501⟩,Z3594⟩,⟨⟨(R u76 Z581 76),(R (R Z5148 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5741 u102 102),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,Z2766,Z3826⟩,⟨⟨(R u90 Z908 90),(R Z5263 u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2185 u122 122),Z6060,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2945 57),Z4343⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5496,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2326,(R Z6843 u28 28),Z2326,Z2326⟩,Z3317,(R Z4923 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24741 ok24741)
